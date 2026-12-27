import ShiftingGears.AlgorithmB

/-!
# Algorithm B: the proof

The main theorem is `solves`, at the end of the file. The proof follows the paper's proof
sketch for Algorithm B (Section 4), in three layers.

1. **A family of trees** (this section): the Correctness, Persistence and Frontier Lemmas, the
   soundness of the Fault Discovery Rule's test (`not_suspicious`), and Corollary 1 of the
   Hidden Fault Lemma (`abs_hidden`, which needs `n > 4t`).
2. **A run** (`Inv`, `inv_all`): up to the decision round, correct processors discover only
   faulty processors, correct values travel along the tree (`ChildRel`), and with a correct
   source every root holds its input.
3. **Counting** (`block_bad`, `final_common`): a block whose root is not common has a path of
   faulty labels, none detected at the start of the block, whose internal labels are detected
   during the block. Writing `t - 1 = (d - 2) x + y`, if the root were not common at the
   decision round, the `x` full blocks and the last one would give `t + 1` faulty processors.

The paper assumes `t ≥ 1` (Section 2), and so does `solves`: for `t = 0` and `n = 1` the
statement is false, since the root has no children at the decision round.

## Facts about a family of trees

The lemmas of Sections 3 and 4 are stated here for any family of trees `T p`, one for each
processor, of height `h` (paths of `h` vertices), and any set `H` of correct processors with at
most `t` faulty ones. The only assumption tying the trees together is `ChildRel`: a correct
processor stores at `α ++ [q]`, for correct `q`, what `q` stores at `α`. During a block of
Algorithm B the trees of the correct processors satisfy it, so the lemmas apply to every block.
-/

namespace ShiftingGears.AlgorithmB

open Cslib.Byzantine.LockStep ShiftingGears.Exponential

variable {P V : Type*}

section Abstract

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (H : Set P) (t h : ℕ)
  (T : P → List P → V)

/-- The reduced value of `α` in `p`'s tree of height `h`. -/
noncomputable def red (p : P) (α : List P) : V :=
  resolve dflt (T p) (h - α.length) α

/-- A correct processor stores at a vertex `α ++ [q]` below the root, for correct `q`, the value
that `q` stores at `α`. -/
def ChildRel : Prop :=
  ∀ p ∈ H, ∀ q ∈ H, ∀ α : List P, α ≠ [] → IsVertex s (α ++ [q]) →
    (α ++ [q]).length ≤ h → T p (α ++ [q]) = T q α

/-- `α` is common: every correct processor computes the same reduced value for it. -/
def AbsCommon (α : List P) : Prop :=
  ∀ p ∈ H, ∀ q ∈ H, red dflt h T p α = red dflt h T q α

/-- Every path from `α` to a leaf contains a common vertex. -/
def AbsFrontier (α : List P) : Prop :=
  ∀ l, IsVertex s l → l.length = h → α <+: l →
    ∃ β, α <+: β ∧ β <+: l ∧ AbsCommon dflt H h T β

variable {s dflt H t h T}

open Classical in
/-- If `|γ| + 2t < n`, the correct children of `γ` are a strict majority of its children. -/
theorem card_lt_two_mul_honest (hH : Hᶜ.ncard ≤ t) {γ : List P} (hγ : γ.Nodup)
    (hlen : γ.length + 2 * t < Fintype.card P) :
    (children γ).card < 2 * ((children γ).filter (· ∈ H)).card := by
  have hC := card_children hγ
  have hsplit := Finset.card_filter_add_card_filter_not (s := children γ) (· ∈ H)
  have hbad : ((children γ).filter (· ∉ H)).card ≤ t := by
    have hsub : (((children γ).filter (· ∉ H) : Finset P) : Set P) ⊆ Hᶜ := by
      intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
      exact hx.2
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    omega
  omega

/-- The reduced value of an internal vertex is `v` if the reduced value of every correct child
is `v`. -/
theorem red_of_children (hH : Hᶜ.ncard ≤ t) (hn : (h - 1) + 2 * t < Fintype.card P)
    {p : P} {γ : List P} (hv : IsVertex s γ) (hlt : γ.length < h) {v : V}
    (hc : ∀ c ∈ children γ, c ∈ H → red dflt h T p (γ ++ [c]) = v) :
    red dflt h T p γ = v := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, h - γ.length = k + 1 := ⟨h - γ.length - 1, by omega⟩
  rw [red, hk, resolve]
  apply majority_eq
  refine lt_of_lt_of_le (card_lt_two_mul_honest hH hv.2 (by omega))
    (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro c hc'
  rw [Finset.mem_filter] at hc' ⊢
  refine ⟨hc'.1, ?_⟩
  have := hc c hc'.1 hc'.2
  rwa [red, show h - (γ ++ [c]).length = k by simp; omega] at this

/-- **Correctness Lemma.** A vertex whose last label `q` is correct has, at every correct
processor, the reduced value that `q` stores at its parent. -/
theorem abs_correctness (hH : Hᶜ.ncard ≤ t) (hn : (h - 1) + 2 * t < Fintype.card P)
    (hCR : ChildRel s H h T) {p q : P} (hp : p ∈ H) (hq : q ∈ H) {β : List P} (hβ : β ≠ [])
    (hv : IsVertex s (β ++ [q])) (hl : (β ++ [q]).length ≤ h) :
    red dflt h T p (β ++ [q]) = T q β := by
  suffices H' : ∀ k β q, q ∈ H → β ≠ [] → IsVertex s (β ++ [q]) →
      (β ++ [q]).length + k = h → red dflt h T p (β ++ [q]) = T q β
    from H' (h - (β ++ [q]).length) β q hq hβ hv (by omega)
  intro k
  induction k with
  | zero =>
    intro β q hq hβ hv hl
    rw [red, show h - (β ++ [q]).length = 0 by omega, resolve]
    exact hCR p hp q hq β hβ hv (by omega)
  | succ k ih =>
    intro β q hq hβ hv hl
    apply red_of_children hH hn hv (by omega)
    intro c hc hcH
    have hcn : c ∉ β ++ [q] := (Finset.mem_filter.1 hc).2
    rw [ih (β ++ [q]) c hcH (by simp) (hv.append hcn) (by simp at hl ⊢; omega)]
    exact hCR c hcH q hq β hβ hv (by omega)

/-- **Persistence Lemma** (at any vertex below or at the root). If every correct processor
stores `v` at `γ`, then every correct processor reduces `γ` to `v`. -/
theorem abs_persist (hH : Hᶜ.ncard ≤ t) (hn : (h - 1) + 2 * t < Fintype.card P)
    (hCR : ChildRel s H h T) {γ : List P} (hγ : γ ≠ []) (hv : IsVertex s γ)
    (hl : γ.length ≤ h) {v : V} (hall : ∀ q ∈ H, T q γ = v) {p : P} (hp : p ∈ H) :
    red dflt h T p γ = v := by
  rcases hl.lt_or_eq with hlt | heq
  · apply red_of_children hH hn hv hlt
    intro c hc hcH
    rw [abs_correctness hH hn hCR hp hcH hγ (hv.append (Finset.mem_filter.1 hc).2)
      (by simp; omega)]
    exact hall c hcH
  · rw [red, heq, Nat.sub_self, resolve]
    exact hall p hp

/-- **Frontier Lemma.** If the subtree rooted at `α` has a common frontier, `α` is common. -/
theorem abs_frontier {α : List P} (hv : IsVertex s α) (hl : α.length ≤ h)
    (hF : AbsFrontier s dflt H h T α) : AbsCommon dflt H h T α := by
  suffices H' : ∀ k α, IsVertex s α → α.length + k = h → AbsFrontier s dflt H h T α →
      AbsCommon dflt H h T α from H' (h - α.length) α hv (by omega) hF
  intro k
  induction k with
  | zero =>
    intro α hv hl hF
    obtain ⟨β, h1, h2, hβ⟩ := hF α hv (by omega) (List.prefix_refl α)
    rwa [h1.eq_of_length (le_antisymm h1.length_le h2.length_le)]
  | succ k ih =>
    intro α hv hl hF
    by_cases hα : AbsCommon dflt H h T α
    · exact hα
    have hchild : ∀ c ∈ children α, AbsCommon dflt H h T (α ++ [c]) := by
      intro c hc
      rw [children, Finset.mem_filter] at hc
      refine ih (α ++ [c]) (hv.append hc.2) (by simp; omega) ?_
      intro l hlv hlen hpre
      obtain ⟨β, h1, h2, hβ⟩ := hF l hlv hlen ((List.prefix_append α [c]).trans hpre)
      refine ⟨β, ?_, h2, hβ⟩
      have hne : α.length < β.length := by
        rcases h1.length_le.lt_or_eq with h | h
        · exact h
        · exact absurd (h1.eq_of_length h ▸ hβ) hα
      exact List.prefix_of_prefix_length_le hpre h2 (by simp; omega)
    intro p hp p' hp'
    have hk : h - α.length = k + 1 := by omega
    simp only [red, hk, resolve]
    apply majority_congr
    intro c hc
    have := hchild c hc p hp p' hp'
    simp only [red] at this
    rwa [show h - (α ++ [c]).length = k by simp; omega] at this

omit [Fintype P] [DecidableEq P] in
/-- A majority value is unique. -/
theorem IsMajority.unique {C : Finset P} {f : P → V} {v w : V} (hv : IsMajority C f v)
    (hw : IsMajority C f w) : v = w := by
  classical
  by_contra hne
  unfold IsMajority at hv hw
  have hdisj : Disjoint (C.filter (f · = v)) (C.filter (f · = w)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hne (h1.symm.trans h2)
  have h1 := Finset.card_union_of_disjoint hdisj
  have h2 := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset (f · = v) C) (Finset.filter_subset (f · = w) C))
  omega

/-- A set of discovered processors that are all faulty, together with the faulty children of a
vertex, has at most `t` elements. -/
theorem card_add_card_le (hH : Hᶜ.ncard ≤ t) {L X : Finset P} (hL : ∀ a ∈ L, a ∉ H)
    (hX : ∀ a ∈ X, a ∉ H ∧ a ∉ L) : X.card + L.card ≤ t := by
  have hdisj : Disjoint X L := Finset.disjoint_left.2 fun a ha => (hX a ha).2
  have hsub : ((X ∪ L : Finset P) : Set P) ⊆ Hᶜ := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact (hX a ha).1
    · exact hL a ha
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj] at this
  omega

/-- **Soundness of fault discovery.** If the correct children of `γ` all store `v`, and every
discovered processor is faulty, then `γ` passes the test of the Fault Discovery Rule. -/
theorem not_suspicious (hH : Hᶜ.ncard ≤ t) {γ : List P} (hγ : γ.Nodup)
    (hlen : γ.length + 2 * t < Fintype.card P) {L : Finset P} (hL : ∀ a ∈ L, a ∉ H)
    {tr : List P → V} {v : V} (hc : ∀ c ∈ children γ, c ∈ H → tr (γ ++ [c]) = v) :
    ¬ Suspicious t L tr γ := by
  classical
  have hmaj : IsMajority (children γ) (fun c => tr (γ ++ [c])) v := by
    unfold IsMajority
    refine lt_of_lt_of_le (card_lt_two_mul_honest hH hγ hlen)
      (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
    intro c hc'
    rw [Finset.mem_filter] at hc' ⊢
    exact ⟨hc'.1, hc c hc'.1 hc'.2⟩
  simp only [Suspicious, not_or, not_exists, not_forall_not, not_and, not_lt]
  refine ⟨⟨v, hmaj⟩, fun w hw => ?_⟩
  obtain rfl := hmaj.unique hw
  have := card_add_card_le hH hL (X := (children γ).filter fun c => c ∉ L ∧ tr (γ ++ [c]) ≠ v)
    (by
      intro a ha
      rw [Finset.mem_filter] at ha
      exact ⟨fun haH => ha.2.2 (hc a ha.1 haH), ha.2.1⟩)
  omega

/-- **Corollary 1 of the Hidden Fault Lemma.** Let `γ` be an internal vertex whose labels are
all faulty. If, for some correct `q`, `γ` passes the test of the Fault Discovery Rule in a tree
`T'` that agrees with `q`'s tree at the correct children of `γ`, then all correct processors
compute the same reduced value for `γ`. Here `n > 4t` is needed. -/
theorem abs_hidden (hH : Hᶜ.ncard ≤ t) (hn4 : 4 * t < Fintype.card P)
    (hn : (h - 1) + 2 * t < Fintype.card P) (hCR : ChildRel s H h T) {γ : List P}
    (hγ : γ ≠ []) (hv : IsVertex s γ) (hlt : γ.length < h) (hfaulty : ∀ a ∈ γ, a ∉ H)
    {q : P} (hq : q ∈ H) {L : Finset P} (hL : ∀ a ∈ L, a ∉ H) {T' : List P → V}
    (hT' : ∀ c ∈ children γ, c ∈ H → T' (γ ++ [c]) = T q (γ ++ [c]))
    (hns : ¬ Suspicious t L T' γ) : ∃ v, ∀ p ∈ H, red dflt h T p γ = v := by
  classical
  simp only [Suspicious, not_or, not_exists, not_forall_not, not_and, not_lt] at hns
  obtain ⟨⟨v, hmaj⟩, hcount⟩ := hns
  have hcount := hcount v hmaj
  refine ⟨v, fun p hp => ?_⟩
  set C := children γ with hCdef
  -- the correct children storing `v` in `T'`
  set A := C.filter fun c => c ∈ H ∧ T' (γ ++ [c]) = v with hA
  have hAred : ∀ c ∈ A, red dflt h T p (γ ++ [c]) = v := by
    intro c hc
    rw [hA, Finset.mem_filter] at hc
    have hcn : c ∉ γ := (Finset.mem_filter.1 hc.1).2
    rw [abs_correctness hH hn hCR hp hc.2.1 hγ (hv.append hcn) (by simp; omega),
      ← hCR q hq c hc.2.1 γ hγ (hv.append hcn) (by simp; omega), ← hT' c hc.1 hc.2.1, hc.2.2]
  -- counting: `|A| ≥ n - 2t`
  have hCcard : C.card = Fintype.card P - γ.length := card_children hv.2
  have hsplit1 := Finset.card_filter_add_card_filter_not (s := C) (· ∈ H)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := C.filter (· ∈ H)) (fun c => T' (γ ++ [c]) = v)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hA' : (C.filter fun c => c ∈ H ∧ T' (γ ++ [c]) = v) = A := rfl
  rw [hA'] at hsplit2
  -- faulty children, with the labels of `γ`, are at most `t`
  have hbad : (C.filter (· ∉ H)).card + γ.length ≤ t := by
    have := card_add_card_le hH (L := γ.toFinset) (X := C.filter (· ∉ H))
      (fun a ha => hfaulty a (List.mem_toFinset.1 ha))
      (by
        intro a ha
        rw [Finset.mem_filter] at ha
        exact ⟨ha.2, fun h' => (Finset.mem_filter.1 ha.1).2 (List.mem_toFinset.1 h')⟩)
    rwa [List.toFinset_card_of_nodup hv.2] at this
  -- correct children with other values are among those counted by the test
  have hother : (C.filter fun c => c ∈ H ∧ ¬ T' (γ ++ [c]) = v).card ≤ t := by
    refine le_trans (Finset.card_le_card ?_) (le_trans hcount (Nat.sub_le t L.card))
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, fun hcL => hL c hcL hc.2.1, hc.2.2⟩
  obtain ⟨k, hk⟩ : ∃ k, h - γ.length = k + 1 := ⟨h - γ.length - 1, by omega⟩
  rw [red, hk, resolve]
  apply majority_eq
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 (Finset.card_le_card (s := A) ?_))
  · rw [← hCdef]
    omega
  · intro c hc
    rw [Finset.mem_filter]
    refine ⟨(Finset.mem_filter.1 hc).1, ?_⟩
    have := hAred c hc
    rwa [red, show h - (γ ++ [c]).length = k by simp; omega] at this

end Abstract

/-! ## Facts about a run -/

section Fill

variable [DecidableEq P] {s : P} {dflt : V}

/-- `fill` at a vertex of the new level. -/
theorem fill_new {p q : P} {lev : ℕ} {st : BState P V} {ib : Option (Inbox P (Msg P V))}
    {L : Finset P} {α : List P} (hv : IsVertex s (α ++ [q])) (hl : (α ++ [q]).length = lev) :
    fill s dflt p lev st ib L (α ++ [q]) =
      if q ∈ L then dflt else if q = p then st.tree α
      else match ib with
        | some ib => claimed dflt ib q α
        | none => dflt := by
  simp only [fill, hv, hl, and_self, ite_true, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.reverse_reverse]
  rfl

/-- `fill` keeps the values away from the new level. -/
theorem fill_old {p : P} {lev : ℕ} {st : BState P V} {ib : Option (Inbox P (Msg P V))}
    {L : Finset P} {γ : List P} (hl : γ.length ≠ lev) :
    fill s dflt p lev st ib L γ = st.tree γ := by
  simp [fill, hl]

/-- `fill` only depends on whether the last label is masked. -/
theorem fill_congr {p q : P} {lev : ℕ} {st : BState P V} {ib : Option (Inbox P (Msg P V))}
    {L₁ L₂ : Finset P} {α : List P} (h₁ : q ∉ L₁) (h₂ : q ∉ L₂) :
    fill s dflt p lev st ib L₁ (α ++ [q]) = fill s dflt p lev st ib L₂ (α ++ [q]) := by
  by_cases hv : IsVertex s (α ++ [q]) ∧ (α ++ [q]).length = lev
  · rw [fill_new hv.1 hv.2, fill_new hv.1 hv.2]
    simp [h₁, h₂]
  · unfold fill
    rw [ite_eq_right hv, ite_eq_right hv]

end Fill

section Run

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- `p`'s state after `r` rounds of the run. -/
noncomputable def st (r : ℕ) (p : P) : BState P V :=
  stateAfter s dflt t d p (sc.input p) (hist ⊤ (algB s dflt t d R) sc r p) r

/-- What `p` receives in round `r + 1`. -/
noncomputable def inbox (r : ℕ) (p : P) : Inbox P (Msg P V) :=
  fun q => deliver ⊤ (algB s dflt t d R) sc (hist ⊤ (algB s dflt t d R) sc r) r q p

/-- `p`'s set of discovered processors at the end of round `r + 1`. -/
noncomputable def newFaulty (r : ℕ) (p : P) : Finset P :=
  (st s dflt t d R sc r p).faulty ∪
    discovered s t (height d r + 1) (st s dflt t d R sc r p).faulty
      (fill s dflt p (height d r + 1) (st s dflt t d R sc r p)
        (some (inbox s dflt t d R sc r p)) (st s dflt t d R sc r p).faulty)

/-- `p`'s tree at the end of round `r + 1`, before shifting. -/
noncomputable def pre (r : ℕ) (p : P) : List P → V :=
  fill s dflt p (height d r + 1) (st s dflt t d R sc r p) (some (inbox s dflt t d R sc r p))
    (newFaulty s dflt t d R sc r p)

/-- The state after `r` rounds only depends on the first `r` inboxes. -/
theorem stateAfter_take (p : P) (x : V) (h : History P (Msg P V)) {k r : ℕ} (hr : r ≤ k) :
    stateAfter s dflt t d p x (h.take k) r = stateAfter s dflt t d p x h r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stateAfter, ih (by omega), List.getElem?_take, show r < k by omega, ite_true]

theorem st_succ (r : ℕ) (p : P) :
    st s dflt t d R sc (r + 1) p =
      step s dflt t d p (height d r + 1) (st s dflt t d R sc r p)
        (some (inbox s dflt t d R sc r p)) := by
  have h1 : stateAfter s dflt t d p (sc.input p) (hist ⊤ (algB s dflt t d R) sc (r + 1) p) r =
      st s dflt t d R sc r p := by
    rw [st, ← take_hist ⊤ (algB s dflt t d R) sc (Nat.le_succ r) p,
      stateAfter_take s dflt t d p _ _ le_rfl]
  rw [st, stateAfter, h1, getElem?_hist ⊤ (algB s dflt t d R) sc (Nat.lt_succ_self r) p]
  rfl

theorem faulty_succ (r : ℕ) (p : P) :
    (st s dflt t d R sc (r + 1) p).faulty = newFaulty s dflt t d R sc r p := by
  rw [st_succ]; rfl

theorem tree_succ (r : ℕ) (p : P) :
    (st s dflt t d R sc (r + 1) p).tree =
      if height d r + 1 = d then
        fun γ => if γ = [s] then resolve dflt (pre s dflt t d R sc r p) (height d r) [s]
          else dflt
      else pre s dflt t d R sc r p := by
  rw [st_succ]; rfl

/-- **Delivery.** If `q` is correct, then at a vertex `α ++ [q]` of the level filled in round
`r + 1`, unless `q` is masked, every `p` stores the value `q` had at `α` after round `r`. -/
theorem fill_honest (hrel : sc.Reliable) {r : ℕ} {p q : P} (hq : q ∉ sc.byz) {α : List P}
    (hv : IsVertex s (α ++ [q])) (hl : (α ++ [q]).length = height d r + 1) {L : Finset P}
    (hL : q ∉ L) :
    fill s dflt p (height d r + 1) (st s dflt t d R sc r p) (some (inbox s dflt t d R sc r p))
      L (α ++ [q]) = (st s dflt t d R sc r q).tree α := by
  rw [fill_new hv hl]
  simp only [hL, ite_false]
  by_cases hqp : q = p
  · subst hqp
    simp
  · have hadj : (⊤ : SimpleGraph P).Adj q p := by simpa using hqp
    have hα : α.length = height d r := by simp at hl; omega
    simp [hqp, claimed, inbox, deliver_honest ⊤ (algB s dflt t d R) sc hrel hq hadj, algB_send,
      send, hα, hv, st]

end Run

/-! ### Rounds -/

theorem height_le_self (d r : ℕ) : height d r ≤ r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [height]; split_ifs <;> omega

theorem height_zero_iff {d : ℕ} (hd : 2 ≤ d) {r : ℕ} : height d r = 0 ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    have := (height_pos_le hd r (Nat.pos_of_ne_zero hr)).1
    omega
  · rintro rfl; rfl

/-- Before the decision round, the vertices filled in a round have length at most `t + 1`. -/
theorem height_lt_roundsB {t d : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t) {r : ℕ} (hr : r < roundsB t d) :
    height d r + 1 ≤ t + 1 := by
  have hlt : height d r < d := by
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · simp [height]; omega
    · exact (height_pos_le (by omega) r hr').2
  by_cases hx : t - 1 < d - 2
  · have hR : roundsB t d = t - 1 + 2 := by
      rw [roundsB, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]; omega
    have := height_le_self d r
    omega
  · have : 1 ≤ (t - 1) / (d - 2) := (Nat.one_le_div_iff (by omega)).2 (by omega)
    omega

/-! ### The invariant of a run -/

section Invariant

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- After `r` rounds, for correct `p` and `q`: (1) `p` has discovered only faulty processors;
(2) `p` stores at a vertex `α ++ [q]` below the root what `q` stores at `α`; (3) if the source is
correct, the root holds its input. -/
def Inv (r : ℕ) : Prop :=
  (∀ p, p ∉ sc.byz → ∀ b ∈ (st s dflt t d R sc r p).faulty, b ∈ sc.byz) ∧
  (∀ p, p ∉ sc.byz → ∀ q, q ∉ sc.byz → ∀ α : List P, α ≠ [] → IsVertex s (α ++ [q]) →
    (α ++ [q]).length ≤ height d r →
      (st s dflt t d R sc r p).tree (α ++ [q]) = (st s dflt t d R sc r q).tree α) ∧
  (s ∉ sc.byz → 0 < r → ∀ p, p ∉ sc.byz → (st s dflt t d R sc r p).tree [s] = sc.input s)

variable {s dflt t d R sc}

omit [Fintype P] [DecidableEq P] in
theorem honest_compl_ncard (hb : sc.byz.ncard ≤ t) : sc.honestᶜ.ncard ≤ t := by
  simpa [Scenario.honest] using hb

/-- **Soundness of fault discovery**, one round: no correct processor is discovered. -/
theorem newFaulty_byz (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (hn : 4 * t < Fintype.card P) {r : ℕ} (hlev : height d r + 1 ≤ t + 1)
    (hI : Inv s dflt t d R sc r) {p : P} (hp : p ∉ sc.byz) :
    ∀ b ∈ newFaulty s dflt t d R sc r p, b ∈ sc.byz := by
  classical
  intro b hb'
  rw [newFaulty, Finset.mem_union] at hb'
  rcases hb' with hb' | hb'
  · exact hI.1 p hp b hb'
  by_contra hbh
  simp only [discovered, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
  obtain ⟨-, α, hv, hlt, hsus⟩ := hb'
  -- the value that the correct children of `α ++ [b]` store
  set v : V := if α = [] then sc.input s else (st s dflt t d R sc r b).tree α with hvdef
  have hpar : ∀ c, c ∉ sc.byz → (st s dflt t d R sc r c).tree (α ++ [b]) = v := by
    intro c hc
    by_cases hα : α = []
    · subst hα
      have hbs : b = s := by simpa [IsVertex] using hv.1
      subst hbs
      have hr : 0 < r := by
        by_contra hr0
        have : r = 0 := by omega
        subst this
        simp [height] at hlt
      simp only [hvdef, ite_true, List.nil_append]
      exact hI.2.2 hbh hr c hc
    · rw [hvdef, ite_eq_right hα]
      exact hI.2.1 c hc b hbh α hα hv (by omega)
  refine not_suspicious (H := sc.honest) (honest_compl_ncard hb) hv.2 (by omega)
    (fun a ha => by simpa [Scenario.honest] using hI.1 p hp a ha) (v := v) ?_ hsus
  intro c hc hcH
  have hcn : c ∉ α ++ [b] := (Finset.mem_filter.1 hc).2
  have hcL : c ∉ (st s dflt t d R sc r p).faulty := fun h' => hcH (hI.1 p hp c h')
  rcases (show (α ++ [b] ++ [c]).length ≤ height d r + 1 by simp at hlt ⊢; omega).lt_or_eq
    with hl | hl
  · rw [fill_old (by omega), hI.2.1 p hp c hcH (α ++ [b]) (by simp) (hv.append hcn) (by omega)]
    exact hpar c hcH
  · rw [fill_honest s dflt t d R sc hrel hcH (hv.append hcn) hl hcL]
    exact hpar c hcH

/-- **Correct values travel.** At the end of round `r + 1`, before shifting, the trees of the
correct processors satisfy `ChildRel`. -/
theorem pre_childRel (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (hn : 4 * t < Fintype.card P) {r : ℕ} (hlev : height d r + 1 ≤ t + 1)
    (hI : Inv s dflt t d R sc r) :
    ChildRel s sc.honest (height d r + 1) (pre s dflt t d R sc r) := by
  intro p hp q hq α hα hv hl
  have hp' : p ∉ sc.byz := hp
  have hq' : q ∉ sc.byz := hq
  unfold pre
  rcases hl.lt_or_eq with hl | hl
  · rw [fill_old (by omega), fill_old (by simp at hl; omega)]
    exact hI.2.1 p hp' q hq' α hα hv (by omega)
  · rw [fill_honest s dflt t d R sc hrel hq' hv hl
      (fun h' => hq' (newFaulty_byz hrel hb hn hlev hI hp' q h')),
      fill_old (by simp at hl; omega)]

/-- With a correct source, at the end of every round, before shifting, the root of a correct
processor holds the source's input. -/
theorem pre_root (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 4 * t < Fintype.card P)
    (hd : 3 ≤ d) {r : ℕ} (hlev : height d r + 1 ≤ t + 1) (hI : Inv s dflt t d R sc r)
    (hs : s ∉ sc.byz) {p : P} (hp : p ∉ sc.byz) :
    pre s dflt t d R sc r p [s] = sc.input s := by
  unfold pre
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := fill_honest s dflt t d R sc hrel hs (r := 0) (α := []) (p := p) (by simp [IsVertex])
      (by simp [height]) (L := newFaulty s dflt t d R sc 0 p)
      (fun h' => hs (newFaulty_byz hrel hb hn hlev hI hp s h'))
    simpa [st, stateAfter] using this
  · have hpos := (height_pos_le (d := d) (by omega) r hr).1
    rw [fill_old (lev := height d r + 1) (by simp; omega)]
    exact hI.2.2 hs hr p hp

/-- The invariant is kept by a round. -/
theorem inv_succ (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 4 * t < Fintype.card P)
    (hd : 3 ≤ d) {r : ℕ} (hlev : height d r + 1 ≤ t + 1) (hI : Inv s dflt t d R sc r) :
    Inv s dflt t d R sc (r + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp b hb'
    rw [faulty_succ] at hb'
    exact newFaulty_byz hrel hb hn hlev hI hp b hb'
  · intro p hp q hq α hα hv hl
    rw [tree_succ, tree_succ]
    by_cases hsh : height d r + 1 = d
    · have h1 : height d (r + 1) = 1 := by simp [height, hsh]
      have h2 : 0 < α.length := List.length_pos_of_ne_nil hα
      simp at hl
      omega
    · have hh : height d (r + 1) = height d r + 1 := by simp [height, hsh]
      rw [ite_eq_right hsh, ite_eq_right hsh]
      exact pre_childRel hrel hb hn hlev hI p hp q hq α hα hv (by omega)
  · intro hs _ p hp
    rw [tree_succ]
    by_cases hsh : height d r + 1 = d
    · rw [ite_eq_left hsh]
      simp only [ite_true]
      have := abs_persist (dflt := dflt) (H := sc.honest) (honest_compl_ncard hb) (by omega)
        (pre_childRel hrel hb hn hlev hI) (γ := [s]) (by simp) (by simp [IsVertex]) (by simp)
        (fun q hq => pre_root hrel hb hn hd hlev hI hs hq) (p := p) hp
      simpa [red] using this
    · rw [ite_eq_right hsh]
      exact pre_root hrel hb hn hd hlev hI hs hp

/-- The invariant holds as long as the vertices stay short enough. -/
theorem inv_all (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 4 * t < Fintype.card P)
    (hd : 3 ≤ d) : ∀ r, (∀ r' < r, height d r' + 1 ≤ t + 1) → Inv s dflt t d R sc r
  | 0, _ => by
    refine ⟨fun p _ b hb' => by simp [st, stateAfter] at hb', ?_, fun _ h => absurd h (by omega)⟩
    intro p _ q _ α _ _ hl
    simp [height] at hl
  | r + 1, h => inv_succ hrel hb hn hd (h r (by omega))
      (inv_all hrel hb hn hd r fun r' hr' => h r' (by omega))

end Invariant

/-! ### Blocks -/

theorem height_succ_of_ne {d m : ℕ} (h : height d m + 1 ≠ d) :
    height d (m + 1) = height d m + 1 := by
  simp [height, h]

theorem height_succ_of_eq {d m : ℕ} (h : height d m + 1 = d) : height d (m + 1) = 1 := by
  simp [height, h]

/-- Block `k` starts after round `1 + k (d - 1)`, with only the root filled. During it, after
round `1 + k (d - 1) + j`, the paths have `j + 1` vertices. -/
theorem height_block {d : ℕ} (hd : 2 ≤ d) (k : ℕ) {j : ℕ} (hj : j ≤ d - 2) :
    height d (1 + k * (d - 1) + j) = j + 1 := by
  induction k generalizing j with
  | zero =>
    induction j with
    | zero => simp [height]
    | succ j ih =>
      have := ih (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at this ⊢
      rw [show 1 + (j + 1) = 1 + j + 1 by omega, height_succ_of_ne (by omega), this]
  | succ k ih =>
    induction j with
    | zero =>
      have := ih (j := d - 2) le_rfl
      rw [show 1 + (k + 1) * (d - 1) + 0 = 1 + k * (d - 1) + (d - 2) + 1 by
        rw [Nat.succ_mul]; omega, height_succ_of_eq (by omega)]
    | succ j ih' =>
      have := ih' (by omega)
      rw [show 1 + (k + 1) * (d - 1) + (j + 1) = 1 + (k + 1) * (d - 1) + j + 1 by omega,
        height_succ_of_ne (by omega), this]

section Block

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d R : ℕ}
  {sc : Scenario P V (Msg P V)}

/-- Discovered processors stay discovered. -/
theorem faulty_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p : P) :
    (st s dflt t d R sc r₁ p).faulty ⊆ (st s dflt t d R sc r₂ p).faulty := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    refine ih.trans ?_
    rw [faulty_succ, newFaulty]
    exact Finset.subset_union_left

/-- During a block the root keeps the value it got at the start of the block, after round
`r + 1 - height r`. -/
theorem root_stable (hd : 2 ≤ d) (p : P) :
    ∀ r, 0 < r → (st s dflt t d R sc r p).tree [s] =
      (st s dflt t d R sc (r + 1 - height d r) p).tree [s]
  | 0, h => absurd h (lt_irrefl 0)
  | r + 1, _ => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [height]
    have hpos := (height_pos_le hd r hr).1
    by_cases hsh : height d r + 1 = d
    · rw [height_succ_of_eq hsh]; rfl
    · rw [height_succ_of_ne hsh, tree_succ, ite_eq_right hsh, pre,
        fill_old (lev := height d r + 1) (by simp; omega), root_stable hd p r hr]
      congr 2
      omega

/-- Before shifting, the root also holds the value it got at the start of the block. -/
theorem pre_root_stable (hd : 2 ≤ d) (p : P) {r : ℕ} (hr : 0 < r) :
    pre s dflt t d R sc r p [s] = (st s dflt t d R sc (r + 1 - height d r) p).tree [s] := by
  have hpos := (height_pos_le hd r hr).1
  rw [pre, fill_old (lev := height d r + 1) (by simp; omega), root_stable hd p r hr]

/-- **Fault masking.** If `p` had discovered `b` by the start of the block, then `p` stores the
default at every vertex `α ++ [b]` below the root. -/
theorem pre_masked (hd : 2 ≤ d) (p : P) :
    ∀ r, ∀ α b, IsVertex s (α ++ [b]) → 2 ≤ (α ++ [b]).length →
      (α ++ [b]).length ≤ height d r + 1 →
      b ∈ (st s dflt t d R sc (r + 1 - height d r) p).faulty →
      pre s dflt t d R sc r p (α ++ [b]) = dflt
  | r, α, b, hv, h2, hl, hb => by
    rcases hl.lt_or_eq with hl | hl
    · -- an older level: the value was stored in an earlier round of the block
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp [height] at hl
        · omega⟩
      have hsh : height d r' + 1 ≠ d := by
        intro hsh
        rw [height_succ_of_eq hsh] at hl
        omega
      rw [pre, fill_old (lev := height d (r' + 1) + 1) (by omega),
        tree_succ, ite_eq_right hsh]
      rw [height_succ_of_ne hsh] at hl hb
      exact pre_masked hd p r' α b hv h2 (by omega)
        (by rwa [show r' + 1 + 1 - (height d r' + 1) = r' + 1 - height d r' by omega] at hb)
    · -- the new level: `b` is masked
      rw [pre, fill_new hv hl]
      have hpos : 1 ≤ height d r := by omega
      have hsub := faulty_mono (s := s) (dflt := dflt) (t := t) (d := d) (R := R) (sc := sc)
        (show r + 1 - height d r ≤ r by omega) p
      have : b ∈ newFaulty s dflt t d R sc r p := by
        rw [newFaulty]
        exact Finset.mem_union_left _ (hsub hb)
      simp [this]

end Block

section BadBlock

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d R : ℕ}
  {sc : Scenario P V (Msg P V)}

omit [Fintype P] [DecidableEq P] in
theorem _root_.ShiftingGears.Exponential.IsVertex.getElem_zero {l : List P} (hl : IsVertex s l) (h0 : 0 < l.length) :
    l[0] = s := by
  cases l with
  | nil => simp at h0
  | cons a l => simpa [IsVertex] using hl.1

omit [Fintype P] [DecidableEq P] in
/-- The prefix of a vertex ending at its `i`-th label is a vertex. -/
theorem _root_.ShiftingGears.Exponential.IsVertex.take_append {l : List P} (hl : IsVertex s l) {i : ℕ} (hi : i < l.length) :
    IsVertex s (l.take i ++ [l[i]]) := by
  rw [List.take_append_getElem hi]
  refine ⟨?_, hl.2.sublist (List.take_sublist _ _)⟩
  rw [List.head?_take, ite_eq_right (by omega)]
  exact hl.1

/-- **A block without agreement.** If at the end of a round (before shifting) the root is not
common, then the source is faulty and some path `l` from the root to a leaf has only faulty
labels, none of them detected (discovered by every correct processor) at the start of the
block, and all its internal labels below the root discovered by every correct processor during
the block. -/
theorem block_bad (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 4 * t < Fintype.card P)
    (hd : 3 ≤ d) {r : ℕ} (hlev : height d r + 1 ≤ t + 1)
    (hI : Inv s dflt t d R sc r)
    (hnc : ¬ AbsCommon dflt sc.honest (height d r + 1) (pre s dflt t d R sc r) [s]) :
    ∃ l : List P, IsVertex s l ∧ l.length = height d r + 1 ∧ (∀ a ∈ l, a ∈ sc.byz) ∧
      (∀ i (hi : i < l.length), 1 ≤ i →
        ∃ p, p ∉ sc.byz ∧ l[i] ∉ (st s dflt t d R sc (r + 1 - height d r) p).faulty) ∧
      (∀ i (hi : i < l.length), 1 ≤ i → i + 1 < l.length →
        ∀ p, p ∉ sc.byz → l[i] ∈ newFaulty s dflt t d R sc r p) := by
  classical
  have hH := honest_compl_ncard hb
  have hn' : (height d r + 1 - 1) + 2 * t < Fintype.card P := by omega
  have hCR := pre_childRel hrel hb hn hlev hI
  have hroot : IsVertex s [s] := by simp [IsVertex]
  -- there is a path without a common vertex
  have hnF : ¬ AbsFrontier s dflt sc.honest (height d r + 1) (pre s dflt t d R sc r) [s] :=
    fun hF => hnc (abs_frontier hroot (by simp) hF)
  simp only [AbsFrontier, not_forall, not_exists, not_and] at hnF
  obtain ⟨l, hlv, hll, hsl, hbad⟩ := hnF
  have hne : ∀ i, 1 ≤ i → i < l.length → l.take i ≠ [] := by
    intro i h1 hi h'
    have := congrArg List.length h'
    rw [List.length_take, List.length_nil] at this
    omega
  have hγne : ∀ i (hi : i < l.length), l.take i ++ [l[i]] ≠ [] := fun i _ =>
    List.ne_nil_of_mem (List.mem_append_right _ (List.mem_singleton_self _))
  have hlen : ∀ i (hi : i < l.length), (l.take i ++ [l[i]]).length = i + 1 := by
    intro i hi
    simp
    omega
  have hpre : ∀ i (hi : i < l.length),
      ¬ AbsCommon dflt sc.honest (height d r + 1) (pre s dflt t d R sc r) (l.take i ++ [l[i]]) := by
    intro i hi
    apply hbad
    · rw [List.take_append_getElem hi, List.prefix_take_iff]
      exact ⟨hsl, by simp⟩
    · rw [List.take_append_getElem hi]
      exact List.take_prefix _ _
  -- the source is faulty
  have hs_byz : s ∈ sc.byz := by
    by_contra hs
    apply hnc
    intro p hp q hq
    rw [abs_persist hH hn' hCR (by simp) hroot (by simp)
        (fun q hq => pre_root hrel hb hn hd hlev hI hs hq) hp,
      abs_persist hH hn' hCR (by simp) hroot (by simp)
        (fun q hq => pre_root hrel hb hn hd hlev hI hs hq) hq]
  -- the other labels are faulty
  have hl_byz : ∀ i (hi : i < l.length), 1 ≤ i → l[i] ∈ sc.byz := by
    intro i hi h1
    have hli := hlen i hi
    by_contra hq
    apply hpre i hi
    intro p hp p' hp'
    rw [abs_correctness hH hn' hCR hp hq (hne i h1 hi) (hlv.take_append hi) (by omega),
      abs_correctness hH hn' hCR hp' hq (hne i h1 hi) (hlv.take_append hi) (by omega)]
  have hall : ∀ a ∈ l, a ∈ sc.byz := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [hlv.getElem_zero hi]
      exact hs_byz
    · exact hl_byz i hi h1
  refine ⟨l, hlv, hll, hall, ?_, ?_⟩
  · -- no label was detected at the start of the block: its vertices would be masked
    intro i hi h1
    have hli := hlen i hi
    by_contra hdet
    simp only [not_exists, not_and, not_not] at hdet
    apply hpre i hi
    intro p hp p' hp'
    have hmask : ∀ q ∈ sc.honest, pre s dflt t d R sc r q (l.take i ++ [l[i]]) = dflt :=
      fun q hq => pre_masked (by omega) q r _ _ (hlv.take_append hi) (by omega) (by omega)
        (hdet q hq)
    rw [abs_persist hH hn' hCR (hγne i hi) (hlv.take_append hi) (by omega) hmask hp,
      abs_persist hH hn' hCR (hγne i hi) (hlv.take_append hi) (by omega) hmask hp']
  · -- every internal label is discovered by every correct processor, by Corollary 1
    intro i hi h1 hi2 q hq
    have hli := hlen i hi
    by_contra hnot
    apply hpre i hi
    rw [newFaulty, Finset.mem_union, not_or] at hnot
    have hns : ¬ Suspicious t (st s dflt t d R sc r q).faulty
        (fill s dflt q (height d r + 1) (st s dflt t d R sc r q)
          (some (inbox s dflt t d R sc r q)) (st s dflt t d R sc r q).faulty)
        (l.take i ++ [l[i]]) := by
      intro hsus
      apply hnot.2
      simp only [discovered, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnot.1, l.take i, hlv.take_append hi, by omega, hsus⟩
    obtain ⟨v, hv⟩ := abs_hidden (dflt := dflt) hH hn hn' hCR (hγne i hi) (hlv.take_append hi)
      (by omega)
      (fun a ha haH => haH (hall a (by
        rw [List.take_append_getElem hi] at ha
        exact List.mem_of_mem_take ha)))
      (q := q) hq (L := (st s dflt t d R sc r q).faulty)
      (fun a ha haH => haH (hI.1 q hq a ha))
      (fun c _ hcH => fill_congr (fun h' => hcH (hI.1 q hq c h'))
        (fun h' => hcH (newFaulty_byz hrel hb hn hlev hI hq c h')))
      hns
    intro p hp p' hp'
    rw [hv p hp, hv p' hp']

end BadBlock

/-! ### Counting the detected faults -/

section Final

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d : ℕ}
  {sc : Scenario P V (Msg P V)}

open Classical in
/-- The processors *detected* after `r` rounds: discovered by every correct processor. -/
noncomputable def detected (s : P) (dflt : V) (t d R : ℕ) (sc : Scenario P V (Msg P V))
    (r : ℕ) : Finset P :=
  Finset.univ.filter fun b => ∀ p, p ∉ sc.byz → b ∈ (st s dflt t d R sc r p).faulty

/-- The correct processors agree on the root after `r` rounds. -/
def RootAgree (s : P) (dflt : V) (t d R : ℕ) (sc : Scenario P V (Msg P V)) (r : ℕ) : Prop :=
  ∃ v, ∀ p, p ∉ sc.byz → (st s dflt t d R sc r p).tree [s] = v

omit [Fintype P] [DecidableEq P] in
theorem roundsB_eq :
    roundsB t d = 1 + (t - 1) / (d - 2) * (d - 1) + (t - 1) % (d - 2) + 1 := by
  unfold roundsB
  rw [Nat.mul_comm]
  omega

omit [Fintype P] [DecidableEq P] in
theorem path_drop {l : List P} (hlv : IsVertex s l) (hpos : 0 < l.length) :
    s ∉ l.drop 1 ∧ (l.drop 1).Nodup := by
  cases l with
  | nil => simp at hpos
  | cons a l =>
    have ha : a = s := by simpa [IsVertex] using hlv.1
    subst ha
    simpa using (List.nodup_cons.1 hlv.2)

omit [DecidableEq P] in
/-- There is a correct processor. -/
theorem exists_honest (hb : sc.byz.ncard ≤ t) (hn : 4 * t < Fintype.card P) :
    ∃ p, p ∉ sc.byz := by
  by_contra h
  simp only [not_exists, not_not] at h
  have : sc.byz = Set.univ := Set.eq_univ_of_forall h
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card] at hb
  omega

theorem detected_byz (hb : sc.byz.ncard ≤ t) (hn : 4 * t < Fintype.card P) {R r : ℕ}
    (hI : Inv s dflt t d R sc r) {b : P} (hbD : b ∈ detected s dflt t d R sc r) :
    b ∈ sc.byz := by
  classical
  obtain ⟨p, hp⟩ := exists_honest hb hn
  simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and] at hbD
  exact hI.1 p hp b (hbD p hp)

theorem detected_mono {R r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    detected s dflt t d R sc r₁ ⊆ detected s dflt t d R sc r₂ := by
  classical
  intro b hbD
  simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and] at hbD ⊢
  exact fun p hp => faulty_mono h p (hbD p hp)

/-- If the correct processors agree on the root at the start of a block, the root is common at
every later round of the block. -/
theorem common_of_rootAgree (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (hn : 4 * t < Fintype.card P) (hd : 3 ≤ d) {R r : ℕ} (hr : 0 < r)
    (hlev : height d r + 1 ≤ t + 1) (hI : Inv s dflt t d R sc r)
    (hA : RootAgree s dflt t d R sc (r + 1 - height d r)) :
    AbsCommon dflt sc.honest (height d r + 1) (pre s dflt t d R sc r) [s] := by
  obtain ⟨v, hv⟩ := hA
  have hall : ∀ q ∈ sc.honest, pre s dflt t d R sc r q [s] = v := fun q hq => by
    rw [pre_root_stable (by omega) q hr]
    exact hv q hq
  have hCR := pre_childRel hrel hb hn hlev hI
  intro p hp q hq
  rw [abs_persist (honest_compl_ncard hb) (by omega) hCR (by simp) (by simp [IsVertex]) (by simp)
      hall hp,
    abs_persist (honest_compl_ncard hb) (by omega) hCR (by simp) (by simp [IsVertex]) (by simp)
      hall hq]

/-- If the root is common at the end of a block, the correct processors agree on the root of the
next block. -/
theorem rootAgree_of_common (hb : sc.byz.ncard ≤ t) (hn : 4 * t < Fintype.card P) {R r : ℕ}
    (hsh : height d r + 1 = d)
    (hc : AbsCommon dflt sc.honest (height d r + 1) (pre s dflt t d R sc r) [s]) :
    RootAgree s dflt t d R sc (r + 1) := by
  obtain ⟨p₀, hp₀⟩ := exists_honest hb hn
  refine ⟨red dflt (height d r + 1) (pre s dflt t d R sc r) p₀ [s], fun p hp => ?_⟩
  rw [tree_succ, ite_eq_left hsh]
  simp only [ite_true]
  have := hc p hp p₀ hp₀
  simpa [red] using this


/-- **Agreement at the decision round.** With `t - 1 = (d - 2) x + y`: if the root were not
common at the end, the correct processors would never agree on the root of a block, so each of
the `x` full blocks detects `d - 2` new faulty processors other than the source, and the last
block has a path of `y + 1` further faulty labels below the faulty source: `t + 1` faults. -/
theorem final_common (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 4 * t < Fintype.card P)
    (hd : 3 ≤ d) (ht : 1 ≤ t) :
    AbsCommon dflt sc.honest (height d (roundsB t d - 1) + 1)
      (pre s dflt t d (roundsB t d) sc (roundsB t d - 1)) [s] := by
  classical
  set R := roundsB t d with hRdef
  set x := (t - 1) / (d - 2) with hx
  set y := (t - 1) % (d - 2) with hy
  have hdiv : x * (d - 2) + y = t - 1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (t - 1) (d - 2)
  have hylt : y < d - 2 := Nat.mod_lt _ (by omega)
  have hReq : R = 1 + x * (d - 1) + y + 1 := roundsB_eq
  have hlev : ∀ r, r < R → height d r + 1 ≤ t + 1 := fun r hr => height_lt_roundsB hd ht hr
  have hI : ∀ r, r < R → Inv s dflt t d R sc r := fun r hr =>
    inv_all hrel hb hn hd r (fun r' hr' => hlev r' (by omega))
  have hmul : ∀ k, (k + 1) * (d - 1) = k * (d - 1) + (d - 1) := fun k => Nat.succ_mul k (d - 1)
  -- the last round of full block `k` is round `1 + k (d - 1) + (d - 2) + 1`
  have hrk_h : ∀ k, height d (1 + k * (d - 1) + (d - 2)) = d - 1 := fun k => by
    rw [height_block (by omega) k le_rfl]; omega
  have hrk_end : ∀ k, 1 + k * (d - 1) + (d - 2) + 1 = 1 + (k + 1) * (d - 1) := fun k => by
    rw [hmul]; omega
  have hrk_start : ∀ k, 1 + k * (d - 1) + (d - 2) + 1 - height d (1 + k * (d - 1) + (d - 2)) =
      1 + k * (d - 1) := fun k => by rw [hrk_h]; omega
  have hrk_lt : ∀ k, k < x → 1 + k * (d - 1) + (d - 2) < R := fun k hk => by
    have := Nat.mul_le_mul_right (d - 1) (show k + 1 ≤ x by omega)
    rw [hmul] at this
    omega
  -- the decision round is round `rf + 1`, in block `x`
  set rf := 1 + x * (d - 1) + y with hrf
  have hrf_h : height d rf = y + 1 := height_block (by omega) x (by omega)
  have hrf_start : rf + 1 - height d rf = 1 + x * (d - 1) := by rw [hrf_h]; omega
  have hrf_lt : rf < R := by omega
  rw [show R - 1 = rf by omega]
  by_contra hnc
  -- (1) the correct processors never agree on the root of a block
  have hnoA : ∀ k, k ≤ x → ¬ RootAgree s dflt t d R sc (1 + k * (d - 1)) := by
    intro k hk hA
    have hfwd : ∀ j, k + j ≤ x → RootAgree s dflt t d R sc (1 + (k + j) * (d - 1)) := by
      intro j
      induction j with
      | zero => intro _; simpa using hA
      | succ j ih =>
        intro hj
        have hA' := ih (by omega)
        have hlt := hrk_lt (k + j) (by omega)
        have hc := common_of_rootAgree hrel hb hn hd (by omega) (hlev _ hlt) (hI _ hlt)
          (by rwa [hrk_start])
        have h1 := rootAgree_of_common hb hn (by rw [hrk_h]; omega) hc
        rw [hrk_end] at h1
        rwa [show k + (j + 1) = k + j + 1 by omega]
    have hAx := hfwd (x - k) (by omega)
    rw [show k + (x - k) = x by omega] at hAx
    exact hnc (common_of_rootAgree hrel hb hn hd (by omega) (hlev _ hrf_lt) (hI _ hrf_lt)
      (by rwa [hrf_start]))
  -- (2) each full block detects `d - 2` new faults other than the source
  have hcount : ∀ k, k ≤ x →
      k * (d - 2) ≤ ((detected s dflt t d R sc (1 + k * (d - 1))).erase s).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have hrlt := hrk_lt k (by omega)
      have hnc_k : ¬ AbsCommon dflt sc.honest (height d (1 + k * (d - 1) + (d - 2)) + 1)
          (pre s dflt t d R sc (1 + k * (d - 1) + (d - 2))) [s] := fun hc =>
        hnoA (k + 1) hk (by
          have := rootAgree_of_common hb hn (by rw [hrk_h]; omega) hc
          rwa [hrk_end] at this)
      obtain ⟨l, hlv, hll, -, hnew, hdet⟩ :=
        block_bad hrel hb hn hd (hlev _ hrlt) (hI _ hrlt) hnc_k
      rw [hrk_h] at hll
      obtain ⟨hsl, hnd⟩ := path_drop hlv (by omega)
      set A' := ((l.drop 1).take (d - 2)).toFinset with hA'
      have hA'card : A'.card = d - 2 := by
        rw [hA', List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _))]
        simp
        omega
      -- decoding the members of `A'`
      have hdec : ∀ a ∈ A', ∃ i, ∃ hi : i < l.length, 1 ≤ i ∧ i + 1 < l.length ∧ l[i] = a := by
        intro a ha
        rw [hA', List.mem_toFinset, List.mem_take_iff_getElem] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        simp only [List.length_drop, List.getElem_drop] at hj ⊢
        exact ⟨1 + j, by omega, by omega, by omega, rfl⟩
      have hsub : A' ⊆ (detected s dflt t d R sc (1 + (k + 1) * (d - 1))).erase s := by
        intro a ha
        rw [Finset.mem_erase]
        refine ⟨fun h => hsl (h ▸ List.mem_of_mem_take (List.mem_toFinset.1 ha)), ?_⟩
        obtain ⟨i, hi, h1, hi2, rfl⟩ := hdec a ha
        simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and]
        intro p hp
        rw [← hrk_end, faulty_succ]
        exact hdet i hi h1 hi2 p hp
      have hdisj : Disjoint A' ((detected s dflt t d R sc (1 + k * (d - 1))).erase s) := by
        rw [Finset.disjoint_left]
        intro a ha haD
        obtain ⟨i, hi, h1, -, rfl⟩ := hdec a ha
        obtain ⟨p, hp, hnot⟩ := hnew i hi h1
        rw [hrk_start] at hnot
        simp only [detected, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and] at haD
        exact hnot (haD.2 p hp)
      have hmono : (detected s dflt t d R sc (1 + k * (d - 1))).erase s ⊆
          (detected s dflt t d R sc (1 + (k + 1) * (d - 1))).erase s :=
        Finset.erase_subset_erase _ (detected_mono (by rw [hmul]; omega))
      have := Finset.card_le_card (Finset.union_subset hsub hmono)
      rw [Finset.card_union_of_disjoint hdisj] at this
      rw [Nat.succ_mul]
      omega
  -- (3) the last block: `t + 1` faulty processors
  obtain ⟨l, hlv, hll, hall, hnew, -⟩ := block_bad hrel hb hn hd (hlev _ hrf_lt) (hI _ hrf_lt) hnc
  rw [hrf_h] at hll
  obtain ⟨hsl, hnd⟩ := path_drop hlv (by omega)
  have hs_byz : s ∈ sc.byz := by
    have := hall l[0] (List.getElem_mem (by omega))
    rwa [hlv.getElem_zero (by omega)] at this
  set A := (l.drop 1).toFinset with hA
  set D := (detected s dflt t d R sc (1 + x * (d - 1))).erase s with hD
  have hAcard : A.card = y + 1 := by
    rw [hA, List.toFinset_card_of_nodup hnd]
    simp
    omega
  have hdisj : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro a ha haD
    rw [hA, List.mem_toFinset, List.mem_iff_getElem] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    simp only [List.length_drop] at hj ⊢
    obtain ⟨p, hp, hnot⟩ := hnew (1 + j) (by omega) (by omega)
    rw [hrf_start] at hnot
    simp only [hD, detected, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, List.getElem_drop] at haD
    exact hnot (haD.2 p hp)
  have hsAD : s ∉ A ∪ D := by
    rw [Finset.mem_union, not_or]
    exact ⟨fun h => hsl (List.mem_toFinset.1 h), Finset.notMem_erase s _⟩
  have hBsub : ((insert s (A ∪ D) : Finset P) : Set P) ⊆ sc.byz := by
    intro b hbB
    simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_coe] at hbB
    rcases hbB with rfl | hbA | hbD
    · exact hs_byz
    · exact hall b (List.mem_of_mem_drop (List.mem_toFinset.1 hbA))
    · exact detected_byz hb hn (hI _ (by omega)) (Finset.mem_of_mem_erase hbD)
  have hle := Set.ncard_le_ncard hBsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hsAD,
    Finset.card_union_of_disjoint hdisj] at hle
  have hkx : x * (d - 2) ≤ D.card := hcount x le_rfl
  omega

end Final

/-! ### Decisions -/

section Decide

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- Every party decides at the end of round `R`, and not before. -/
theorem status_eq (r : ℕ) (p : P) :
    status ⊤ (algB s dflt t d R) sc r p =
      if r = R then
        some (resolve dflt (st s dflt t d R sc r p).tree (height d R - 1) [s])
      else none := by
  simp only [status, algB_decide, length_hist]
  rfl

omit [Fintype P] [DecidableEq P] in
/-- The decision round is not a shift: the last block is shorter than `d - 1` rounds. -/
theorem height_pred_roundsB {t d : ℕ} (hd : 3 ≤ d) :
    height d (roundsB t d - 1) + 1 < d := by
  rw [roundsB_eq, show 1 + (t - 1) / (d - 2) * (d - 1) + (t - 1) % (d - 2) + 1 - 1 =
    1 + (t - 1) / (d - 2) * (d - 1) + (t - 1) % (d - 2) by omega,
    height_block (by omega) _ (by have := Nat.mod_lt (t - 1) (show 0 < d - 2 by omega); omega)]
  have := Nat.mod_lt (t - 1) (show 0 < d - 2 by omega)
  omega

variable {s dflt t d sc}

/-- The decision of `p` is its reduced value of the root of its last tree. -/
theorem decide_value (hd : 3 ≤ d) (p : P) :
    resolve dflt (st s dflt t d (roundsB t d) sc (roundsB t d) p).tree
        (height d (roundsB t d) - 1) [s] =
      red dflt (height d (roundsB t d - 1) + 1)
        (pre s dflt t d (roundsB t d) sc (roundsB t d - 1)) p [s] := by
  have hlt := height_pred_roundsB (t := t) hd
  have hpos : 0 < roundsB t d := by unfold roundsB; omega
  obtain ⟨r, hr⟩ : ∃ r, roundsB t d = r + 1 := ⟨roundsB t d - 1, by omega⟩
  rw [hr, Nat.add_sub_cancel] at hlt ⊢
  rw [tree_succ, ite_eq_right (by omega), height_succ_of_ne (by omega)]
  simp [red]

theorem decides_iff (hd : 3 ≤ d) (p : P) (o : V) :
    Decides ⊤ (algB s dflt t d (roundsB t d)) sc p o ↔
      red dflt (height d (roundsB t d - 1) + 1)
        (pre s dflt t d (roundsB t d) sc (roundsB t d - 1)) p [s] = o := by
  rw [decides_iff_firstSome, firstSome_iff_of_ne (roundsB t d)
    (fun r hr => by rw [status_eq, ite_eq_right hr]), status_eq, ite_eq_left rfl,
    decide_value hd, Option.some.injEq]

end Decide

/-- **Theorem 2 and the Proposition for Algorithm B** (Section 4). If `t ≥ 1`, `4 t < n` and
`d ≥ 3`, Algorithm B solves Byzantine broadcast against at most `t` Byzantine parties, and every
honest party decides within `roundsB t d = (d - 1) x + y + 2` rounds, where
`t - 1 = (d - 2) x + y` and `y < d - 2`. -/
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d : ℕ)
    (hd : 3 ≤ d) (ht : 1 ≤ t) (hn : 4 * t < Fintype.card P) :
    Solves ⊤ (algB s dflt t d (roundsB t d)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algB s dflt t d (roundsB t d)) sc (roundsB t d) := by
  refine ⟨fun sc hZ hrel => ?_, fun sc p _ => ⟨roundsB t d, le_rfl, _, by
    rw [status_eq, ite_eq_left rfl]⟩⟩
  have hb : sc.byz.ncard ≤ t := by simpa using hZ
  have hR : roundsB t d - 1 < roundsB t d := by unfold roundsB; omega
  have hlev := height_lt_roundsB hd ht hR
  have hI := inv_all (s := s) (dflt := dflt) (R := roundsB t d) hrel hb hn hd (roundsB t d - 1)
    (fun r' hr' => height_lt_roundsB hd ht (by omega))
  refine ⟨fun p _ => ⟨_, (decides_iff hd p _).2 rfl⟩, fun hs p hp => (decides_iff hd p _).2 ?_,
    fun p hp q hq v w hv hw => ?_⟩
  · -- validity: the Persistence Lemma at the root
    exact abs_persist (honest_compl_ncard hb) (by omega) (pre_childRel hrel hb hn hlev hI)
      (by simp) (by simp [IsVertex]) (by simp) (fun q hq => pre_root hrel hb hn hd hlev hI hs hq)
      hp
  · -- agreement: the root is common
    rw [decides_iff hd] at hv hw
    rw [← hv, ← hw]
    exact final_common hrel hb hn hd ht p hp q hq

end ShiftingGears.AlgorithmB
