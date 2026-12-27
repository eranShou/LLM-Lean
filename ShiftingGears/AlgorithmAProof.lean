import ShiftingGears.AlgorithmA
import ShiftingGears.AlgorithmBProof

/-!
# Algorithm A: the proof

## Facts about a family of trees, for `resolve'`

As for Algorithm B, the lemmas are stated for any family of trees `T p` of height `h` whose
correct labels pass values on (`ChildRel`). The reduction is now `resolve'`: the unique value
occurring at least `t + 1` times among the children, or `⊥`.
-/

namespace ShiftingGears.AlgorithmA

open Cslib.Byzantine.LockStep ShiftingGears.Exponential
open ShiftingGears.AlgorithmB (height fill BState Suspicious discovered IsMajority ChildRel
  card_add_card_le not_suspicious fill_new fill_old fill_congr height_le_self
  height_succ_of_ne height_succ_of_eq height_block height_pos_le honest_compl_ncard path_drop)

variable {P V : Type*}

section Abstract

variable [Fintype P] [DecidableEq P] (s : P) (H : Set P) (t h : ℕ) (T : P → List P → V)

/-- The reduced value of `α`, under `resolve'`, in `p`'s tree of height `h`. -/
noncomputable def red' (p : P) (α : List P) : Option V :=
  resolve' t (T p) (h - α.length) α

/-- `α` is common under `resolve'`. -/
def Common' (α : List P) : Prop :=
  ∀ p ∈ H, ∀ q ∈ H, red' t h T p α = red' t h T q α

/-- Every path from `α` to a leaf contains a common vertex. -/
def Frontier' (α : List P) : Prop :=
  ∀ l, IsVertex s l → l.length = h → α <+: l → ∃ β, α <+: β ∧ β <+: l ∧ Common' H t h T β

variable {s H t h T}

omit [Fintype P] [DecidableEq P] in
open Classical in
theorem frequent_eq_of {C : Finset P} {f : P → Option V} {x : Option V}
    (hx : t + 1 ≤ (C.filter (f · = x)).card)
    (hy : ∀ y, y ≠ x → (C.filter (f · = y)).card ≤ t) : frequent t C f = x :=
  frequent_eq t ⟨x, hx, fun y hy' => by
    by_contra hne
    have := hy y hne
    omega⟩ hx

omit [Fintype P] [DecidableEq P] in
open Classical in
/-- If `x` occurs at least `t + 1` times, `frequent` returns `x` or `⊥`. -/
theorem frequent_cases {C : Finset P} {f : P → Option V} {x : Option V}
    (hx : t + 1 ≤ (C.filter (f · = x)).card) :
    frequent t C f = x ∨ frequent t C f = none := by
  unfold frequent
  split_ifs with h
  · exact Or.inl (h.unique h.exists.choose_spec hx)
  · exact Or.inr rfl

omit [Fintype P] [DecidableEq P] in
theorem frequent_congr {C : Finset P} {f g : P → Option V} (h : ∀ c ∈ C, f c = g c) :
    frequent t C f = frequent t C g := by
  classical
  have hf : ∀ x, C.filter (f · = x) = C.filter (g · = x) := fun x =>
    Finset.filter_congr (fun c hc => by rw [h c hc])
  simp only [frequent, hf]

omit [DecidableEq P] in
open Classical in
/-- At most `t` members of any set are faulty. -/
theorem card_filter_faulty (hH : Hᶜ.ncard ≤ t) (C : Finset P) :
    (C.filter (· ∉ H)).card ≤ t := by
  have hsub : ((C.filter (· ∉ H) : Finset P) : Set P) ⊆ Hᶜ := by
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
    exact hx.2
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at this
  omega

open Classical in
/-- If the labels of `γ` are all faulty, the faulty children of `γ` and the labels of `γ` are at
most `t`. -/
theorem card_faulty_children (hH : Hᶜ.ncard ≤ t) {γ : List P} (hγ : γ.Nodup)
    (hf : ∀ a ∈ γ, a ∉ H) : ((children γ).filter (· ∉ H)).card + γ.length ≤ t := by
  have := card_add_card_le hH (L := γ.toFinset) (X := (children γ).filter (· ∉ H))
    (fun a ha => hf a (List.mem_toFinset.1 ha))
    (by
      intro a ha
      rw [Finset.mem_filter] at ha
      exact ⟨ha.2, fun h' => (Finset.mem_filter.1 ha.1).2 (List.mem_toFinset.1 h')⟩)
  rwa [List.toFinset_card_of_nodup hγ] at this

/-- Unfolding `red'` at an internal vertex. -/
theorem red'_internal {p : P} {γ : List P} {k : ℕ} (hk : h - γ.length = k + 1) :
    red' t h T p γ = frequent t (children γ) fun c => red' t h T p (γ ++ [c]) := by
  rw [red', hk, resolve']
  congr 1
  funext c
  rw [red', show h - (γ ++ [c]).length = k by simp; omega]

/-- The reduced value of an internal vertex is `v` if the reduced value of every correct child
is `v`. Here `h + 2 t ≤ n` makes the correct children at least `t + 1`. -/
theorem red'_of_children (hH : Hᶜ.ncard ≤ t) (hn : h + 2 * t ≤ Fintype.card P)
    {p : P} {γ : List P} (hv : IsVertex s γ) (hlt : γ.length < h) {v : V}
    (hc : ∀ c ∈ children γ, c ∈ H → red' t h T p (γ ++ [c]) = some v) :
    red' t h T p γ = some v := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, h - γ.length = k + 1 := ⟨h - γ.length - 1, by omega⟩
  rw [red'_internal hk]
  have hC := card_children hv.2
  have hsplit := Finset.card_filter_add_card_filter_not (s := children γ) (· ∈ H)
  have hbad := card_filter_faulty hH (children γ)
  apply frequent_eq_of
  · refine le_trans ?_ (Finset.card_le_card (s := (children γ).filter (· ∈ H)) ?_)
    · omega
    · intro c hc'
      rw [Finset.mem_filter] at hc' ⊢
      exact ⟨hc'.1, hc c hc'.1 hc'.2⟩
  · intro y hy
    refine le_trans (Finset.card_le_card ?_) hbad
    intro c hc'
    rw [Finset.mem_filter] at hc' ⊢
    exact ⟨hc'.1, fun hcH => hy (hc'.2 ▸ hc c hc'.1 hcH)⟩

/-- **Correctness Lemma** for `resolve'`. -/
theorem abs_correctness' (hH : Hᶜ.ncard ≤ t) (hn : h + 2 * t ≤ Fintype.card P)
    (hCR : ChildRel s H h T) {p q : P} (hp : p ∈ H) (hq : q ∈ H) {β : List P} (hβ : β ≠ [])
    (hv : IsVertex s (β ++ [q])) (hl : (β ++ [q]).length ≤ h) :
    red' t h T p (β ++ [q]) = some (T q β) := by
  suffices H' : ∀ k β q, q ∈ H → β ≠ [] → IsVertex s (β ++ [q]) →
      (β ++ [q]).length + k = h → red' t h T p (β ++ [q]) = some (T q β)
    from H' (h - (β ++ [q]).length) β q hq hβ hv (by omega)
  intro k
  induction k with
  | zero =>
    intro β q hq hβ hv hl
    rw [red', show h - (β ++ [q]).length = 0 by omega, resolve']
    rw [hCR p hp q hq β hβ hv (by omega)]
  | succ k ih =>
    intro β q hq hβ hv hl
    apply red'_of_children hH hn hv (by omega)
    intro c hc hcH
    have hcn : c ∉ β ++ [q] := (Finset.mem_filter.1 hc).2
    rw [ih (β ++ [q]) c hcH (by simp) (hv.append hcn) (by simp at hl ⊢; omega),
      hCR c hcH q hq β hβ hv (by omega)]

/-- **Weak Persistence Lemma** (at any vertex below or at the root). If every correct processor
stores `v` at `γ`, every correct processor reduces `γ` to `v`. -/
theorem abs_persist' (hH : Hᶜ.ncard ≤ t) (hn : h + 2 * t ≤ Fintype.card P)
    (hCR : ChildRel s H h T) {γ : List P} (hγ : γ ≠ []) (hv : IsVertex s γ)
    (hl : γ.length ≤ h) {v : V} (hall : ∀ q ∈ H, T q γ = v) {p : P} (hp : p ∈ H) :
    red' t h T p γ = some v := by
  rcases hl.lt_or_eq with hlt | heq
  · apply red'_of_children hH hn hv hlt
    intro c hc hcH
    rw [abs_correctness' hH hn hCR hp hcH hγ (hv.append (Finset.mem_filter.1 hc).2)
      (by simp; omega), hall c hcH]
  · rw [red', heq, Nat.sub_self, resolve', hall p hp]

/-- **Frontier Lemma** for `resolve'`. -/
theorem abs_frontier' {α : List P} (hv : IsVertex s α) (hl : α.length ≤ h)
    (hF : Frontier' s H t h T α) : Common' H t h T α := by
  suffices H' : ∀ k α, IsVertex s α → α.length + k = h → Frontier' s H t h T α →
      Common' H t h T α from H' (h - α.length) α hv (by omega) hF
  intro k
  induction k with
  | zero =>
    intro α hv hl hF
    obtain ⟨β, h1, h2, hβ⟩ := hF α hv (by omega) (List.prefix_refl α)
    rwa [h1.eq_of_length (le_antisymm h1.length_le h2.length_le)]
  | succ k ih =>
    intro α hv hl hF
    by_cases hα : Common' H t h T α
    · exact hα
    have hchild : ∀ c ∈ children α, Common' H t h T (α ++ [c]) := by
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
    rw [red'_internal hk, red'_internal hk]
    exact frequent_congr fun c hc => hchild c hc p hp p' hp'

open Classical in
/-- If at least `t + 1` correct children of `γ` store `v` at `γ`, every correct processor reduces
`γ` to `v` or `⊥`. -/
theorem red'_cases (hH : Hᶜ.ncard ≤ t) (hn : h + 2 * t ≤ Fintype.card P)
    (hCR : ChildRel s H h T) {γ : List P} (hγ : γ ≠ []) (hv : IsVertex s γ) (hlt : γ.length < h)
    {v : V} (hcnt : t + 1 ≤ ((children γ).filter fun c => c ∈ H ∧ T c γ = v).card)
    {p : P} (hp : p ∈ H) :
    red' t h T p γ = some v ∨ red' t h T p γ = none := by
  obtain ⟨k, hk⟩ : ∃ k, h - γ.length = k + 1 := ⟨h - γ.length - 1, by omega⟩
  rw [red'_internal hk]
  apply frequent_cases
  refine le_trans hcnt (Finset.card_le_card ?_)
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨hc.1, ?_⟩
  rw [abs_correctness' hH hn hCR hp hc.2.1 hγ (hv.append (Finset.mem_filter.1 hc.1).2)
    (by simp; omega), hc.2.2]

open Classical in
/-- **(K)** If the labels of an internal vertex `γ` are all faulty and `γ` passes the test of the
Fault Discovery Rule for a correct `q`, then at least `t + 1` correct children of `γ` store the
same value at `γ`. Here `3t < n` is needed. -/
theorem abs_K (hH : Hᶜ.ncard ≤ t) (hn3 : 3 * t < Fintype.card P) (hCR : ChildRel s H h T)
    {γ : List P} (hγ : γ ≠ []) (hv : IsVertex s γ) (hlt : γ.length < h)
    (hfaulty : ∀ a ∈ γ, a ∉ H) {q : P} (hq : q ∈ H) {L : Finset P} (hL : ∀ a ∈ L, a ∉ H)
    {T' : List P → V} (hT' : ∀ c ∈ children γ, c ∈ H → T' (γ ++ [c]) = T q (γ ++ [c]))
    (hns : ¬ Suspicious t L T' γ) :
    ∃ v, t + 1 ≤ ((children γ).filter fun c => c ∈ H ∧ T c γ = v).card := by
  simp only [Suspicious, not_or, not_exists, _root_.not_forall_not, not_and, not_lt] at hns
  obtain ⟨⟨v, hmaj⟩, hcount⟩ := hns
  have hcount := hcount v hmaj
  refine ⟨v, ?_⟩
  have hCcard := card_children hv.2
  have hbad := card_faulty_children hH hv.2 hfaulty
  have hsplit1 := Finset.card_filter_add_card_filter_not (s := children γ) (· ∈ H)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := (children γ).filter (· ∈ H)) (fun c => T c γ = v)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hother : ((children γ).filter fun c => c ∈ H ∧ ¬ T c γ = v).card ≤ t := by
    refine le_trans (Finset.card_le_card ?_) (le_trans hcount (Nat.sub_le t L.card))
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨hc.1, fun hcL => hL c hcL hc.2.1, ?_⟩
    rw [hT' c hc.1 hc.2.1, hCR q hq c hc.2.1 γ hγ (hv.append (Finset.mem_filter.1 hc.1).2)
      (by simp; omega)]
    exact hc.2.2
  omega

open Classical in
/-- **Corollary 3.** Let `γ = αb` be an internal vertex that is not the parent of a leaf, with
all its labels faulty. Suppose a correct `q` does not discover `b`: `γ` passes `q`'s test of the
Fault Discovery Rule (against `L₁`), and of the rule during reduction (against `L₂`); and `q`
has not discovered, during information gathering, the faulty children of `γ` outside `L₂`. Then
`γ` is common. Here `T'` is `q`'s tree as used by the test during information gathering: it
agrees with `q`'s tree at vertices with a correct last label. -/
theorem abs_cor3 (hH : Hᶜ.ncard ≤ t) (hn3 : 3 * t < Fintype.card P)
    (hn : h + 2 * t ≤ Fintype.card P) (hCR : ChildRel s H h T) {γ : List P} (hγ : γ ≠ [])
    (hv : IsVertex s γ) (hlt2 : γ.length + 2 ≤ h) (hfaulty : ∀ a ∈ γ, a ∉ H) {q : P}
    (hq : q ∈ H) {L₁ L₂ : Finset P} (hL₁ : ∀ a ∈ L₁, a ∉ H) (hL₂ : ∀ a ∈ L₂, a ∉ H)
    {T' : List P → V} (hT' : ∀ δ c, c ∈ H → T' (δ ++ [c]) = T q (δ ++ [c]))
    (hns : ¬ Suspicious t L₁ T' γ)
    (hnsc : ∀ c ∈ children γ, c ∉ H → c ∉ L₂ → ¬ Suspicious t L₁ T' (γ ++ [c]))
    (hred : ¬ Suspicious t L₂ (red' t h T q) γ) :
    ∃ v, ∀ p ∈ H, red' t h T p γ = some v := by
  obtain ⟨v, hcnt⟩ := abs_K hH hn3 hCR hγ hv (by omega) hfaulty hq hL₁
    (fun c _ hc => hT' γ c hc) hns
  refine ⟨v, fun p hp => ?_⟩
  -- the test during reduction at `q`
  simp only [Suspicious, not_or, not_exists, _root_.not_forall_not, not_and, not_lt] at hred
  obtain ⟨⟨w, hwmaj⟩, hwcount⟩ := hred
  have hwc := hwcount w hwmaj
  have hL₂t : L₂.card ≤ t := by
    have := card_add_card_le hH (X := ∅) hL₂ (by simp)
    simpa using this
  have hcorr : ∀ p ∈ H, ∀ c ∈ children γ, c ∈ H → red' t h T p (γ ++ [c]) = some (T c γ) :=
    fun p hp c hc hcH => abs_correctness' hH hn hCR hp hcH hγ
      (hv.append (Finset.mem_filter.1 hc).2) (by simp; omega)
  -- the majority value of the reduced children at `q` is `v`
  have hw : w = some v := by
    by_contra hne
    have hsub : ((children γ).filter fun c => c ∈ H ∧ T c γ = v) ⊆
        ((children γ).filter fun c => c ∉ L₂ ∧ red' t h T q (γ ++ [c]) ≠ w) := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨hc.1, fun h' => hL₂ c h' hc.2.1, ?_⟩
      rw [hcorr q hq c hc.1 hc.2.1, hc.2.2]
      exact fun h' => hne h'.symm
    have := Finset.card_le_card hsub
    omega
  subst hw
  obtain ⟨k, hk⟩ : ∃ k, h - γ.length = k + 1 := ⟨h - γ.length - 1, by omega⟩
  rw [red'_internal hk]
  apply frequent_eq_of
  · refine le_trans hcnt (Finset.card_le_card ?_)
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, by rw [hcorr p hp c hc.1 hc.2.1, hc.2.2]⟩
  · intro y hy
    cases y with
    | none =>
      -- only faulty children can reduce to `⊥`
      refine le_trans (Finset.card_le_card ?_) (card_filter_faulty hH (children γ))
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨hc.1, fun hcH => ?_⟩
      rw [hcorr p hp c hc.1 hcH] at hc
      exact Option.some_ne_none _ hc.2
    | some x =>
      have hxv : x ≠ v := fun h' => hy (h' ▸ rfl)
      have hsub : ((children γ).filter fun c => red' t h T p (γ ++ [c]) = some x) ⊆
          (children γ).filter (· ∈ L₂) ∪
            (children γ).filter fun c => c ∉ L₂ ∧ red' t h T q (γ ++ [c]) ≠ some v := by
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hcL : c ∈ L₂
        · exact Or.inl ⟨hc.1, hcL⟩
        refine Or.inr ⟨hc.1, hcL, fun hqv => ?_⟩
        by_cases hcH : c ∈ H
        · rw [hcorr p hp c hc.1 hcH] at hc
          rw [hcorr q hq c hc.1 hcH] at hqv
          exact hxv (Option.some.inj (hc.2.symm.trans hqv))
        · -- a faulty child not discovered by `q`: by (K), it reduces to `v` or `⊥` everywhere
          have hcn : c ∉ γ := (Finset.mem_filter.1 hc.1).2
          obtain ⟨vc, hcntc⟩ := abs_K hH hn3 hCR (γ := γ ++ [c]) (by simp) (hv.append hcn)
            (by simp; omega)
            (fun a ha => by
              rcases List.mem_append.1 ha with ha | ha
              · exact hfaulty a ha
              · rw [List.mem_singleton.1 ha]; exact hcH)
            hq hL₁ (fun c' _ hc' => hT' _ c' hc') (hnsc c hc.1 hcH hcL)
          have hq' := red'_cases hH hn hCR (by simp) (hv.append hcn) (by simp; omega) hcntc hq
          have hp' := red'_cases hH hn hCR (by simp) (hv.append hcn) (by simp; omega) hcntc hp
          rw [hqv] at hq'
          simp only [Option.some.injEq, reduceCtorEq, or_false] at hq'
          subst hq'
          rw [hc.2] at hp'
          simp only [Option.some.injEq, reduceCtorEq, or_false] at hp'
          exact hxv hp'
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le ((children γ).filter (· ∈ L₂))
        ((children γ).filter fun c => c ∉ L₂ ∧ red' t h T q (γ ++ [c]) ≠ some v)
      have h3 : ((children γ).filter (· ∈ L₂)).card ≤ L₂.card :=
        Finset.card_le_card (fun c hc => (Finset.mem_filter.1 hc).2)
      omega

end Abstract

/-! ## Facts about a run -/

section Run

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- `p`'s state after `r` rounds of the run. -/
noncomputable def st (r : ℕ) (p : P) : BState P V :=
  stateAfter s dflt t d p (sc.input p) (hist ⊤ (algA s dflt t d R) sc r p) r

/-- What `p` receives in round `r + 1`. -/
noncomputable def inbox (r : ℕ) (p : P) : Inbox P (Msg P V) :=
  fun q => deliver ⊤ (algA s dflt t d R) sc (hist ⊤ (algA s dflt t d R) sc r) r q p

/-- `p`'s set of discovered processors after the information gathering of round `r + 1`. -/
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
  have h1 : stateAfter s dflt t d p (sc.input p) (hist ⊤ (algA s dflt t d R) sc (r + 1) p) r =
      st s dflt t d R sc r p := by
    rw [st, ← take_hist ⊤ (algA s dflt t d R) sc (Nat.le_succ r) p,
      stateAfter_take s dflt t d p _ _ le_rfl]
  rw [st, stateAfter, h1, getElem?_hist ⊤ (algA s dflt t d R) sc (Nat.lt_succ_self r) p]
  rfl

theorem faulty_succ (r : ℕ) (p : P) :
    (st s dflt t d R sc (r + 1) p).faulty =
      if height d r + 1 = d then
        newFaulty s dflt t d R sc r p ∪ discoveredRed s t (height d r + 1)
          (newFaulty s dflt t d R sc r p) (pre s dflt t d R sc r p)
      else newFaulty s dflt t d R sc r p := by
  rw [st_succ]
  unfold step
  split_ifs <;> rfl

theorem tree_succ (r : ℕ) (p : P) :
    (st s dflt t d R sc (r + 1) p).tree =
      if height d r + 1 = d then
        fun γ => if γ = [s] then
          (resolve' t (pre s dflt t d R sc r p) (height d r) [s]).getD dflt else dflt
      else pre s dflt t d R sc r p := by
  rw [st_succ]
  unfold step
  split_ifs <;> rfl

theorem newFaulty_sub (r : ℕ) (p : P) :
    newFaulty s dflt t d R sc r p ⊆ (st s dflt t d R sc (r + 1) p).faulty := by
  rw [faulty_succ]
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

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
    simp [hqp, claimed, inbox, deliver_honest ⊤ (algA s dflt t d R) sc hrel hq hadj, algA_send,
      send, hα, hv, st]

end Run

/-! ### Rounds -/

/-- The vertices filled in a round have at most `d` labels. -/
theorem height_succ_le {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : height d r + 1 ≤ d := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [height]; omega
  · have := (height_pos_le hd r hr).2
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

/-- **Soundness of fault discovery during information gathering**, one round. -/
theorem newFaulty_byz (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (hd : 2 ≤ d) (hdn : d + 2 * t ≤ Fintype.card P) {r : ℕ}
    (hI : Inv s dflt t d R sc r) {p : P} (hp : p ∉ sc.byz) :
    ∀ b ∈ newFaulty s dflt t d R sc r p, b ∈ sc.byz := by
  classical
  have hlev := height_succ_le hd r
  intro b hb'
  rw [newFaulty, Finset.mem_union] at hb'
  rcases hb' with hb' | hb'
  · exact hI.1 p hp b hb'
  by_contra hbh
  simp only [discovered, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
  obtain ⟨-, α, hv, hlt, hsus⟩ := hb'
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
    (hd : 2 ≤ d) (hdn : d + 2 * t ≤ Fintype.card P) {r : ℕ} (hI : Inv s dflt t d R sc r) :
    ChildRel s sc.honest (height d r + 1) (pre s dflt t d R sc r) := by
  intro p hp q hq α hα hv hl
  have hp' : p ∉ sc.byz := hp
  have hq' : q ∉ sc.byz := hq
  unfold pre
  rcases hl.lt_or_eq with hl | hl
  · rw [fill_old (by omega), fill_old (by simp at hl; omega)]
    exact hI.2.1 p hp' q hq' α hα hv (by omega)
  · rw [fill_honest s dflt t d R sc hrel hq' hv hl
      (fun h' => hq' (newFaulty_byz hrel hb hd hdn hI hp' q h')),
      fill_old (by simp at hl; omega)]

/-- With a correct source, at the end of every round, before shifting, the root of a correct
processor holds the source's input. -/
theorem pre_root (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 2 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) {r : ℕ} (hI : Inv s dflt t d R sc r)
    (hs : s ∉ sc.byz) {p : P} (hp : p ∉ sc.byz) :
    pre s dflt t d R sc r p [s] = sc.input s := by
  unfold pre
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := fill_honest s dflt t d R sc hrel hs (r := 0) (α := []) (p := p) (by simp [IsVertex])
      (by simp [height]) (L := newFaulty s dflt t d R sc 0 p)
      (fun h' => hs (newFaulty_byz hrel hb hd hdn hI hp s h'))
    simpa [st, stateAfter] using this
  · have hpos := (height_pos_le (d := d) hd r hr).1
    rw [fill_old (lev := height d r + 1) (by simp; omega)]
    exact hI.2.2 hs hr p hp

/-- **Soundness of fault discovery during reduction**, at a shift. -/
theorem discoveredRed_byz (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (hd : 2 ≤ d) (hdn : d + 2 * t ≤ Fintype.card P) {r : ℕ}
    (hI : Inv s dflt t d R sc r) {p : P} (hp : p ∉ sc.byz) :
    ∀ b ∈ discoveredRed s t (height d r + 1) (newFaulty s dflt t d R sc r p)
      (pre s dflt t d R sc r p), b ∈ sc.byz := by
  classical
  have hlev := height_succ_le hd r
  have hH := honest_compl_ncard hb
  have hCR := pre_childRel hrel hb hd hdn hI
  intro b hb'
  by_contra hbh
  simp only [discoveredRed, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
  obtain ⟨-, α, hv, hlt, hsus⟩ := hb'
  set v : V := if α = [] then sc.input s else pre s dflt t d R sc r b α with hvdef
  refine not_suspicious (H := sc.honest) hH hv.2 (by omega)
    (fun a ha => by simpa [Scenario.honest] using newFaulty_byz hrel hb hd hdn hI hp a ha)
    (v := some v) ?_ hsus
  intro c hc hcH
  have hcn : c ∉ α ++ [b] := (Finset.mem_filter.1 hc).2
  have := abs_correctness' (t := t) hH (by omega) hCR (p := p) hp hcH (β := α ++ [b]) (by simp)
    (hv.append hcn) (by simp at hlt ⊢; omega)
  rw [red'] at this
  rw [this, Option.some.injEq]
  by_cases hα : α = []
  · subst hα
    have hbs : b = s := by simpa [IsVertex] using hv.1
    subst hbs
    simp only [hvdef, ite_true, List.nil_append]
    exact pre_root hrel hb hd hdn hI hbh hcH
  · rw [hvdef, ite_eq_right hα]
    exact hCR c hcH b hbh α hα hv (by simp at hlt ⊢; omega)

/-- The invariant is kept by a round. -/
theorem inv_succ (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 2 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) {r : ℕ} (hI : Inv s dflt t d R sc r) :
    Inv s dflt t d R sc (r + 1) := by
  have hlev := height_succ_le hd r
  refine ⟨?_, ?_, ?_⟩
  · intro p hp b hb'
    rw [faulty_succ] at hb'
    split_ifs at hb'
    · rcases Finset.mem_union.1 hb' with hb' | hb'
      · exact newFaulty_byz hrel hb hd hdn hI hp b hb'
      · exact discoveredRed_byz hrel hb hd hdn hI hp b hb'
    · exact newFaulty_byz hrel hb hd hdn hI hp b hb'
  · intro p hp q hq α hα hv hl
    rw [tree_succ, tree_succ]
    by_cases hsh : height d r + 1 = d
    · have h1 : height d (r + 1) = 1 := by simp [height, hsh]
      have h2 : 0 < α.length := List.length_pos_of_ne_nil hα
      simp at hl
      omega
    · have hh : height d (r + 1) = height d r + 1 := by simp [height, hsh]
      rw [ite_eq_right hsh, ite_eq_right hsh]
      exact pre_childRel hrel hb hd hdn hI p hp q hq α hα hv (by omega)
  · intro hs _ p hp
    rw [tree_succ]
    by_cases hsh : height d r + 1 = d
    · rw [ite_eq_left hsh]
      simp only [ite_true]
      have := abs_persist' (t := t) (H := sc.honest) (honest_compl_ncard hb) (by omega)
        (pre_childRel hrel hb hd hdn hI) (γ := [s]) (by simp) (by simp [IsVertex]) (by simp)
        (fun q hq => pre_root hrel hb hd hdn hI hs hq) (p := p) hp
      simp only [red', List.length_singleton, Nat.add_sub_cancel] at this
      rw [this]
      rfl
    · rw [ite_eq_right hsh]
      exact pre_root hrel hb hd hdn hI hs hp

/-- The invariant holds after every round. -/
theorem inv_all (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 2 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) : ∀ r, Inv s dflt t d R sc r
  | 0 => by
    refine ⟨fun p _ b hb' => by simp [st, stateAfter] at hb', ?_, fun _ h => absurd h (by omega)⟩
    intro p _ q _ α _ _ hl
    simp [height] at hl
  | r + 1 => inv_succ hrel hb hd hdn (inv_all hrel hb hd hdn r)

end Invariant

/-! ### Blocks -/

section Block

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d R : ℕ}
  {sc : Scenario P V (Msg P V)}

/-- Discovered processors stay discovered. -/
theorem faulty_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p : P) :
    (st s dflt t d R sc r₁ p).faulty ⊆ (st s dflt t d R sc r₂ p).faulty := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    refine ih.trans (Finset.Subset.trans ?_ (newFaulty_sub s dflt t d R sc _ p))
    rw [newFaulty]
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
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by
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
    · rw [pre, fill_new hv hl]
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

/-- **A block without agreement.** If at the end of a round (before shifting) the root is not
common, then the source is faulty and some path `l` from the root to a leaf has only faulty
labels, none of them detected (discovered by every correct processor) at the start of the
block. If the round is a shift, every label of `l` below the root, other than the last two, is
discovered by every correct processor at the end of the round (Corollary 3). -/
theorem block_bad (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 2 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (hn3 : 3 * t < Fintype.card P) {r : ℕ}
    (hI : Inv s dflt t d R sc r)
    (hnc : ¬ Common' sc.honest t (height d r + 1) (pre s dflt t d R sc r) [s]) :
    ∃ l : List P, IsVertex s l ∧ l.length = height d r + 1 ∧ (∀ a ∈ l, a ∈ sc.byz) ∧
      (∀ i (hi : i < l.length), 1 ≤ i →
        ∃ p, p ∉ sc.byz ∧ l[i] ∉ (st s dflt t d R sc (r + 1 - height d r) p).faulty) ∧
      (height d r + 1 = d → ∀ i (hi : i < l.length), 1 ≤ i → i + 2 < l.length →
        ∀ p, p ∉ sc.byz → l[i] ∈ (st s dflt t d R sc (r + 1) p).faulty) := by
  classical
  have hH := honest_compl_ncard hb
  have hlev := height_succ_le hd r
  have hn' : height d r + 1 + 2 * t ≤ Fintype.card P := by omega
  have hCR := pre_childRel hrel hb hd hdn hI
  have hroot : IsVertex s [s] := by simp [IsVertex]
  have hnF : ¬ Frontier' s sc.honest t (height d r + 1) (pre s dflt t d R sc r) [s] :=
    fun hF => hnc (abs_frontier' hroot (by simp) hF)
  simp only [Frontier', not_forall, not_exists, not_and] at hnF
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
      ¬ Common' sc.honest t (height d r + 1) (pre s dflt t d R sc r) (l.take i ++ [l[i]]) := by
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
    rw [abs_persist' hH hn' hCR (by simp) hroot (by simp)
        (fun q hq => pre_root hrel hb hd hdn hI hs hq) hp,
      abs_persist' hH hn' hCR (by simp) hroot (by simp)
        (fun q hq => pre_root hrel hb hd hdn hI hs hq) hq]
  -- the other labels are faulty
  have hl_byz : ∀ i (hi : i < l.length), 1 ≤ i → l[i] ∈ sc.byz := by
    intro i hi h1
    have hli := hlen i hi
    by_contra hq
    apply hpre i hi
    intro p hp p' hp'
    rw [abs_correctness' hH hn' hCR hp hq (hne i h1 hi) (hlv.take_append hi) (by omega),
      abs_correctness' hH hn' hCR hp' hq (hne i h1 hi) (hlv.take_append hi) (by omega)]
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
      fun q hq => pre_masked hd q r _ _ (hlv.take_append hi) (by omega) (by omega)
        (hdet q hq)
    rw [abs_persist' hH hn' hCR (hγne i hi) (hlv.take_append hi) (by omega) hmask hp,
      abs_persist' hH hn' hCR (hγne i hi) (hlv.take_append hi) (by omega) hmask hp']
  · -- at a shift, the labels are discovered, by Corollary 3
    intro hsh i hi h1 hi2 q hq
    have hli := hlen i hi
    by_contra hnot
    apply hpre i hi
    rw [faulty_succ, ite_eq_left hsh, Finset.mem_union, not_or] at hnot
    obtain ⟨hnot1, hnot2⟩ := hnot
    have hnot1' := hnot1
    rw [newFaulty, Finset.mem_union, not_or] at hnot1'
    have hqL : ∀ a ∈ (st s dflt t d R sc r q).faulty, a ∉ sc.honest :=
      fun a ha haH => haH (hI.1 q hq a ha)
    have hqL₂ : ∀ a ∈ newFaulty s dflt t d R sc r q, a ∉ sc.honest :=
      fun a ha haH => haH (newFaulty_byz hrel hb hd hdn hI hq a ha)
    have hγv := hlv.take_append hi
    have hns : ¬ Suspicious t (st s dflt t d R sc r q).faulty
        (fill s dflt q (height d r + 1) (st s dflt t d R sc r q)
          (some (inbox s dflt t d R sc r q)) (st s dflt t d R sc r q).faulty)
        (l.take i ++ [l[i]]) := by
      intro hsus
      apply hnot1'.2
      simp only [discovered, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnot1'.1, l.take i, hγv, by omega, hsus⟩
    have hnsc : ∀ c ∈ children (l.take i ++ [l[i]]), c ∉ sc.honest →
        c ∉ newFaulty s dflt t d R sc r q →
        ¬ Suspicious t (st s dflt t d R sc r q).faulty
          (fill s dflt q (height d r + 1) (st s dflt t d R sc r q)
            (some (inbox s dflt t d R sc r q)) (st s dflt t d R sc r q).faulty)
          (l.take i ++ [l[i]] ++ [c]) := by
      intro c hc _ hcL hsus
      apply hcL
      rw [newFaulty, Finset.mem_union, discovered, Finset.mem_filter]
      refine Or.inr ⟨Finset.mem_univ _, fun h' => hcL (Finset.mem_union_left _ h'), _,
        hγv.append (Finset.mem_filter.1 hc).2, by simp; omega, hsus⟩
    have hred : ¬ Suspicious t (newFaulty s dflt t d R sc r q)
        (red' t (height d r + 1) (pre s dflt t d R sc r) q) (l.take i ++ [l[i]]) := by
      intro hsus
      apply hnot2
      simp only [discoveredRed, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnot1, l.take i, hγv, by omega, hsus⟩
    obtain ⟨v, hv⟩ := abs_cor3 hH hn3 hn' hCR (hγne i hi) hγv (by omega)
      (fun a ha haH => haH (hall a (by
        rw [List.take_append_getElem hi] at ha
        exact List.mem_of_mem_take ha)))
      (q := q) hq hqL hqL₂
      (fun δ c hcH => fill_congr (fun h' => hcH (hI.1 q hq c h'))
        (fun h' => hcH (newFaulty_byz hrel hb hd hdn hI hq c h')))
      hns hnsc hred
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
theorem roundsA_eq :
    roundsA t d = 1 + (t - 1) / (d - 3) * (d - 1) + (t - 1) % (d - 3) + 1 := by
  unfold roundsA
  rw [Nat.mul_comm]
  omega

omit [DecidableEq P] in
/-- There is a correct processor. -/
theorem exists_honest (hb : sc.byz.ncard ≤ t) (hn : t < Fintype.card P) :
    ∃ p, p ∉ sc.byz := by
  by_contra h
  simp only [not_exists, not_not] at h
  have : sc.byz = Set.univ := Set.eq_univ_of_forall h
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card] at hb
  omega

theorem detected_byz (hb : sc.byz.ncard ≤ t) (hn : t < Fintype.card P) {R r : ℕ}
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
theorem common_of_rootAgree (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 2 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) {R r : ℕ} (hr : 0 < r) (hI : Inv s dflt t d R sc r)
    (hA : RootAgree s dflt t d R sc (r + 1 - height d r)) :
    Common' sc.honest t (height d r + 1) (pre s dflt t d R sc r) [s] := by
  obtain ⟨v, hv⟩ := hA
  have hlev := height_succ_le hd r
  have hall : ∀ q ∈ sc.honest, pre s dflt t d R sc r q [s] = v := fun q hq => by
    rw [pre_root_stable hd q hr]
    exact hv q hq
  have hCR := pre_childRel hrel hb hd hdn hI
  intro p hp q hq
  rw [abs_persist' (honest_compl_ncard hb) (by omega) hCR (by simp) (by simp [IsVertex])
      (by simp) hall hp,
    abs_persist' (honest_compl_ncard hb) (by omega) hCR (by simp) (by simp [IsVertex])
      (by simp) hall hq]

/-- If the root is common at the end of a block, the correct processors agree on the root of the
next block. -/
theorem rootAgree_of_common (hb : sc.byz.ncard ≤ t) (hn : t < Fintype.card P) {R r : ℕ}
    (hsh : height d r + 1 = d)
    (hc : Common' sc.honest t (height d r + 1) (pre s dflt t d R sc r) [s]) :
    RootAgree s dflt t d R sc (r + 1) := by
  obtain ⟨p₀, hp₀⟩ := exists_honest hb hn
  refine ⟨(red' t (height d r + 1) (pre s dflt t d R sc r) p₀ [s]).getD dflt, fun p hp => ?_⟩
  rw [tree_succ, ite_eq_left hsh]
  simp only [ite_true]
  have := hc p hp p₀ hp₀
  simp only [red', List.length_singleton, Nat.add_sub_cancel] at this ⊢
  rw [this]

/-- **Agreement at the decision round.** With `t - 1 = (d - 3) x + y`: if the root were not
common at the end, the correct processors would never agree on the root of a block, so each of
the `x` full blocks detects `d - 3` new faulty processors other than the source, and the last
block has a path of `y + 1` further faulty labels below the faulty source: `t + 1` faults. -/
theorem final_common (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 4 ≤ d)
    (hdt : d ≤ t - 2) (hn3 : 3 * t < Fintype.card P) :
    Common' sc.honest t (height d (roundsA t d - 1) + 1)
      (pre s dflt t d (roundsA t d) sc (roundsA t d - 1)) [s] := by
  classical
  have hdn : d + 2 * t ≤ Fintype.card P := by omega
  set R := roundsA t d with hRdef
  set x := (t - 1) / (d - 3) with hx
  set y := (t - 1) % (d - 3) with hy
  have hdiv : x * (d - 3) + y = t - 1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (t - 1) (d - 3)
  have hylt : y < d - 3 := Nat.mod_lt _ (by omega)
  have hReq : R = 1 + x * (d - 1) + y + 1 := roundsA_eq
  have hI : ∀ r, Inv s dflt t d R sc r := inv_all hrel hb (by omega) hdn
  have hmul : ∀ k, (k + 1) * (d - 1) = k * (d - 1) + (d - 1) := fun k => Nat.succ_mul k (d - 1)
  -- the last round of full block `k` is round `1 + k (d - 1) + (d - 2) + 1`
  have hrk_h : ∀ k, height d (1 + k * (d - 1) + (d - 2)) = d - 1 := fun k => by
    rw [height_block (by omega) k le_rfl]; omega
  have hrk_end : ∀ k, 1 + k * (d - 1) + (d - 2) + 1 = 1 + (k + 1) * (d - 1) := fun k => by
    rw [hmul]; omega
  have hrk_start : ∀ k, 1 + k * (d - 1) + (d - 2) + 1 - height d (1 + k * (d - 1) + (d - 2)) =
      1 + k * (d - 1) := fun k => by rw [hrk_h]; omega
  -- the decision round is round `rf + 1`, in block `x`
  set rf := 1 + x * (d - 1) + y with hrf
  have hrf_h : height d rf = y + 1 := height_block (by omega) x (by omega)
  have hrf_start : rf + 1 - height d rf = 1 + x * (d - 1) := by rw [hrf_h]; omega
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
        have hc := common_of_rootAgree hrel hb (by omega) hdn
          (r := 1 + (k + j) * (d - 1) + (d - 2)) (by omega) (hI _) (by rwa [hrk_start])
        have h1 := rootAgree_of_common hb (by omega) (by rw [hrk_h]; omega) hc
        rw [hrk_end] at h1
        rwa [show k + (j + 1) = k + j + 1 by omega]
    have hAx := hfwd (x - k) (by omega)
    rw [show k + (x - k) = x by omega] at hAx
    exact hnc (common_of_rootAgree hrel hb (by omega) hdn (r := rf) (by omega) (hI _)
      (by rwa [hrf_start]))
  -- (2) each full block detects `d - 3` new faults other than the source
  have hcount : ∀ k, k ≤ x →
      k * (d - 3) ≤ ((detected s dflt t d R sc (1 + k * (d - 1))).erase s).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have hnc_k : ¬ Common' sc.honest t (height d (1 + k * (d - 1) + (d - 2)) + 1)
          (pre s dflt t d R sc (1 + k * (d - 1) + (d - 2))) [s] := fun hc =>
        hnoA (k + 1) hk (by
          have := rootAgree_of_common hb (by omega) (by rw [hrk_h]; omega) hc
          rwa [hrk_end] at this)
      obtain ⟨l, hlv, hll, -, hnew, hdet⟩ :=
        block_bad hrel hb (by omega) hdn hn3 (hI _) hnc_k
      have hdet := hdet (by rw [hrk_h]; omega)
      rw [hrk_h] at hll
      obtain ⟨hsl, hnd⟩ := path_drop hlv (by omega)
      set A' := ((l.drop 1).take (d - 3)).toFinset with hA'
      have hA'card : A'.card = d - 3 := by
        rw [hA', List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _))]
        simp
        omega
      -- decoding the members of `A'`
      have hdec : ∀ a ∈ A', ∃ i, ∃ hi : i < l.length, 1 ≤ i ∧ i + 2 < l.length ∧ l[i] = a := by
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
        rw [← hrk_end]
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
  obtain ⟨l, hlv, hll, hall, hnew, -⟩ := block_bad hrel hb (by omega) hdn hn3 (hI _) hnc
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
    · exact detected_byz hb (by omega) (hI _) (Finset.mem_of_mem_erase hbD)
  have hle := Set.ncard_le_ncard hBsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hsAD,
    Finset.card_union_of_disjoint hdisj] at hle
  have hkx : x * (d - 3) ≤ D.card := hcount x le_rfl
  omega

end Final

/-! ### Decisions -/

section Decide

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- Every party decides at the end of round `R`, and not before. -/
theorem status_eq (r : ℕ) (p : P) :
    status ⊤ (algA s dflt t d R) sc r p =
      if r = R then
        some ((resolve' t (st s dflt t d R sc r p).tree (height d R - 1) [s]).getD dflt)
      else none := by
  simp only [status, algA_decide, length_hist]
  rfl

omit [Fintype P] [DecidableEq P] in
/-- The decision round is not a shift: the last block is shorter than `d - 1` rounds. -/
theorem height_pred_roundsA {t d : ℕ} (hd : 4 ≤ d) :
    height d (roundsA t d - 1) + 1 < d := by
  have := Nat.mod_lt (t - 1) (show 0 < d - 3 by omega)
  rw [roundsA_eq, show 1 + (t - 1) / (d - 3) * (d - 1) + (t - 1) % (d - 3) + 1 - 1 =
    1 + (t - 1) / (d - 3) * (d - 1) + (t - 1) % (d - 3) by omega,
    height_block (by omega) _ (by omega)]
  omega

variable {s dflt t d sc}

/-- The decision of `p` comes from its reduced value of the root of its last tree. -/
theorem decide_value (hd : 4 ≤ d) (p : P) :
    resolve' t (st s dflt t d (roundsA t d) sc (roundsA t d) p).tree
        (height d (roundsA t d) - 1) [s] =
      red' t (height d (roundsA t d - 1) + 1)
        (pre s dflt t d (roundsA t d) sc (roundsA t d - 1)) p [s] := by
  have hlt := height_pred_roundsA (t := t) hd
  have hpos : 0 < roundsA t d := by unfold roundsA; omega
  obtain ⟨r, hr⟩ : ∃ r, roundsA t d = r + 1 := ⟨roundsA t d - 1, by omega⟩
  rw [hr, Nat.add_sub_cancel] at hlt ⊢
  rw [tree_succ, ite_eq_right (by omega), height_succ_of_ne (by omega)]
  simp [red']

theorem decides_iff (hd : 4 ≤ d) (p : P) (o : V) :
    Decides ⊤ (algA s dflt t d (roundsA t d)) sc p o ↔
      (red' t (height d (roundsA t d - 1) + 1)
        (pre s dflt t d (roundsA t d) sc (roundsA t d - 1)) p [s]).getD dflt = o := by
  rw [decides_iff_firstSome, firstSome_iff_of_ne (roundsA t d)
    (fun r hr => by rw [status_eq, ite_eq_right hr]), status_eq, ite_eq_left rfl,
    decide_value hd, Option.some.injEq]

end Decide

/-- **Theorem 1 and the Proposition for Algorithm A** (Section 4). If `3 t < n` and
`4 ≤ d ≤ t - 2`, Algorithm A solves Byzantine broadcast against at most `t` Byzantine parties,
and every honest party decides within `roundsA t d = (d - 1) x + y + 2` rounds, where
`t - 1 = (d - 3) x + y` and `y < d - 3`. -/
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d : ℕ)
    (hd : 4 ≤ d) (hdt : d ≤ t - 2) (hn : 3 * t < Fintype.card P) :
    Solves ⊤ (algA s dflt t d (roundsA t d)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algA s dflt t d (roundsA t d)) sc (roundsA t d) := by
  refine ⟨fun sc hZ hrel => ?_, fun sc p _ => ⟨roundsA t d, le_rfl, _, by
    rw [status_eq, ite_eq_left rfl]⟩⟩
  have hb : sc.byz.ncard ≤ t := by simpa using hZ
  have hdn : d + 2 * t ≤ Fintype.card P := by omega
  have hI := inv_all (s := s) (dflt := dflt) (R := roundsA t d) hrel hb (by omega) hdn
    (roundsA t d - 1)
  have hlev := height_succ_le (show 2 ≤ d by omega) (roundsA t d - 1)
  refine ⟨fun p _ => ⟨_, (decides_iff hd p _).2 rfl⟩, fun hs p hp => (decides_iff hd p _).2 ?_,
    fun p hp q hq v w hv hw => ?_⟩
  · -- validity: the Weak Persistence Lemma at the root
    rw [abs_persist' (honest_compl_ncard hb) (by omega) (pre_childRel hrel hb (by omega) hdn hI)
      (by simp) (by simp [IsVertex]) (by simp)
      (fun q hq => pre_root hrel hb (by omega) hdn hI hs hq) hp]
    rfl
  · -- agreement: the root is common
    rw [decides_iff hd] at hv hw
    rw [← hv, ← hw, final_common hrel hb hd hdt hn p hp q hq]

end ShiftingGears.AlgorithmA

