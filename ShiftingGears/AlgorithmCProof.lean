import ShiftingGears.AlgorithmC
import ShiftingGears.AlgorithmBProof

/-!
# Algorithm C: the proof

The proof follows the paper's proof sketch (based on [DRS]).

* **Weak agreement.** After round `r ≥ 2`, a set `S` of more than `n / 2` correct processors
  such that every correct processor holds the same value `v` at `[s, q]` for every `q ∈ S`
  (`Weak`). It persists: after the next shift every correct processor holds `v` at the vertex
  of every correct processor. At the decision round, it makes every correct processor decide `v`.
* **A correct source** gives weak agreement after round 2.
* **A faulty source not discovered in round 2** by some correct processor: by the test of the
  Fault Discovery Rule, at least `n - 2t` correct processors had the same value after round 1:
  weak agreement after round 2 (`4t < n`).
* **A faulty source discovered by all in round 2.** If some later round detects no new fault,
  every undetected fault `x` has passed the test at `[s, x]` for some correct processor, so the
  rows of at most `(t - 1)²` correct processors differ from a common row: weak agreement
  (`2 (t + (t - 1)²) < n`). Otherwise all faults are detected by round `t + 1`, so they are
  masked, and the correct processors' rows are identical.
-/

namespace ShiftingGears.AlgorithmC

open Cslib.Byzantine.LockStep ShiftingGears.Exponential
open ShiftingGears.AlgorithmB (IsMajority BState IsMajority.unique card_add_card_le
  honest_compl_ncard)

variable {P V : Type*}

/-! ## Counting -/

section Count

variable [Fintype P] {B : Set P} [DecidablePred (· ∈ B)] {t : ℕ}

/-- At most `t` members of any set are faulty. -/
theorem card_filter_byz (hb : B.ncard ≤ t) (C : Finset P) :
    (C.filter (· ∈ B)).card ≤ t := by
  have hsub : ((C.filter (· ∈ B) : Finset P) : Set P) ⊆ B := by
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
    exact hx.2
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at this
  omega

/-- At least `n - t` processors are correct. -/
theorem card_honest (hb : B.ncard ≤ t) :
    Fintype.card P ≤ (Finset.univ.filter (· ∉ B)).card + t := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P)) (· ∈ B)
  have h2 := card_filter_byz hb (Finset.univ : Finset P)
  rw [Finset.card_univ] at h1
  omega

omit [Fintype P] in
/-- A union of `|U|` sets of at most `k` elements has at most `|U| k` elements. -/
theorem card_biUnion_le_mul {α : Type*} [DecidableEq α] [DecidableEq P] (U : Finset P)
    (f : P → Finset α) (k : ℕ) (h : ∀ x ∈ U, (f x).card ≤ k) :
    (U.biUnion f).card ≤ U.card * k := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul]
    have h1 := Finset.card_union_le (f a) (U.biUnion f)
    have h2 := h a (Finset.mem_insert_self a U)
    have h3 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    omega

end Count

section Discovery

variable [Fintype P] [DecidableEq P] {H : Set P} {t : ℕ}

/-- **Soundness of fault discovery.** If the correct children of `γ` all store `v`, and every
discovered processor is faulty, then `γ` passes the test of the Fault Discovery Rule. -/
theorem not_suspiciousC (hH : Hᶜ.ncard ≤ t) (hn : 2 * t < Fintype.card P) {L : Finset P}
    (hL : ∀ a ∈ L, a ∉ H) {tr : List P → V} {γ : List P} {v : V}
    (hc : ∀ y ∈ H, tr (γ ++ [y]) = v) : ¬ SuspiciousC t L tr γ := by
  classical
  have hmaj : IsMajority Finset.univ (fun c => tr (γ ++ [c])) v := by
    unfold IsMajority
    beta_reduce
    have hh := card_honest (B := Hᶜ) hH
    have hsub : (Finset.univ.filter (· ∉ Hᶜ)) ⊆
        Finset.univ.filter (fun c => tr (γ ++ [c]) = v) := by
      intro c hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        not_not] at hc' ⊢
      exact hc c hc'
    have := Finset.card_le_card hsub
    rw [Finset.card_univ]
    omega
  simp only [SuspiciousC, not_or, not_exists, _root_.not_forall_not, not_and, not_lt]
  refine ⟨⟨v, hmaj⟩, fun w hw => ?_⟩
  obtain rfl := hmaj.unique hw
  have := card_add_card_le hH hL
    (X := Finset.univ.filter fun c => c ∉ L ∧ tr (γ ++ [c]) ≠ v)
    (by
      intro a ha
      rw [Finset.mem_filter] at ha
      exact ⟨fun haH => ha.2.2 (hc a haH), ha.2.1⟩)
  omega

end Discovery

/-! ## Facts about a run -/

section Fill

variable [DecidableEq P] {s : P} {dflt : V}

/-- `fill` at a vertex of the new level. -/
theorem fill_new {p q : P} {lev : ℕ} {st : BState P V} {ib : Option (Inbox P (Msg P V))}
    {L : Finset P} {α : List P} (hv : IsVertexC s (α ++ [q])) (hl : (α ++ [q]).length = lev) :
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
  by_cases hv : IsVertexC s (α ++ [q]) ∧ (α ++ [q]).length = lev
  · rw [fill_new hv.1 hv.2, fill_new hv.1 hv.2]
    simp [h₁, h₂]
  · unfold fill
    rw [ite_eq_right hv, ite_eq_right hv]

/-- A masked processor's new vertices hold the default. -/
theorem fill_masked {p q : P} {lev : ℕ} {st : BState P V} {ib : Option (Inbox P (Msg P V))}
    {L : Finset P} {α : List P} (hv : IsVertexC s (α ++ [q])) (hl : (α ++ [q]).length = lev)
    (hq : q ∈ L) : fill s dflt p lev st ib L (α ++ [q]) = dflt := by
  rw [fill_new hv hl, ite_eq_left hq]

end Fill

section Run

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- `p`'s state after `r` rounds of the run. -/
noncomputable def st (r : ℕ) (p : P) : BState P V :=
  stateAfter s dflt t p (sc.input p) (hist ⊤ (algC s dflt t R) sc r p) r

/-- What `p` receives in round `r + 1`. -/
noncomputable def inbox (r : ℕ) (p : P) : Inbox P (Msg P V) :=
  fun q => deliver ⊤ (algC s dflt t R) sc (hist ⊤ (algC s dflt t R) sc r) r q p

/-- `p`'s set of discovered processors at the end of round `r + 1`. -/
noncomputable def newFaulty (r : ℕ) (p : P) : Finset P :=
  (st s dflt t R sc r p).faulty ∪
    discoveredC s t (heightC r + 1) (st s dflt t R sc r p).faulty
      (fill s dflt p (heightC r + 1) (st s dflt t R sc r p)
        (some (inbox s dflt t R sc r p)) (st s dflt t R sc r p).faulty)

/-- `p`'s tree at the end of round `r + 1`, before shifting. -/
noncomputable def pre (r : ℕ) (p : P) : List P → V :=
  fill s dflt p (heightC r + 1) (st s dflt t R sc r p) (some (inbox s dflt t R sc r p))
    (newFaulty s dflt t R sc r p)

/-- The state after `r` rounds only depends on the first `r` inboxes. -/
theorem stateAfter_take (p : P) (x : V) (h : History P (Msg P V)) {k r : ℕ} (hr : r ≤ k) :
    stateAfter s dflt t p x (h.take k) r = stateAfter s dflt t p x h r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stateAfter, ih (by omega), List.getElem?_take, show r < k by omega, ite_true]

theorem st_succ (r : ℕ) (p : P) :
    st s dflt t R sc (r + 1) p =
      step s dflt t p (heightC r + 1) (st s dflt t R sc r p)
        (some (inbox s dflt t R sc r p)) := by
  have h1 : stateAfter s dflt t p (sc.input p) (hist ⊤ (algC s dflt t R) sc (r + 1) p) r =
      st s dflt t R sc r p := by
    rw [st, ← take_hist ⊤ (algC s dflt t R) sc (Nat.le_succ r) p,
      stateAfter_take s dflt t p _ _ le_rfl]
  rw [st, stateAfter, h1, getElem?_hist ⊤ (algC s dflt t R) sc (Nat.lt_succ_self r) p]
  rfl

theorem faulty_succ (r : ℕ) (p : P) :
    (st s dflt t R sc (r + 1) p).faulty = newFaulty s dflt t R sc r p := by
  rw [st_succ]; rfl

theorem tree_succ (r : ℕ) (p : P) :
    (st s dflt t R sc (r + 1) p).tree =
      if heightC r + 1 = 3 then compress dflt (pre s dflt t R sc r p)
      else pre s dflt t R sc r p := by
  rw [st_succ]; rfl

/-- **Delivery.** If `q` is correct, then at a vertex `α ++ [q]` of the level filled in round
`r + 1`, unless `q` is masked, every `p` stores the value `q` had at `α` after round `r`. -/
theorem fill_honest (hrel : sc.Reliable) {r : ℕ} {p q : P} (hq : q ∉ sc.byz) {α : List P}
    (hv : IsVertexC s (α ++ [q])) (hl : (α ++ [q]).length = heightC r + 1) {L : Finset P}
    (hL : q ∉ L) :
    fill s dflt p (heightC r + 1) (st s dflt t R sc r p) (some (inbox s dflt t R sc r p))
      L (α ++ [q]) = (st s dflt t R sc r q).tree α := by
  rw [fill_new hv hl]
  simp only [hL, ite_false]
  by_cases hqp : q = p
  · subst hqp
    simp
  · have hadj : (⊤ : SimpleGraph P).Adj q p := by simpa using hqp
    have hα : α.length = heightC r := by simp at hl; omega
    simp [hqp, claimed, inbox, deliver_honest ⊤ (algC s dflt t R) sc hrel hq hadj, algC_send,
      send, hα, hv, st]

end Run

/-! ### Majorities -/

section Majority

variable [Fintype P] [DecidableEq P]

/-- A value taken on a set of more than `n / 2` processors is the majority. -/
theorem majority_of_card {S : Finset P} (hS : Fintype.card P < 2 * S.card) {f : P → V} {v : V}
    (hf : ∀ x ∈ S, f x = v) (dflt : V) : majority Finset.univ f dflt = v := by
  classical
  apply majority_eq
  have hsub : S ⊆ Finset.univ.filter (f · = v) := fun x hx => by simp [hf x hx]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ]
  omega

open Classical in
/-- A value taken by every correct processor is the majority. -/
theorem majority_of_honest {B : Set P} {t : ℕ} (hb : B.ncard ≤ t)
    (hn : 2 * t < Fintype.card P) {f : P → V} {v : V} (hf : ∀ x, x ∉ B → f x = v)
    (dflt : V) : majority Finset.univ f dflt = v := by
  have := card_honest (B := B) hb
  exact majority_of_card (S := Finset.univ.filter (· ∉ B)) (by omega)
    (fun x hx => hf x (Finset.mem_filter.1 hx).2) dflt

omit [Fintype P] [DecidableEq P] in
/-- The majority of a constant is that constant. -/
theorem majority_const (C : Finset P) (d : V) : majority C (fun _ => d) d = d := by
  classical
  unfold majority
  split_ifs with h
  · by_contra hne
    have := h.choose_spec
    rw [Finset.filter_false_of_mem (fun x _ => fun h' => hne h'.symm)] at this
    simp at this
  · rfl

end Majority

/-! ### The columns of the tree -/

section Columns

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t R : ℕ}
  {sc : Scenario P V (Msg P V)}

theorem heightC_two {r : ℕ} (hr : 2 ≤ r) : heightC r = 2 := by
  simp [heightC]; omega

/-- Round 1 discovers nothing. -/
theorem faulty_one (p : P) : (st s dflt t R sc 1 p).faulty = ∅ := by
  rw [faulty_succ, newFaulty]
  have h0 : (st s dflt t R sc 0 p).faulty = ∅ := rfl
  rw [h0, Finset.empty_union, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  simp only [discoveredC, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  obtain ⟨-, α, -, hlt, -⟩ := hb
  simp [heightC] at hlt

/-- After round 1, a correct processor holds a correct source's input at the root. -/
theorem root_one (hrel : sc.Reliable) (hs : s ∉ sc.byz) (p : P) :
    (st s dflt t R sc 1 p).tree [s] = sc.input s := by
  rw [tree_succ, ite_eq_right (by simp [heightC]), pre]
  have := fill_honest s dflt t R sc hrel hs (r := 0) (α := []) (p := p) (by simp [IsVertexC])
    (by simp [heightC]) (L := newFaulty s dflt t R sc 0 p)
    (by rw [← faulty_succ, faulty_one]; simp)
  simpa [st, stateAfter] using this

/-- After round 2, `p` holds at `[s, q]`, unless `q` is masked, `q`'s value at the root. -/
theorem col_two (hrel : sc.Reliable) {p q : P} (hq : q ∉ sc.byz)
    (hqL : q ∉ (st s dflt t R sc 2 p).faulty) :
    (st s dflt t R sc 2 p).tree [s, q] = (st s dflt t R sc 1 q).tree [s] := by
  rw [tree_succ, ite_eq_right (by simp [heightC]), pre]
  rw [faulty_succ] at hqL
  exact fill_honest s dflt t R sc hrel hq (r := 1) (α := [s]) (by simp [IsVertexC])
    (by simp [heightC]) hqL

/-- After a shift, `p` holds at `[s, q]`, unless `q` is masked, the majority of `q`'s values at
the vertices `[s, x]`. -/
theorem col_succ (hrel : sc.Reliable) {r : ℕ} (hr : 2 ≤ r) {p q : P} (hq : q ∉ sc.byz)
    (hqL : q ∉ (st s dflt t R sc (r + 1) p).faulty) :
    (st s dflt t R sc (r + 1) p).tree [s, q] =
      majority Finset.univ (fun x => (st s dflt t R sc r q).tree [s, x]) dflt := by
  rw [tree_succ, ite_eq_left (by rw [heightC_two hr]), compress_child]
  rw [faulty_succ] at hqL
  refine majority_congr dflt fun x _ => ?_
  exact fill_honest s dflt t R sc hrel hq (r := r) (α := [s, x]) (by simp [IsVertexC])
    (by simp [heightC_two hr]) hqL

/-- After round 2, a masked processor's vertex `[s, q]` holds the default. -/
theorem col_masked {r : ℕ} (hr : 1 ≤ r) {p q : P}
    (hqL : q ∈ (st s dflt t R sc (r + 1) p).faulty) :
    (st s dflt t R sc (r + 1) p).tree [s, q] = dflt := by
  rw [faulty_succ] at hqL
  rw [tree_succ]
  rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
  · rw [ite_eq_right (by simp [heightC]), pre]
    exact fill_masked (α := [s]) (by simp [IsVertexC]) (by simp [heightC]) hqL
  · rw [ite_eq_left (by rw [heightC_two hr2]), compress_child]
    rw [show (fun x => pre s dflt t R sc r p [s, x, q]) = fun _ => dflt from funext fun x =>
      fill_masked (α := [s, x]) (by simp [IsVertexC]) (by simp [heightC_two hr2]) hqL]
    exact majority_const _ _

/-- After round 2, the correct processors that have not masked a correct `q` agree on `[s, q]`.
-/
theorem col_common (hrel : sc.Reliable) {r : ℕ} (hr : 2 ≤ r) {p p' q : P} (hq : q ∉ sc.byz)
    (hqL : q ∉ (st s dflt t R sc r p).faulty) (hqL' : q ∉ (st s dflt t R sc r p').faulty) :
    (st s dflt t R sc r p).tree [s, q] = (st s dflt t R sc r p').tree [s, q] := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rcases (show r' = 1 ∨ 2 ≤ r' by omega) with rfl | hr2
  · rw [col_two hrel hq hqL, col_two hrel hq hqL']
  · rw [col_succ hrel hr2 hq hqL, col_succ hrel hr2 hq hqL']

end Columns

/-! ### The invariant of a run -/

section Invariant

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- After `r` rounds: (1) correct processors discover only faulty processors; (2) with a
correct source, after round 2, every correct processor holds the source's input at the vertex
of every correct processor. -/
def Inv (r : ℕ) : Prop :=
  (∀ p, p ∉ sc.byz → ∀ b ∈ (st s dflt t R sc r p).faulty, b ∈ sc.byz) ∧
  (s ∉ sc.byz → 2 ≤ r → ∀ p, p ∉ sc.byz → ∀ y, y ∉ sc.byz →
    (st s dflt t R sc r p).tree [s, y] = sc.input s)

variable {s dflt t R sc}

/-- **Soundness of fault discovery**, one round: no correct processor is discovered. -/
theorem newFaulty_byz (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (hn : 2 * t < Fintype.card P) {r : ℕ} (hI : Inv s dflt t R sc r) {p : P}
    (hp : p ∉ sc.byz) : ∀ b ∈ newFaulty s dflt t R sc r p, b ∈ sc.byz := by
  classical
  intro b hb'
  rw [newFaulty, Finset.mem_union] at hb'
  rcases hb' with hb' | hb'
  · exact hI.1 p hp b hb'
  by_contra hbh
  simp only [discoveredC, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
  obtain ⟨-, α, hv, hlt, hsus⟩ := hb'
  have hL : ∀ a ∈ (st s dflt t R sc r p).faulty, a ∉ sc.honest :=
    fun a ha haH => haH (hI.1 p hp a ha)
  have hlev : heightC r + 1 ≤ 3 := by simp [heightC]
  rcases α with _ | ⟨a, _ | ⟨a2, α'⟩⟩
  · -- the root: `b` is the correct source
    have hbs : b = s := by simpa [IsVertexC] using hv
    subst hbs
    have hr : 1 ≤ r := by simp [heightC] at hlt; omega
    refine not_suspiciousC (H := sc.honest) (honest_compl_ncard hb) hn hL
      (v := sc.input b) (fun y hy => ?_) hsus
    have hy' : y ∉ sc.byz := hy
    simp only [List.nil_append, List.singleton_append]
    rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
    · exact (fill_honest b dflt t R sc hrel hy' (α := [b]) (by simp [IsVertexC])
        (by simp [heightC]) (fun h' => hy' (hI.1 p hp y h'))).trans (root_one hrel hbh y)
    · rw [fill_old (by simp [heightC_two hr2])]
      exact hI.2 hbh hr2 p hp y hy'
  · -- a vertex `[s, b]` with `b` correct
    have has : a = s := by simpa [IsVertexC] using hv
    subst has
    have hr2 : 2 ≤ r := by simp [heightC] at hlt; omega
    refine not_suspiciousC (H := sc.honest) (honest_compl_ncard hb) hn hL
      (v := (st a dflt t R sc r p).tree [a, b]) (fun y hy => ?_) hsus
    have hy' : y ∉ sc.byz := hy
    simp only [List.cons_append, List.nil_append]
    refine (fill_honest a dflt t R sc hrel hy' (α := [a, b]) (by simp [IsVertexC])
      (by simp [heightC_two hr2]) (fun h' => hy' (hI.1 p hp y h'))).trans ?_
    exact col_common hrel hr2 hbh (fun h' => hbh (hI.1 y hy' b h'))
      (fun h' => hbh (hI.1 p hp b h'))
  · simp at hlt; omega

/-- The invariant is kept by a round. -/
theorem inv_succ (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 2 * t < Fintype.card P)
    {r : ℕ} (hI : Inv s dflt t R sc r) : Inv s dflt t R sc (r + 1) := by
  have h1 : ∀ p, p ∉ sc.byz → ∀ b ∈ (st s dflt t R sc (r + 1) p).faulty, b ∈ sc.byz := by
    intro p hp b hb'
    rw [faulty_succ] at hb'
    exact newFaulty_byz hrel hb hn hI hp b hb'
  refine ⟨h1, fun hs hr p hp y hy => ?_⟩
  have hyL : y ∉ (st s dflt t R sc (r + 1) p).faulty := fun h' => hy (h1 p hp y h')
  rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
  · rw [col_two hrel hy hyL, root_one hrel hs]
  · rw [col_succ hrel hr2 hy hyL]
    exact majority_of_honest hb hn (fun x hx => hI.2 hs hr2 y hy x hx) dflt

/-- The invariant holds after every round. -/
theorem inv_all (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 2 * t < Fintype.card P) :
    ∀ r, Inv s dflt t R sc r
  | 0 => ⟨fun p _ b hb' => by simp [st, stateAfter] at hb', fun _ h => absurd h (by omega)⟩
  | r + 1 => inv_succ hrel hb hn (inv_all hrel hb hn r)

end Invariant

/-! ### Weak agreement -/

section Weak

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t R : ℕ}
  {sc : Scenario P V (Msg P V)}

/-- **Weak agreement** on `v` after round `r`: a set `S` of more than `n / 2` correct processors
such that every correct processor holds `v` at the vertex `[s, q]` of every `q ∈ S`. -/
def Weak (s : P) (dflt : V) (t R : ℕ) (sc : Scenario P V (Msg P V)) (r : ℕ) (v : V) : Prop :=
  ∃ S : Finset P, (∀ q ∈ S, q ∉ sc.byz) ∧ Fintype.card P < 2 * S.card ∧
    ∀ p, p ∉ sc.byz → ∀ q ∈ S, (st s dflt t R sc r p).tree [s, q] = v

/-- Weak agreement persists through a shift. -/
theorem weak_succ (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 2 * t < Fintype.card P)
    {r : ℕ} (hr : 2 ≤ r) {v : V} (hW : Weak s dflt t R sc r v) :
    Weak s dflt t R sc (r + 1) v := by
  classical
  obtain ⟨S, hSh, hS, hSv⟩ := hW
  have hI := inv_all (s := s) (dflt := dflt) (R := R) hrel hb hn (r + 1)
  have hh := card_honest (B := sc.byz) hb
  refine ⟨Finset.univ.filter (· ∉ sc.byz), fun q hq => (Finset.mem_filter.1 hq).2,
    by omega, fun p hp q hq => ?_⟩
  have hq' : q ∉ sc.byz := (Finset.mem_filter.1 hq).2
  rw [col_succ hrel hr hq' (fun h' => hq' (hI.1 p hp q h'))]
  exact majority_of_card hS (fun x hx => hSv q hq' x hx) dflt

theorem weak_le (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 2 * t < Fintype.card P)
    {r : ℕ} (hr : 2 ≤ r) {v : V} (hW : Weak s dflt t R sc r v) :
    ∀ r', r ≤ r' → Weak s dflt t R sc r' v := by
  intro r' hr'
  induction r', hr' using Nat.le_induction with
  | base => exact hW
  | succ r' hr' ih => exact weak_succ hrel hb hn (by omega) ih

/-- Discovered processors stay discovered. -/
theorem faulty_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p : P) :
    (st s dflt t R sc r₁ p).faulty ⊆ (st s dflt t R sc r₂ p).faulty := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    refine ih.trans ?_
    rw [faulty_succ, newFaulty]
    exact Finset.subset_union_left

end Weak

/-! ### Decisions -/

section Decide

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- Every party decides at the end of round `R`, and not before. -/
theorem status_eq (r : ℕ) (p : P) :
    status ⊤ (algC s dflt t R) sc r p =
      if r = R then some (resolveC dflt (st s dflt t R sc r p).tree (heightC R - 1) [s])
      else none := by
  simp only [status, algC_decide, length_hist]
  rfl

variable {s dflt t R sc}

theorem decides_iff (p : P) (o : V) :
    Decides ⊤ (algC s dflt t R) sc p o ↔
      resolveC dflt (st s dflt t R sc R p).tree (heightC R - 1) [s] = o := by
  rw [decides_iff_firstSome, firstSome_iff_of_ne R
    (fun r hr => by rw [status_eq, ite_eq_right hr]), status_eq, ite_eq_left rfl,
    Option.some.injEq]

/-- From round 2 on, the decision is the majority of the values at the vertices `[s, y]`. -/
theorem decision_eq (hR : 2 ≤ R) (p : P) :
    resolveC dflt (st s dflt t R sc R p).tree (heightC R - 1) [s] =
      majority Finset.univ (fun y => (st s dflt t R sc R p).tree [s, y]) dflt := by
  rw [heightC_two hR]
  rfl

/-- Weak agreement at the decision round makes every correct processor decide its value. -/
theorem decide_of_weak (hR : 2 ≤ R) {v : V} (hW : Weak s dflt t R sc R v) {p : P}
    (hp : p ∉ sc.byz) : resolveC dflt (st s dflt t R sc R p).tree (heightC R - 1) [s] = v := by
  obtain ⟨S, -, hS, hSv⟩ := hW
  rw [decision_eq hR]
  exact majority_of_card hS (hSv p hp) dflt

end Decide

/-! ### Agreement -/

section Agreement

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t R : ℕ}
  {sc : Scenario P V (Msg P V)}

open Classical in
/-- The processors *detected* after `r` rounds: discovered by every correct processor. -/
noncomputable def detected (s : P) (dflt : V) (t R : ℕ) (sc : Scenario P V (Msg P V))
    (r : ℕ) : Finset P :=
  Finset.univ.filter fun b => ∀ p, p ∉ sc.byz → b ∈ (st s dflt t R sc r p).faulty

/-- **A source not discovered in round 2.** If some processor does not discover the source in
round 2, at least `n - 2t` correct processors had the same value after round 1: weak
agreement after round 2. -/
theorem weak_two (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (h4 : 4 * t < Fintype.card P)
    {a : P} (hsa : s ∉ (st s dflt t R sc 2 a).faulty) :
    ∃ v, Weak s dflt t R sc 2 v := by
  classical
  have hn : 2 * t < Fintype.card P := by omega
  have hI := inv_all (s := s) (dflt := dflt) (R := R) hrel hb hn
  set T' := fill s dflt a (heightC 1 + 1) (st s dflt t R sc 1 a)
    (some (inbox s dflt t R sc 1 a)) (st s dflt t R sc 1 a).faulty with hT'
  have hns : ¬ SuspiciousC t (st s dflt t R sc 1 a).faulty T' ([] ++ [s]) := by
    intro hsus
    apply hsa
    rw [faulty_succ, newFaulty, Finset.mem_union, discoveredC, Finset.mem_filter]
    refine Or.inr ⟨Finset.mem_univ _, by rw [faulty_one]; simp, [], by simp [IsVertexC],
      by simp [heightC], hsus⟩
  simp only [SuspiciousC, not_or, not_exists, _root_.not_forall_not, not_and, not_lt] at hns
  obtain ⟨⟨v, hmaj⟩, hcount⟩ := hns
  have hcount := hcount v hmaj
  rw [faulty_one, Finset.card_empty, Nat.sub_zero] at hcount
  refine ⟨v, Finset.univ.filter (fun y => y ∉ sc.byz ∧ (st s dflt t R sc 1 y).tree [s] = v),
    fun q hq => (Finset.mem_filter.1 hq).2.1, ?_, fun p hp q hq => ?_⟩
  · -- at least `n - 2t` correct processors had `v`
    have hfill : ∀ y, y ∉ sc.byz → T' ([] ++ [s] ++ [y]) = (st s dflt t R sc 1 y).tree [s] :=
      fun y hy => fill_honest s dflt t R sc hrel hy (r := 1) (α := [s]) (by simp [IsVertexC])
        (by simp [heightC]) (by rw [faulty_one]; simp)
    have hsub : (Finset.univ : Finset P) ⊆
        Finset.univ.filter (fun y => y ∉ sc.byz ∧ (st s dflt t R sc 1 y).tree [s] = v) ∪
          (Finset.univ.filter fun c => c ∉ (∅ : Finset P) ∧ T' ([] ++ [s] ++ [c]) ≠ v) ∪
          Finset.univ.filter (· ∈ sc.byz) := by
      intro y _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, not_false_eq_true]
      by_cases hy : y ∈ sc.byz
      · exact Or.inr hy
      · by_cases hyv : (st s dflt t R sc 1 y).tree [s] = v
        · exact Or.inl (Or.inl ⟨hy, hyv⟩)
        · exact Or.inl (Or.inr (by rw [hfill y hy]; exact hyv))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (Finset.univ.filter (fun y => y ∉ sc.byz ∧ (st s dflt t R sc 1 y).tree [s] = v) ∪
        (Finset.univ.filter fun c => c ∉ (∅ : Finset P) ∧ T' ([] ++ [s] ++ [c]) ≠ v))
      (Finset.univ.filter (· ∈ sc.byz))
    have h3 := Finset.card_union_le
      (Finset.univ.filter (fun y => y ∉ sc.byz ∧ (st s dflt t R sc 1 y).tree [s] = v))
      (Finset.univ.filter fun c => c ∉ (∅ : Finset P) ∧ T' ([] ++ [s] ++ [c]) ≠ v)
    have h5 := card_filter_byz hb (Finset.univ : Finset P)
    rw [Finset.card_univ] at h1
    omega
  · have hq' := (Finset.mem_filter.1 hq).2
    rw [col_two hrel hq'.1 (fun h' => hq'.1 (hI 2 |>.1 p hp q h'))]
    exact hq'.2

/-- **No new detection.** If the source is detected after round `r ≥ 2` and round `r + 1`
detects no new processor, there is weak agreement after round `r + 1`. -/
theorem weak_of_no_new (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (h4 : 4 * t < Fintype.card P) (h2 : 2 * (t + (t - 1) ^ 2) < Fintype.card P) {r : ℕ}
    (hr : 2 ≤ r) (hsD : s ∈ detected s dflt t R sc r)
    (hno : detected s dflt t R sc (r + 1) ⊆ detected s dflt t R sc r) :
    ∃ w, Weak s dflt t R sc (r + 1) w := by
  classical
  have hn : 2 * t < Fintype.card P := by omega
  have hI := inv_all (s := s) (dflt := dflt) (R := R) hrel hb hn
  obtain ⟨p₀, hp₀⟩ := ShiftingGears.AlgorithmB.exists_honest hb h4
  set D := detected s dflt t R sc r with hD
  have hDbyz : ∀ x ∈ D, x ∈ sc.byz := fun x hx =>
    (hI r).1 p₀ hp₀ x ((Finset.mem_filter.1 hx).2 p₀ hp₀)
  -- the undetected faulty processors
  set U := Finset.univ.filter (fun x => x ∈ sc.byz ∧ x ∉ D) with hU
  -- each passes the test at `[s, x]` for some correct processor
  have hpass : ∀ x ∈ U, ∃ w : V,
      (Finset.univ.filter fun y => y ∉ sc.byz ∧ (st s dflt t R sc r y).tree [s, x] ≠ w).card +
        D.card ≤ t := by
    intro x hx
    have hxD : x ∉ detected s dflt t R sc (r + 1) := fun h' => (Finset.mem_filter.1 hx).2.2 (hno h')
    simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hxD
    obtain ⟨q, hq, hxq⟩ := hxD
    rw [faulty_succ, newFaulty, Finset.mem_union, not_or] at hxq
    obtain ⟨hxL, hxdis⟩ := hxq
    set L := (st s dflt t R sc r q).faulty with hL
    have hns : ¬ SuspiciousC t L (fill s dflt q (heightC r + 1) (st s dflt t R sc r q)
        (some (inbox s dflt t R sc r q)) L) ([s] ++ [x]) := by
      intro hsus
      apply hxdis
      simp only [discoveredC, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxL, [s], by simp [IsVertexC], by simp [heightC_two hr], hsus⟩
    simp only [SuspiciousC, not_or, not_exists, _root_.not_forall_not, not_and, not_lt] at hns
    obtain ⟨⟨w, hmaj⟩, hcount⟩ := hns
    have hcount := hcount w hmaj
    refine ⟨w, ?_⟩
    have hsub : (Finset.univ.filter fun y => y ∉ sc.byz ∧
          (st s dflt t R sc r y).tree [s, x] ≠ w) ⊆
        Finset.univ.filter fun c => c ∉ L ∧ fill s dflt q (heightC r + 1)
          (st s dflt t R sc r q) (some (inbox s dflt t R sc r q)) L ([s] ++ [x] ++ [c]) ≠ w := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hyL : y ∉ L := fun h' => hy.1 ((hI r).1 q hq y h')
      exact ⟨hyL, fun h' => hy.2 ((fill_honest s dflt t R sc hrel hy.1 (α := [s, x])
        (by simp [IsVertexC]) (by simp [heightC_two hr]) hyL).symm.trans h')⟩
    have hDL : D ⊆ L := fun b hb' => (Finset.mem_filter.1 hb').2 q hq
    have hLt : L.card ≤ t := by
      have := card_filter_byz hb L
      rwa [Finset.filter_true_of_mem (fun a ha => (hI r).1 q hq a ha)] at this
    have := Finset.card_le_card hsub
    have := Finset.card_le_card hDL
    omega
  have : Nonempty V := ⟨dflt⟩
  choose! w hw using hpass
  -- the correct processors whose rows agree with the common row
  set G := Finset.univ.filter (fun y => y ∉ sc.byz ∧
    ∀ x ∈ U, (st s dflt t R sc r y).tree [s, x] = w x) with hG
  set c : P → V := fun x => if x ∈ U then w x else (st s dflt t R sc r p₀).tree [s, x] with hc
  have hrow : ∀ y ∈ G, ∀ x, (st s dflt t R sc r y).tree [s, x] = c x := by
    intro y hy x
    have hy' := (Finset.mem_filter.1 hy).2
    by_cases hxU : x ∈ U
    · rw [hc]; simp only [hxU, ite_true]; exact hy'.2 x hxU
    · rw [hc]; simp only [hxU, ite_false]
      by_cases hx : x ∈ sc.byz
      · have hxD : x ∈ D := by
          by_contra h'
          exact hxU (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, h'⟩)
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [col_masked (by omega) ((Finset.mem_filter.1 hxD).2 y hy'.1),
          col_masked (by omega) ((Finset.mem_filter.1 hxD).2 p₀ hp₀)]
      · exact col_common hrel hr hx (fun h' => hx ((hI r).1 y hy'.1 x h'))
          (fun h' => hx ((hI r).1 p₀ hp₀ x h'))
  refine ⟨majority Finset.univ c dflt, G, fun q hq => (Finset.mem_filter.1 hq).2.1, ?_,
    fun p hp q hq => ?_⟩
  · -- counting: at most `(t - 1)²` correct rows differ from the common row
    have hk : 1 ≤ D.card := Finset.card_pos.2 ⟨s, hsD⟩
    have hUD : U.card + D.card ≤ t := by
      have hdisj : Disjoint U D := Finset.disjoint_left.2 fun x hx => (Finset.mem_filter.1 hx).2.2
      have hsub : U ∪ D ⊆ Finset.univ.filter (· ∈ sc.byz) := by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.1⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hDbyz x hx⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at this
      have := card_filter_byz hb (Finset.univ : Finset P)
      omega
    set Dev := fun x => Finset.univ.filter fun y => y ∉ sc.byz ∧
      (st s dflt t R sc r y).tree [s, x] ≠ w x with hDev
    have hcover : Finset.univ.filter (· ∉ sc.byz) ⊆ G ∪ U.biUnion Dev := by
      intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      by_cases hgood : ∀ x ∈ U, (st s dflt t R sc r y).tree [s, x] = w x
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy', hgood⟩)
      · push Not at hgood
        obtain ⟨x, hxU, hxy⟩ := hgood
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hxU, ?_⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy', hxy⟩
    have hsum : (U.biUnion Dev).card ≤ (t - 1) ^ 2 := by
      refine (card_biUnion_le_mul U Dev (t - D.card) fun x hx => ?_).trans ?_
      · have := hw x hx
        simp only [hDev]
        omega
      · rw [sq]
        exact Nat.mul_le_mul (by omega) (by omega)
    have h1 := Finset.card_le_card hcover
    have h2' := Finset.card_union_le G (U.biUnion Dev)
    have h3 := card_honest (B := sc.byz) hb
    omega
  · have hq' := (Finset.mem_filter.1 hq).2
    rw [col_succ hrel hr hq'.1 (fun h' => hq'.1 ((hI (r + 1)).1 p hp q h'))]
    exact majority_congr dflt fun x _ => hrow q hq x

/-- **All faults detected.** If every faulty processor is detected after round `r ≥ 2`, the
correct processors hold the same values at the vertices `[s, y]`. -/
theorem rows_eq (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 2 * t < Fintype.card P)
    {r : ℕ} (hr : 2 ≤ r) (hall : ∀ x, x ∈ sc.byz → x ∈ detected s dflt t R sc r)
    {p p' : P} (hp : p ∉ sc.byz) (hp' : p' ∉ sc.byz) (y : P) :
    (st s dflt t R sc r p).tree [s, y] = (st s dflt t R sc r p').tree [s, y] := by
  classical
  have hI := inv_all (s := s) (dflt := dflt) (R := R) hrel hb hn r
  by_cases hy : y ∈ sc.byz
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hyD := Finset.mem_filter.1 (hall y hy)
    rw [col_masked (by omega) (hyD.2 p hp), col_masked (by omega) (hyD.2 p' hp')]
  · exact col_common hrel hr hy (fun h' => hy (hI.1 p hp y h')) (fun h' => hy (hI.1 p' hp' y h'))

end Agreement

section Agreement

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t R : ℕ}
  {sc : Scenario P V (Msg P V)}

theorem detected_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    detected s dflt t R sc r₁ ⊆ detected s dflt t R sc r₂ := by
  classical
  intro b hbD
  simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and] at hbD ⊢
  exact fun p hp => faulty_mono h p (hbD p hp)

/-- If the source is detected after round 2 and every later round up to `R` detects a new
processor, all faulty processors are detected after round `R = t + 1`. -/
theorem all_detected (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (h4 : 4 * t < Fintype.card P) (hR : R = t + 1) (hs2 : s ∈ detected s dflt t R sc 2)
    (hnew : ∀ r, 2 ≤ r → r + 1 ≤ R →
      ¬ detected s dflt t R sc (r + 1) ⊆ detected s dflt t R sc r) :
    ∀ x, x ∈ sc.byz → x ∈ detected s dflt t R sc R := by
  classical
  have hn : 2 * t < Fintype.card P := by omega
  have hI := inv_all (s := s) (dflt := dflt) (R := R) hrel hb hn
  obtain ⟨p₀, hp₀⟩ := ShiftingGears.AlgorithmB.exists_honest hb h4
  have hcard : ∀ j, 2 + j ≤ R → j + 1 ≤ (detected s dflt t R sc (2 + j)).card := by
    intro j
    induction j with
    | zero => intro _; exact Finset.card_pos.2 ⟨s, hs2⟩
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hss : detected s dflt t R sc (2 + j) ⊂ detected s dflt t R sc (2 + (j + 1)) :=
        ⟨detected_mono (by omega), hnew (2 + j) (by omega) (by omega)⟩
      have := Finset.card_lt_card hss
      omega
  have hDt : t ≤ (detected s dflt t R sc R).card := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · omega
    · have := hcard (t - 1) (by omega)
      rwa [show 2 + (t - 1) = R by omega, show t - 1 + 1 = t by omega] at this
  intro x hx
  by_contra hxD
  have hsub : insert x (detected s dflt t R sc R) ⊆ Finset.univ.filter (· ∈ sc.byz) := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hI R).1 p₀ hp₀ y ((Finset.mem_filter.1 hy).2 p₀ hp₀)⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxD] at h1
  have := card_filter_byz hb (Finset.univ : Finset P)
  omega

end Agreement

/-- **Theorem 3 and the Proposition for Algorithm C** (Section 4), with the bounds of the
paper's proof sketch. If `4 t < n` and `2 (t + (t - 1)²) < n`, Algorithm C solves Byzantine
broadcast against at most `t` Byzantine parties, and every honest party decides within `t + 1`
rounds. -/
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t : ℕ)
    (h4 : 4 * t < Fintype.card P) (h2 : 2 * (t + (t - 1) ^ 2) < Fintype.card P) :
    Solves ⊤ (algC s dflt t (roundsC t)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algC s dflt t (roundsC t)) sc (roundsC t) := by
  classical
  refine ⟨fun sc hZ hrel => ?_, fun sc p _ => ⟨roundsC t, le_rfl, _, by
    rw [status_eq, ite_eq_left rfl]⟩⟩
  have hb : sc.byz.ncard ≤ t := by simpa using hZ
  have hn : 2 * t < Fintype.card P := by omega
  have hI := inv_all (s := s) (dflt := dflt) (R := roundsC t) hrel hb hn
  have hR : roundsC t = t + 1 := rfl
  -- validity: a correct source's input persists
  have hval : s ∉ sc.byz → ∀ p, p ∉ sc.byz →
      resolveC dflt (st s dflt t (roundsC t) sc (roundsC t) p).tree
        (heightC (roundsC t) - 1) [s] = sc.input s := by
    intro hs p hp
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      exact root_one hrel hs p
    · have hh := card_honest (B := sc.byz) hb
      have hW : Weak s dflt t (roundsC t) sc 2 (sc.input s) :=
        ⟨Finset.univ.filter (· ∉ sc.byz), fun q hq => (Finset.mem_filter.1 hq).2,
          by omega, fun p hp q hq => (hI 2).2 hs le_rfl p hp q (Finset.mem_filter.1 hq).2⟩
      exact decide_of_weak (by omega) (weak_le hrel hb hn le_rfl hW _ (by omega)) hp
  refine ⟨fun p _ => ⟨_, (decides_iff p _).2 rfl⟩, fun hs p hp => (decides_iff p _).2
    (hval hs p hp), fun p hp q hq v w hv hw => ?_⟩
  rw [decides_iff] at hv hw
  rw [← hv, ← hw]
  by_cases hs : s ∉ sc.byz
  · rw [hval hs p hp, hval hs q hq]
  rw [not_not] at hs
  -- a faulty source: `t ≥ 1`, so the decision comes after round 2
  have ht : 1 ≤ t := by
    have := (Set.ncard_pos (Set.toFinite sc.byz)).2 ⟨s, hs⟩
    omega
  have hR2 : 2 ≤ roundsC t := by omega
  have hdec : ∀ r, 2 ≤ r → r ≤ roundsC t → ∀ x, Weak s dflt t (roundsC t) sc r x →
      resolveC dflt (st s dflt t (roundsC t) sc (roundsC t) p).tree (heightC (roundsC t) - 1)
          [s] =
        resolveC dflt (st s dflt t (roundsC t) sc (roundsC t) q).tree (heightC (roundsC t) - 1)
          [s] := by
    intro r hr hrR x hW
    have hW' := weak_le hrel hb hn hr hW _ hrR
    rw [decide_of_weak hR2 hW' hp, decide_of_weak hR2 hW' hq]
  by_cases hA : ∃ a, s ∉ (st s dflt t (roundsC t) sc 2 a).faulty
  · -- the source is not discovered in round 2 by some processor
    obtain ⟨a, ha⟩ := hA
    obtain ⟨x, hW⟩ := weak_two hrel hb h4 ha
    exact hdec 2 le_rfl hR2 x hW
  push Not at hA
  have hs2 : s ∈ detected s dflt t (roundsC t) sc 2 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun p _ => hA p⟩
  by_cases hB : ∃ r, 2 ≤ r ∧ r + 1 ≤ roundsC t ∧
      detected s dflt t (roundsC t) sc (r + 1) ⊆ detected s dflt t (roundsC t) sc r
  · -- some round detects no new fault
    obtain ⟨r, hr, hrR, hno⟩ := hB
    obtain ⟨x, hW⟩ := weak_of_no_new hrel hb h4 h2 hr (detected_mono hr hs2) hno
    exact hdec (r + 1) (by omega) hrR x hW
  · -- every round detects a new fault: all faults are masked at the end
    push Not at hB
    have hall := all_detected hrel hb h4 hR hs2 (fun r hr hrR h' => hB r hr hrR h')
    rw [decision_eq hR2, decision_eq hR2]
    exact majority_congr dflt fun y _ => rows_eq hrel hb hn hR2 hall hp hq y

end ShiftingGears.AlgorithmC
