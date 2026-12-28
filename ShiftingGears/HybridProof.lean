import ShiftingGears.Hybrid
import ShiftingGears.AlgorithmAProof
import ShiftingGears.AlgorithmCProof

/-!
# The hybrid: the proof

The proof combines the proofs for Algorithms A, B and C, over the single run of the hybrid.

1. **Facts about the run**, phase by phase.
2. **The invariant**: correct processors discover only faulty processors, and the facts about
   the trees that each phase needs.
3. **Phase A**: the correct processors agree on the root at the end of the phase, or at least
   `k = x (d - 3) + y` faults below the root are detected (the proof for Algorithm A).
4. **Phase B**: they agree at the end of the phase, or `d - 2` more faults are detected per
   block. Here Corollary 1 of the Hidden Fault Lemma needs `4 t ≤ n + 2 k`, since `k` faults
   are already detected (`abs_hidden_gen`).
5. **Phase C**: as in the proof for Algorithm C, starting with at least `m` detected faults.
-/

namespace ShiftingGears.Hybrid

open Cslib.Byzantine.LockStep ShiftingGears.Exponential
open ShiftingGears.AlgorithmB (height BState)
open ShiftingGears.AlgorithmC (IsVertexC resolveC)

variable {P V : Type*}

/-! ## Rounds and phases -/

theorem lvl_A {d a b r : ℕ} (hr : r < a) : lvl d a b r = height d r := by
  simp [lvl, hr]

theorem lvl_B {d a b r : ℕ} (h1 : a ≤ r) (h2 : r < a + b) : lvl d a b r = height d (r - a + 1) := by
  unfold lvl
  rw [ite_eq_right (by omega), ite_eq_left h2]

theorem lvl_AB {d a b : ℕ} : lvl d a b (a + b) = 1 := by
  unfold lvl
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem lvl_C {d a b r : ℕ} (h : a + b < r) : lvl d a b r = 2 := by
  unfold lvl
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The filled vertices are shorter than `d`. -/
theorem lvl_lt {d a b : ℕ} (hd : 3 ≤ d) (r : ℕ) : lvl d a b r < d := by
  have hh : ∀ k, height d k < d := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [AlgorithmB.height]; omega
    · exact (AlgorithmB.height_pos_le (by omega) k hk).2
  unfold lvl
  split_ifs
  · exact hh r
  · exact hh _
  · omega
  · omega

/-! ## Facts about a run -/

section Run

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d a b R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- `p`'s state after `r` rounds of the run. -/
noncomputable def st (r : ℕ) (p : P) : BState P V :=
  stateAfter s dflt t d a b p (sc.input p) (hist ⊤ (algH s dflt t d a b R) sc r p) r

/-- What `p` receives in round `r + 1`. -/
noncomputable def inbox (r : ℕ) (p : P) : Inbox P (Msg P V) :=
  fun q => deliver ⊤ (algH s dflt t d a b R) sc (hist ⊤ (algH s dflt t d a b R) sc r) r q p

/-- In the phases A and B: `p`'s set of discovered processors after the information gathering
of round `r + 1`. -/
noncomputable def newFaulty (r : ℕ) (p : P) : Finset P :=
  (st s dflt t d a b R sc r p).faulty ∪
    AlgorithmB.discovered s t (lvl d a b r + 1) (st s dflt t d a b R sc r p).faulty
      (AlgorithmB.fill s dflt p (lvl d a b r + 1) (st s dflt t d a b R sc r p)
        (some (inbox s dflt t d a b R sc r p)) (st s dflt t d a b R sc r p).faulty)

/-- In the phases A and B: `p`'s tree at the end of round `r + 1`, before shifting. -/
noncomputable def pre (r : ℕ) (p : P) : List P → V :=
  AlgorithmB.fill s dflt p (lvl d a b r + 1) (st s dflt t d a b R sc r p)
    (some (inbox s dflt t d a b R sc r p)) (newFaulty s dflt t d a b R sc r p)

/-- In phase C: `p`'s set of discovered processors at the end of round `r + 1`. -/
noncomputable def newFaultyC (r : ℕ) (p : P) : Finset P :=
  (st s dflt t d a b R sc r p).faulty ∪
    AlgorithmC.discoveredC s t (lvl d a b r + 1) (st s dflt t d a b R sc r p).faulty
      (AlgorithmC.fill s dflt p (lvl d a b r + 1) (st s dflt t d a b R sc r p)
        (some (inbox s dflt t d a b R sc r p)) (st s dflt t d a b R sc r p).faulty)

/-- In phase C: `p`'s tree at the end of round `r + 1`, before shifting. -/
noncomputable def preC (r : ℕ) (p : P) : List P → V :=
  AlgorithmC.fill s dflt p (lvl d a b r + 1) (st s dflt t d a b R sc r p)
    (some (inbox s dflt t d a b R sc r p)) (newFaultyC s dflt t d a b R sc r p)

/-- The state after `r` rounds only depends on the first `r` inboxes. -/
theorem stateAfter_take (p : P) (x : V) (h : History P (Msg P V)) {k r : ℕ} (hr : r ≤ k) :
    stateAfter s dflt t d a b p x (h.take k) r = stateAfter s dflt t d a b p x h r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stateAfter, ih (by omega), List.getElem?_take, show r < k by omega, ite_true]

theorem st_succ (r : ℕ) (p : P) :
    st s dflt t d a b R sc (r + 1) p =
      step s dflt t d a b p r (st s dflt t d a b R sc r p)
        (some (inbox s dflt t d a b R sc r p)) := by
  have h1 : stateAfter s dflt t d a b p (sc.input p)
      (hist ⊤ (algH s dflt t d a b R) sc (r + 1) p) r = st s dflt t d a b R sc r p := by
    rw [st, ← take_hist ⊤ (algH s dflt t d a b R) sc (Nat.le_succ r) p,
      stateAfter_take s dflt t d a b p _ _ le_rfl]
  rw [st, stateAfter, h1, getElem?_hist ⊤ (algH s dflt t d a b R) sc (Nat.lt_succ_self r) p]
  rfl

variable {s dflt t d a b R sc}

/-! ### Phase A -/

/-- A round of phase A with a shift: at the end of the phase, or when the paths reach `d`
vertices. -/
theorem faulty_A_shift {r : ℕ} (hr : r < a) (hsh : r + 1 = a ∨ lvl d a b r + 1 = d) (p : P) :
    (st s dflt t d a b R sc (r + 1) p).faulty =
      newFaulty s dflt t d a b R sc r p ∪ AlgorithmA.discoveredRed s t (lvl d a b r + 1)
        (newFaulty s dflt t d a b R sc r p) (pre s dflt t d a b R sc r p) := by
  rw [st_succ]
  simp only [step, hr, ite_true]
  unfold AlgorithmA.step
  split_ifs <;> first | rfl | omega

theorem tree_A_shift {r : ℕ} (hr : r < a) (hsh : r + 1 = a ∨ lvl d a b r + 1 = d) (p : P) :
    (st s dflt t d a b R sc (r + 1) p).tree = fun γ => if γ = [s] then
      (AlgorithmA.resolve' t (pre s dflt t d a b R sc r p) (lvl d a b r + 1 - 1) [s]).getD dflt
      else dflt := by
  rw [st_succ]
  simp only [step, hr, ite_true]
  unfold AlgorithmA.step
  split_ifs <;> first | rfl | omega

theorem faulty_A_noshift {r : ℕ} (hr : r < a) (h1 : r + 1 ≠ a) (h2 : lvl d a b r + 1 ≠ d)
    (p : P) : (st s dflt t d a b R sc (r + 1) p).faulty = newFaulty s dflt t d a b R sc r p := by
  rw [st_succ]
  simp only [step, hr, ite_true]
  unfold AlgorithmA.step
  split_ifs <;> first | rfl | omega

theorem tree_A_noshift {r : ℕ} (hr : r < a) (h1 : r + 1 ≠ a) (h2 : lvl d a b r + 1 ≠ d)
    (p : P) : (st s dflt t d a b R sc (r + 1) p).tree = pre s dflt t d a b R sc r p := by
  rw [st_succ]
  simp only [step, hr, ite_true]
  unfold AlgorithmA.step
  split_ifs <;> first | rfl | omega

/-! ### Phase B -/

theorem faulty_B {r : ℕ} (h1 : a ≤ r) (h2 : r < a + b) (p : P) :
    (st s dflt t d a b R sc (r + 1) p).faulty = newFaulty s dflt t d a b R sc r p := by
  rw [st_succ]
  simp only [step, show ¬ r < a by omega, h2, ite_true, ite_false]
  rfl

theorem tree_B {r : ℕ} (h1 : a ≤ r) (h2 : r < a + b) (p : P) :
    (st s dflt t d a b R sc (r + 1) p).tree =
      if lvl d a b r + 1 = d then
        fun γ => if γ = [s] then
          resolve dflt (pre s dflt t d a b R sc r p) (lvl d a b r + 1 - 1) [s] else dflt
      else pre s dflt t d a b R sc r p := by
  rw [st_succ]
  simp only [step, show ¬ r < a by omega, h2, ite_true, ite_false]
  rfl

/-! ### Phase C -/

theorem faulty_C {r : ℕ} (h : a + b ≤ r) (p : P) :
    (st s dflt t d a b R sc (r + 1) p).faulty = newFaultyC s dflt t d a b R sc r p := by
  rw [st_succ]
  simp only [step, show ¬ r < a by omega, show ¬ r < a + b by omega, ite_false]
  rfl

theorem tree_C {r : ℕ} (h : a + b ≤ r) (p : P) :
    (st s dflt t d a b R sc (r + 1) p).tree =
      if lvl d a b r + 1 = 3 then AlgorithmC.compress dflt (preC s dflt t d a b R sc r p)
      else preC s dflt t d a b R sc r p := by
  rw [st_succ]
  simp only [step, show ¬ r < a by omega, show ¬ r < a + b by omega, ite_false]
  rfl

/-! ### Delivery -/

/-- **Delivery** in the phases A and B. -/
theorem fill_honest (hrel : sc.Reliable) {r : ℕ} (hr : r < a + b) {p q : P} (hq : q ∉ sc.byz)
    {α : List P} (hv : IsVertex s (α ++ [q])) (hl : (α ++ [q]).length = lvl d a b r + 1)
    {L : Finset P} (hL : q ∉ L) :
    AlgorithmB.fill s dflt p (lvl d a b r + 1) (st s dflt t d a b R sc r p)
      (some (inbox s dflt t d a b R sc r p)) L (α ++ [q]) =
        (st s dflt t d a b R sc r q).tree α := by
  rw [AlgorithmB.fill_new hv hl]
  simp only [hL, ite_false]
  by_cases hqp : q = p
  · subst hqp
    simp
  · have hadj : (⊤ : SimpleGraph P).Adj q p := by simpa using hqp
    have hα : α.length = lvl d a b r := by simp at hl; omega
    simp [hqp, claimed, inbox, deliver_honest ⊤ (algH s dflt t d a b R) sc hrel hq hadj,
      algH_send, send, hα, IsVertexH, hr, hv, st]

/-- **Delivery** in phase C. -/
theorem fill_honestC (hrel : sc.Reliable) {r : ℕ} (hr : a + b ≤ r) {p q : P} (hq : q ∉ sc.byz)
    {α : List P} (hv : IsVertexC s (α ++ [q])) (hl : (α ++ [q]).length = lvl d a b r + 1)
    {L : Finset P} (hL : q ∉ L) :
    AlgorithmC.fill s dflt p (lvl d a b r + 1) (st s dflt t d a b R sc r p)
      (some (inbox s dflt t d a b R sc r p)) L (α ++ [q]) =
        (st s dflt t d a b R sc r q).tree α := by
  rw [AlgorithmC.fill_new hv hl]
  simp only [hL, ite_false]
  by_cases hqp : q = p
  · subst hqp
    simp
  · have hadj : (⊤ : SimpleGraph P).Adj q p := by simpa using hqp
    have hα : α.length = lvl d a b r := by simp at hl; omega
    simp [hqp, claimed, inbox, deliver_honest ⊤ (algH s dflt t d a b R) sc hrel hq hadj,
      algH_send, send, hα, IsVertexH, show ¬ r < a + b by omega, hv, st]

/-! ### How the level changes -/

theorem lvl_pos {d a b r : ℕ} (hd : 2 ≤ d) (hr : 0 < r) : 0 < lvl d a b r := by
  unfold lvl
  split_ifs
  · exact (AlgorithmB.height_pos_le hd r hr).1
  · exact (AlgorithmB.height_pos_le hd _ (by omega)).1
  · omega
  · omega

theorem lvl_zero {d a b : ℕ} (ha : 0 < a) : lvl d a b 0 = 0 := by
  rw [lvl_A ha]; rfl

theorem lvl_succ_A {d a b r : ℕ} (hr : r + 1 < a) :
    lvl d a b (r + 1) = if lvl d a b r + 1 = d then 1 else lvl d a b r + 1 := by
  rw [lvl_A hr, lvl_A (by omega)]
  rfl

theorem lvl_end_A {d a b : ℕ} : lvl d a b a = 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using (lvl_AB (d := d) (a := a) (b := 0))
  · rw [lvl_B le_rfl (by omega), Nat.sub_self]
    simp [AlgorithmB.height]

theorem lvl_succ_B {d a b r : ℕ} (h1 : a ≤ r) (h2 : r + 1 < a + b) :
    lvl d a b (r + 1) = if lvl d a b r + 1 = d then 1 else lvl d a b r + 1 := by
  rw [lvl_B h1 (by omega), lvl_B (by omega) h2, show r + 1 - a + 1 = (r - a + 1) + 1 by omega]
  rfl

end Run

/-! ## The invariant of a run -/

section Invariant

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d a b R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- After `r` rounds, for correct `p` and `q`: (1) `p` has discovered only faulty processors;
(2) in the phases A and B, `p` stores at a vertex `α ++ [q]` below the root what `q` stores at
`α`; (3) in the phases A and B, with a correct source, the root holds its input; (4) in phase
C, with a correct source, every correct processor holds its input at the vertex `[s, y]` of
every correct `y`. -/
def Inv (r : ℕ) : Prop :=
  (∀ p, p ∉ sc.byz → ∀ e ∈ (st s dflt t d a b R sc r p).faulty, e ∈ sc.byz) ∧
  (r ≤ a + b → ∀ p, p ∉ sc.byz → ∀ q, q ∉ sc.byz → ∀ α : List P, α ≠ [] →
    IsVertex s (α ++ [q]) → (α ++ [q]).length ≤ lvl d a b r →
      (st s dflt t d a b R sc r p).tree (α ++ [q]) = (st s dflt t d a b R sc r q).tree α) ∧
  (s ∉ sc.byz → 0 < r → r ≤ a + b → ∀ p, p ∉ sc.byz →
    (st s dflt t d a b R sc r p).tree [s] = sc.input s) ∧
  (s ∉ sc.byz → a + b + 1 ≤ r → ∀ p, p ∉ sc.byz → ∀ y, y ∉ sc.byz →
    (st s dflt t d a b R sc r p).tree [s, y] = sc.input s)

variable {s dflt t d a b R sc}

/-- **Soundness of fault discovery** in the phases A and B, one round. -/
theorem newFaulty_byz (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (ha : 0 < a) {r : ℕ} (hr : r < a + b)
    (hI : Inv s dflt t d a b R sc r) {p : P} (hp : p ∉ sc.byz) :
    ∀ b' ∈ newFaulty s dflt t d a b R sc r p, b' ∈ sc.byz := by
  classical
  have hlev := lvl_lt (a := a) (b := b) hd r
  intro b' hb'
  rw [newFaulty, Finset.mem_union] at hb'
  rcases hb' with hb' | hb'
  · exact hI.1 p hp b' hb'
  by_contra hbh
  simp only [AlgorithmB.discovered, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
  obtain ⟨-, α, hv, hlt, hsus⟩ := hb'
  set v : V := if α = [] then sc.input s else (st s dflt t d a b R sc r b').tree α with hvdef
  have hpar : ∀ c, c ∉ sc.byz → (st s dflt t d a b R sc r c).tree (α ++ [b']) = v := by
    intro c hc
    by_cases hα : α = []
    · subst hα
      have hbs : b' = s := by simpa [IsVertex] using hv.1
      subst hbs
      have hr0 : 0 < r := by
        by_contra hr0
        have : r = 0 := by omega
        subst this
        rw [lvl_zero ha] at hlt
        simp at hlt
      simp only [hvdef, ite_true, List.nil_append]
      exact hI.2.2.1 hbh hr0 (by omega) c hc
    · rw [hvdef, ite_eq_right hα]
      exact hI.2.1 (by omega) c hc b' hbh α hα hv (by omega)
  refine AlgorithmB.not_suspicious (H := sc.honest) (AlgorithmB.honest_compl_ncard hb) hv.2
    (by omega) (fun a' ha' => by simpa [Scenario.honest] using hI.1 p hp a' ha') (v := v) ?_ hsus
  intro c hc hcH
  have hcn : c ∉ α ++ [b'] := (Finset.mem_filter.1 hc).2
  have hcL : c ∉ (st s dflt t d a b R sc r p).faulty := fun h' => hcH (hI.1 p hp c h')
  rcases (show (α ++ [b'] ++ [c]).length ≤ lvl d a b r + 1 by simp at hlt ⊢; omega).lt_or_eq
    with hl | hl
  · rw [AlgorithmB.fill_old (by omega),
      hI.2.1 (by omega) p hp c hcH (α ++ [b']) (by simp) (hv.append hcn) (by omega)]
    exact hpar c hcH
  · rw [fill_honest hrel hr hcH (hv.append hcn) hl hcL]
    exact hpar c hcH

/-- In the phases A and B, at the end of each round, before shifting, the trees of the correct
processors satisfy `ChildRel`. -/
theorem pre_childRel (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (ha : 0 < a) {r : ℕ} (hr : r < a + b)
    (hI : Inv s dflt t d a b R sc r) :
    AlgorithmB.ChildRel s sc.honest (lvl d a b r + 1) (pre s dflt t d a b R sc r) := by
  intro p hp q hq α hα hv hl
  have hp' : p ∉ sc.byz := hp
  have hq' : q ∉ sc.byz := hq
  unfold pre
  rcases hl.lt_or_eq with hl | hl
  · rw [AlgorithmB.fill_old (by omega), AlgorithmB.fill_old (by simp at hl; omega)]
    exact hI.2.1 (by omega) p hp' q hq' α hα hv (by omega)
  · rw [fill_honest hrel hr hq' hv hl
      (fun h' => hq' (newFaulty_byz hrel hb hd hdn ha hr hI hp' q h')),
      AlgorithmB.fill_old (by simp at hl; omega)]

/-- In the phases A and B, with a correct source, the root of a correct processor holds the
source's input at the end of each round, before shifting. -/
theorem pre_root (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (ha : 0 < a) {r : ℕ} (hr : r < a + b)
    (hI : Inv s dflt t d a b R sc r) (hs : s ∉ sc.byz) {p : P} (hp : p ∉ sc.byz) :
    pre s dflt t d a b R sc r p [s] = sc.input s := by
  unfold pre
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have := fill_honest (R := R) (s := s) (dflt := dflt) (t := t) (d := d) (a := a) (b := b)
      hrel hr hs (p := p) (α := [])
      (by simp [IsVertex]) (by rw [lvl_zero ha]; simp) (L := newFaulty s dflt t d a b R sc 0 p)
      (fun h' => hs (newFaulty_byz hrel hb hd hdn ha hr hI hp s h'))
    simpa [st, stateAfter] using this
  · have hpos := lvl_pos (a := a) (b := b) (d := d) (by omega) hr0
    rw [AlgorithmB.fill_old (lev := lvl d a b r + 1) (by simp; omega)]
    exact hI.2.2.1 hs hr0 (by omega) p hp

/-- **Soundness of fault discovery during reduction**, at a shift of phase A. -/
theorem discoveredRed_byz (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (ha : 0 < a) {r : ℕ} (hr : r < a + b)
    (hI : Inv s dflt t d a b R sc r) {p : P} (hp : p ∉ sc.byz) :
    ∀ b' ∈ AlgorithmA.discoveredRed s t (lvl d a b r + 1) (newFaulty s dflt t d a b R sc r p)
      (pre s dflt t d a b R sc r p), b' ∈ sc.byz := by
  classical
  have hlev := lvl_lt (a := a) (b := b) hd r
  have hH := AlgorithmB.honest_compl_ncard hb
  have hCR := pre_childRel hrel hb hd hdn ha hr hI
  intro b' hb'
  by_contra hbh
  simp only [AlgorithmA.discoveredRed, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
  obtain ⟨-, α, hv, hlt, hsus⟩ := hb'
  set v : V := if α = [] then sc.input s else pre s dflt t d a b R sc r b' α with hvdef
  refine AlgorithmB.not_suspicious (H := sc.honest) hH hv.2 (by omega)
    (fun a' ha' => by
      simpa [Scenario.honest] using newFaulty_byz hrel hb hd hdn ha hr hI hp a' ha')
    (v := some v) ?_ hsus
  intro c hc hcH
  have hcn : c ∉ α ++ [b'] := (Finset.mem_filter.1 hc).2
  have := AlgorithmA.abs_correctness' (t := t) hH (by omega) hCR (p := p) hp hcH
    (β := α ++ [b']) (by simp) (hv.append hcn) (by simp at hlt ⊢; omega)
  rw [AlgorithmA.red'] at this
  rw [this, Option.some.injEq]
  by_cases hα : α = []
  · subst hα
    have hbs : b' = s := by simpa [IsVertex] using hv.1
    subst hbs
    simp only [hvdef, ite_true, List.nil_append]
    exact pre_root hrel hb hd hdn ha hr hI hbh hcH
  · rw [hvdef, ite_eq_right hα]
    exact hCR c hcH b' hbh α hα hv (by simp at hlt ⊢; omega)

end Invariant

/-! ### The columns of phase C -/

section Columns

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d a b R : ℕ}
  {sc : Scenario P V (Msg P V)}

/-- After C's round 2, `p` holds at `[s, q]`, unless `q` is masked, `q`'s preferred value. -/
theorem col_first (hrel : sc.Reliable) {p q : P} (hq : q ∉ sc.byz)
    (hqL : q ∉ (st s dflt t d a b R sc (a + b + 1) p).faulty) :
    (st s dflt t d a b R sc (a + b + 1) p).tree [s, q] =
      (st s dflt t d a b R sc (a + b) q).tree [s] := by
  rw [tree_C le_rfl, ite_eq_right (by rw [lvl_AB]; omega), preC]
  rw [faulty_C le_rfl] at hqL
  exact fill_honestC hrel le_rfl hq (α := [s]) (by simp [IsVertexC]) (by rw [lvl_AB]; simp) hqL

/-- After a later round of phase C, `p` holds at `[s, q]`, unless `q` is masked, the majority of
`q`'s values at the vertices `[s, x]`. -/
theorem col_succ (hrel : sc.Reliable) {r : ℕ} (hr : a + b + 1 ≤ r) {p q : P} (hq : q ∉ sc.byz)
    (hqL : q ∉ (st s dflt t d a b R sc (r + 1) p).faulty) :
    (st s dflt t d a b R sc (r + 1) p).tree [s, q] =
      majority Finset.univ (fun x => (st s dflt t d a b R sc r q).tree [s, x]) dflt := by
  rw [tree_C (by omega), ite_eq_left (by rw [lvl_C (by omega)]), AlgorithmC.compress_child]
  rw [faulty_C (by omega)] at hqL
  refine majority_congr dflt fun x _ => ?_
  exact fill_honestC hrel (by omega) hq (α := [s, x]) (by simp [IsVertexC])
    (by rw [lvl_C (by omega)]; simp) hqL

/-- In phase C, a masked processor's vertex `[s, q]` holds the default. -/
theorem col_masked {r : ℕ} (hr : a + b ≤ r) {p q : P}
    (hqL : q ∈ (st s dflt t d a b R sc (r + 1) p).faulty) :
    (st s dflt t d a b R sc (r + 1) p).tree [s, q] = dflt := by
  rw [faulty_C hr] at hqL
  rw [tree_C hr]
  rcases (show r = a + b ∨ a + b < r by omega) with rfl | hr2
  · rw [ite_eq_right (by rw [lvl_AB]; omega), preC]
    exact AlgorithmC.fill_masked (α := [s]) (by simp [IsVertexC]) (by rw [lvl_AB]; simp) hqL
  · rw [ite_eq_left (by rw [lvl_C hr2]), AlgorithmC.compress_child]
    rw [show (fun x => preC s dflt t d a b R sc r p [s, x, q]) = fun _ => dflt from funext fun x =>
      AlgorithmC.fill_masked (α := [s, x]) (by simp [IsVertexC]) (by rw [lvl_C hr2]; simp) hqL]
    exact AlgorithmC.majority_const _ _

/-- In phase C, the correct processors that have not masked a correct `q` agree on `[s, q]`. -/
theorem col_common (hrel : sc.Reliable) {r : ℕ} (hr : a + b + 1 ≤ r) {p p' q : P}
    (hq : q ∉ sc.byz) (hqL : q ∉ (st s dflt t d a b R sc r p).faulty)
    (hqL' : q ∉ (st s dflt t d a b R sc r p').faulty) :
    (st s dflt t d a b R sc r p).tree [s, q] = (st s dflt t d a b R sc r p').tree [s, q] := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rcases (show r' = a + b ∨ a + b + 1 ≤ r' by omega) with rfl | hr2
  · rw [col_first hrel hq hqL, col_first hrel hq hqL']
  · rw [col_succ hrel hr2 hq hqL, col_succ hrel hr2 hq hqL']

end Columns

section Invariant2

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d a b R : ℕ}
  {sc : Scenario P V (Msg P V)}

/-- **Soundness of fault discovery** in phase C, one round. -/
theorem newFaultyC_byz (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (hn : 2 * t < Fintype.card P) (ha : 0 < a) {r : ℕ} (hr : a + b ≤ r)
    (hI : Inv s dflt t d a b R sc r) {p : P} (hp : p ∉ sc.byz) :
    ∀ e ∈ newFaultyC s dflt t d a b R sc r p, e ∈ sc.byz := by
  classical
  intro e he
  rw [newFaultyC, Finset.mem_union] at he
  rcases he with he | he
  · exact hI.1 p hp e he
  by_contra heh
  simp only [AlgorithmC.discoveredC, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨-, α, hv, hlt, hsus⟩ := he
  have hL : ∀ x ∈ (st s dflt t d a b R sc r p).faulty, x ∉ sc.honest :=
    fun x hx hxH => hxH (hI.1 p hp x hx)
  have hlev : lvl d a b r + 1 ≤ 3 := by
    rcases (show r = a + b ∨ a + b < r by omega) with rfl | hr2
    · rw [lvl_AB]; omega
    · rw [lvl_C hr2]
  rcases α with _ | ⟨a', _ | ⟨a2, α'⟩⟩
  · -- the root: `e` is the correct source
    have hes : e = s := by simpa [IsVertexC] using hv
    subst hes
    refine AlgorithmC.not_suspiciousC (H := sc.honest) (AlgorithmB.honest_compl_ncard hb) hn hL
      (v := sc.input e) (fun y hy => ?_) hsus
    have hy' : y ∉ sc.byz := hy
    simp only [List.nil_append, List.singleton_append]
    rcases (show r = a + b ∨ a + b < r by omega) with rfl | hr2
    · exact (fill_honestC hrel le_rfl hy' (α := [e]) (by simp [IsVertexC])
        (by rw [lvl_AB]; simp) (fun h' => hy' (hI.1 p hp y h'))).trans
        (hI.2.2.1 heh (by omega) le_rfl y hy')
    · rw [AlgorithmC.fill_old (by rw [lvl_C hr2]; simp)]
      exact hI.2.2.2 heh (by omega) p hp y hy'
  · -- a vertex `[s, e]` with `e` correct
    have has : a' = s := by simpa [IsVertexC] using hv
    subst has
    have hr2 : a + b < r := by
      by_contra h'
      have : r = a + b := by omega
      subst this
      rw [lvl_AB] at hlt
      simp at hlt
    refine AlgorithmC.not_suspiciousC (H := sc.honest) (AlgorithmB.honest_compl_ncard hb) hn hL
      (v := (st a' dflt t d a b R sc r p).tree [a', e]) (fun y hy => ?_) hsus
    have hy' : y ∉ sc.byz := hy
    simp only [List.cons_append, List.nil_append]
    refine (fill_honestC hrel hr hy' (α := [a', e]) (by simp [IsVertexC])
      (by rw [lvl_C hr2]; simp) (fun h' => hy' (hI.1 p hp y h'))).trans ?_
    exact col_common hrel hr2 heh (fun h' => heh (hI.1 y hy' e h'))
      (fun h' => heh (hI.1 p hp e h'))
  · simp at hlt; omega

/-- The invariant is kept by a round. -/
theorem inv_succ (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (ha : 0 < a) {r : ℕ} (hI : Inv s dflt t d a b R sc r) :
    Inv s dflt t d a b R sc (r + 1) := by
  have hn : 2 * t < Fintype.card P := by omega
  have hH := AlgorithmB.honest_compl_ncard hb
  have hlev := lvl_lt (a := a) (b := b) hd r
  have h1 : ∀ p, p ∉ sc.byz → ∀ e ∈ (st s dflt t d a b R sc (r + 1) p).faulty, e ∈ sc.byz := by
    intro p hp e he
    rcases (show r < a ∨ (a ≤ r ∧ r < a + b) ∨ a + b ≤ r by omega) with hr | ⟨hr1, hr2⟩ | hr
    · by_cases hsh : r + 1 = a ∨ lvl d a b r + 1 = d
      · rw [faulty_A_shift hr hsh, Finset.mem_union] at he
        rcases he with he | he
        · exact newFaulty_byz hrel hb hd hdn ha (by omega) hI hp e he
        · exact discoveredRed_byz hrel hb hd hdn ha (by omega) hI hp e he
      · rw [not_or] at hsh
        rw [faulty_A_noshift hr hsh.1 hsh.2] at he
        exact newFaulty_byz hrel hb hd hdn ha (by omega) hI hp e he
    · rw [faulty_B hr1 hr2] at he
      exact newFaulty_byz hrel hb hd hdn ha hr2 hI hp e he
    · rw [faulty_C hr] at he
      exact newFaultyC_byz hrel hb hn ha hr hI hp e he
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro hr1 p hp q hq α hα hv hl
    have h2 : 2 ≤ (α ++ [q]).length := by
      have := List.length_pos_of_ne_nil hα
      simp; omega
    rcases (show r < a ∨ a ≤ r by omega) with hr | hr
    · by_cases hsh : r + 1 = a ∨ lvl d a b r + 1 = d
      · exfalso
        by_cases hra : r + 1 = a
        · rw [hra, lvl_end_A] at hl; omega
        · have hsh' : lvl d a b r + 1 = d := hsh.resolve_left hra
          rw [lvl_succ_A (by omega), ite_eq_left hsh'] at hl; omega
      · rw [not_or] at hsh
        rw [tree_A_noshift hr hsh.1 hsh.2, tree_A_noshift hr hsh.1 hsh.2]
        rw [lvl_succ_A (by omega), ite_eq_right hsh.2] at hl
        exact pre_childRel hrel hb hd hdn ha (by omega) hI p hp q hq α hα hv hl
    · rcases (show r + 1 = a + b ∨ r + 1 < a + b by omega) with he | he
      · rw [he, lvl_AB] at hl; omega
      · rw [tree_B hr (by omega), tree_B hr (by omega)]
        by_cases hsh : lvl d a b r + 1 = d
        · rw [lvl_succ_B hr he, ite_eq_left hsh] at hl; omega
        · rw [ite_eq_right hsh, ite_eq_right hsh]
          rw [lvl_succ_B hr he, ite_eq_right hsh] at hl
          exact pre_childRel hrel hb hd hdn ha (by omega) hI p hp q hq α hα hv hl
  · intro hs _ hr1 p hp
    rcases (show r < a ∨ a ≤ r by omega) with hr | hr
    · by_cases hsh : r + 1 = a ∨ lvl d a b r + 1 = d
      · rw [tree_A_shift hr hsh]
        simp only [ite_true]
        have := AlgorithmA.abs_persist' (t := t) (H := sc.honest) hH (by omega)
          (pre_childRel hrel hb hd hdn ha (by omega) hI) (γ := [s]) (by simp)
          (by simp [IsVertex]) (by simp)
          (fun q hq => pre_root hrel hb hd hdn ha (by omega) hI hs hq) (p := p) hp
        simp only [AlgorithmA.red', List.length_singleton] at this
        rw [this]
        rfl
      · rw [not_or] at hsh
        rw [tree_A_noshift hr hsh.1 hsh.2]
        exact pre_root hrel hb hd hdn ha (by omega) hI hs hp
    · rw [tree_B hr (by omega)]
      by_cases hsh : lvl d a b r + 1 = d
      · rw [ite_eq_left hsh]
        simp only [ite_true]
        have := AlgorithmB.abs_persist (dflt := dflt) (H := sc.honest) hH (by omega)
          (pre_childRel hrel hb hd hdn ha (by omega) hI) (γ := [s]) (by simp)
          (by simp [IsVertex]) (by simp)
          (fun q hq => pre_root hrel hb hd hdn ha (by omega) hI hs hq) (p := p) hp
        simpa [AlgorithmB.red] using this
      · rw [ite_eq_right hsh]
        exact pre_root hrel hb hd hdn ha (by omega) hI hs hp
  · intro hs hr1 p hp y hy
    have hyL : y ∉ (st s dflt t d a b R sc (r + 1) p).faulty := fun h' => hy (h1 p hp y h')
    rcases (show r = a + b ∨ a + b + 1 ≤ r by omega) with rfl | hr2
    · rw [col_first hrel hy hyL]
      exact hI.2.2.1 hs (by omega) le_rfl y hy
    · rw [col_succ hrel hr2 hy hyL]
      exact AlgorithmC.majority_of_honest hb hn (fun x hx => hI.2.2.2 hs hr2 y hy x hx) dflt

/-- The invariant holds after every round. -/
theorem inv_all (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (ha : 0 < a) : ∀ r, Inv s dflt t d a b R sc r
  | 0 => by
    refine ⟨fun p _ e he => by simp [st, stateAfter] at he, ?_, fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
    intro _ p _ q _ α _ _ hl
    rw [lvl_zero ha] at hl
    simp at hl
  | r + 1 => inv_succ hrel hb hd hdn ha (inv_all hrel hb hd hdn ha r)

end Invariant2

/-! ## Blocks of the phases A and B -/

/-- Round `r + 1` ends with a shift of Algorithm A (at the end of phase A, or when the paths
reach `d` vertices) or of Algorithm B. -/
def ShiftAt (d a b r : ℕ) : Prop :=
  (r < a ∧ (r + 1 = a ∨ lvl d a b r + 1 = d)) ∨ (a ≤ r ∧ r < a + b ∧ lvl d a b r + 1 = d)

theorem lvl_shift {d a b r : ℕ} (hr : r < a + b) (h : ShiftAt d a b r) : lvl d a b (r + 1) = 1 := by
  rcases h with ⟨hra, h | h⟩ | ⟨h1, h2, h⟩
  · rw [h, lvl_end_A]
  · by_cases hra' : r + 1 = a
    · rw [hra', lvl_end_A]
    · rw [lvl_succ_A (by omega), ite_eq_left h]
  · by_cases he : r + 1 = a + b
    · rw [he, lvl_AB]
    · rw [lvl_succ_B h1 (by omega), ite_eq_left h]

theorem lvl_noshift {d a b r : ℕ} (hr : r + 1 < a + b) (h : ¬ ShiftAt d a b r) :
    lvl d a b (r + 1) = lvl d a b r + 1 := by
  unfold ShiftAt at h
  rcases (show r < a ∨ a ≤ r by omega) with hra | hra
  · have : r + 1 ≠ a ∧ lvl d a b r + 1 ≠ d := by
      constructor <;> intro h' <;> exact h (Or.inl ⟨hra, by tauto⟩)
    rw [lvl_succ_A (by omega), ite_eq_right this.2]
  · have : lvl d a b r + 1 ≠ d := fun h' => h (Or.inr ⟨hra, by omega, h'⟩)
    rw [lvl_succ_B hra hr, ite_eq_right this]

theorem lvl_one {d a b : ℕ} (ha : 0 < a) : lvl d a b 1 = 1 := by
  rcases (show a = 1 ∨ 1 < a by omega) with rfl | ha'
  · exact lvl_end_A
  · rw [lvl_A ha']
    simp [AlgorithmB.height]

section Block

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d a b R : ℕ}
  {sc : Scenario P V (Msg P V)}

theorem tree_noshift {r : ℕ} (hr : r < a + b) (h : ¬ ShiftAt d a b r) (p : P) :
    (st s dflt t d a b R sc (r + 1) p).tree = pre s dflt t d a b R sc r p := by
  unfold ShiftAt at h
  rcases (show r < a ∨ a ≤ r by omega) with hra | hra
  · have : r + 1 ≠ a ∧ lvl d a b r + 1 ≠ d := by
      constructor <;> intro h' <;> exact h (Or.inl ⟨hra, by tauto⟩)
    exact tree_A_noshift hra this.1 this.2 p
  · have : lvl d a b r + 1 ≠ d := fun h' => h (Or.inr ⟨hra, hr, h'⟩)
    rw [tree_B hra hr, ite_eq_right this]

/-- Discovered processors stay discovered. -/
theorem faulty_le_succ (r : ℕ) (p : P) :
    (st s dflt t d a b R sc r p).faulty ⊆ (st s dflt t d a b R sc (r + 1) p).faulty := by
  have h1 : (st s dflt t d a b R sc r p).faulty ⊆ newFaulty s dflt t d a b R sc r p :=
    Finset.subset_union_left
  rcases (show r < a ∨ (a ≤ r ∧ r < a + b) ∨ a + b ≤ r by omega) with hr | ⟨hr1, hr2⟩ | hr
  · by_cases hsh : r + 1 = a ∨ lvl d a b r + 1 = d
    · rw [faulty_A_shift hr hsh]
      exact h1.trans Finset.subset_union_left
    · rw [not_or] at hsh
      rw [faulty_A_noshift hr hsh.1 hsh.2]
      exact h1
  · rw [faulty_B hr1 hr2]; exact h1
  · rw [faulty_C hr]; exact Finset.subset_union_left

theorem faulty_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p : P) :
    (st s dflt t d a b R sc r₁ p).faulty ⊆ (st s dflt t d a b R sc r₂ p).faulty := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (faulty_le_succ _ p)

/-- During a block of the phases A and B, the root keeps the value it got at the start of the
block, after round `r + 1 - lvl r`. -/
theorem root_stable (hd : 2 ≤ d) (ha : 0 < a) (p : P) :
    ∀ r, 0 < r → r ≤ a + b → (st s dflt t d a b R sc r p).tree [s] =
      (st s dflt t d a b R sc (r + 1 - lvl d a b r) p).tree [s]
  | 0, h, _ => absurd h (lt_irrefl 0)
  | r + 1, _, hr => by
    by_cases h1 : lvl d a b (r + 1) = 1
    · rw [h1, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact absurd (lvl_one ha) h1
    have hsh : ¬ ShiftAt d a b r := fun h' => h1 (lvl_shift (by omega) h')
    have hlt : r + 1 < a + b := by
      by_contra h'
      exact h1 (by rw [show r + 1 = a + b by omega, lvl_AB])
    have hpos := lvl_pos (a := a) (b := b) hd hr0
    rw [lvl_noshift hlt hsh, tree_noshift (by omega) hsh, pre,
      AlgorithmB.fill_old (lev := lvl d a b r + 1) (by simp; omega),
      root_stable hd ha p r hr0 (by omega)]
    congr 2
    omega

/-- Before shifting, the root also holds the value it got at the start of the block. -/
theorem pre_root_stable (hd : 2 ≤ d) (ha : 0 < a) (p : P) {r : ℕ} (hr : 0 < r)
    (hrab : r < a + b) :
    pre s dflt t d a b R sc r p [s] =
      (st s dflt t d a b R sc (r + 1 - lvl d a b r) p).tree [s] := by
  have hpos := lvl_pos (a := a) (b := b) hd hr
  rw [pre, AlgorithmB.fill_old (lev := lvl d a b r + 1) (by simp; omega),
    root_stable hd ha p r hr (by omega)]

/-- **Fault masking.** If `p` had discovered `e` by the start of the block, then `p` stores the
default at every vertex `α ++ [e]` below the root. -/
theorem pre_masked (hd : 2 ≤ d) (ha : 0 < a) (p : P) :
    ∀ r, r < a + b → ∀ α e, IsVertex s (α ++ [e]) → 2 ≤ (α ++ [e]).length →
      (α ++ [e]).length ≤ lvl d a b r + 1 →
      e ∈ (st s dflt t d a b R sc (r + 1 - lvl d a b r) p).faulty →
      pre s dflt t d a b R sc r p (α ++ [e]) = dflt
  | r, hr, α, e, hv, h2, hl, he => by
    rcases hl.lt_or_eq with hl | hl
    · -- an older level: the value was stored in an earlier round of the block
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · rw [lvl_zero ha] at hl; omega
        · omega⟩
      have hsh : ¬ ShiftAt d a b r' := fun h' => by
        rw [lvl_shift (by omega) h'] at hl; omega
      have hl' := lvl_noshift hr hsh
      rw [pre, AlgorithmB.fill_old (lev := lvl d a b (r' + 1) + 1) (by omega),
        tree_noshift (by omega) hsh]
      rw [hl'] at hl he
      exact pre_masked hd ha p r' (by omega) α e hv h2 (by omega)
        (by rwa [show r' + 1 + 1 - (lvl d a b r' + 1) = r' + 1 - lvl d a b r' by omega] at he)
    · -- the new level: `e` is masked
      rw [pre, AlgorithmB.fill_new hv hl]
      have hpos : 1 ≤ lvl d a b r := by omega
      have hsub := faulty_mono (s := s) (dflt := dflt) (t := t) (d := d) (a := a) (b := b)
        (R := R) (sc := sc) (show r + 1 - lvl d a b r ≤ r by omega) p
      have : e ∈ newFaulty s dflt t d a b R sc r p := by
        rw [newFaulty]
        exact Finset.mem_union_left _ (hsub he)
      simp [this]

end Block

/-! ## Phase A -/

section PhaseA

open ShiftingGears.AlgorithmA (red' Common' Frontier' abs_persist' abs_correctness' abs_frontier'
  abs_cor3 discoveredRed)
open ShiftingGears.AlgorithmB (fill discovered Suspicious fill_congr honest_compl_ncard)

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d a b R : ℕ}
  {sc : Scenario P V (Msg P V)}

/-- The correct processors agree on the root after `r` rounds. -/
def RootAgree (s : P) (dflt : V) (t d a b R : ℕ) (sc : Scenario P V (Msg P V)) (r : ℕ) : Prop :=
  ∃ v, ∀ p, p ∉ sc.byz → (st s dflt t d a b R sc r p).tree [s] = v

open Classical in
/-- The processors *detected* after `r` rounds: discovered by every correct processor. -/
noncomputable def detected (s : P) (dflt : V) (t d a b R : ℕ) (sc : Scenario P V (Msg P V))
    (r : ℕ) : Finset P :=
  Finset.univ.filter fun e => ∀ p, p ∉ sc.byz → e ∈ (st s dflt t d a b R sc r p).faulty

theorem detected_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    detected s dflt t d a b R sc r₁ ⊆ detected s dflt t d a b R sc r₂ := by
  classical
  intro e he
  simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact fun p hp => faulty_mono h p (he p hp)

/-- In phase A, agreement on the root at the start of a block makes the root common at every
later round of the block. -/
theorem common_of_rootAgree_A (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (ha : 0 < a) {r : ℕ} (hr0 : 0 < r) (hr : r < a + b)
    (hI : Inv s dflt t d a b R sc r) (hA : RootAgree s dflt t d a b R sc (r + 1 - lvl d a b r)) :
    Common' sc.honest t (lvl d a b r + 1) (pre s dflt t d a b R sc r) [s] := by
  obtain ⟨v, hv⟩ := hA
  have hlev := lvl_lt (a := a) (b := b) hd r
  have hall : ∀ q ∈ sc.honest, pre s dflt t d a b R sc r q [s] = v := fun q hq => by
    rw [pre_root_stable (by omega) ha q hr0 hr]
    exact hv q hq
  have hCR := pre_childRel hrel hb hd hdn ha hr hI
  intro p hp q hq
  rw [abs_persist' (AlgorithmB.honest_compl_ncard hb) (by omega) hCR (by simp)
      (by simp [IsVertex]) (by simp) hall hp,
    abs_persist' (AlgorithmB.honest_compl_ncard hb) (by omega) hCR (by simp)
      (by simp [IsVertex]) (by simp) hall hq]

/-- In phase A, if the root is common at a shift, the correct processors agree on the root
after it. -/
theorem rootAgree_of_common_A (hb : sc.byz.ncard ≤ t) (hn : 4 * t < 4 * Fintype.card P)
    {r : ℕ} (hr : r < a) (hsh : r + 1 = a ∨ lvl d a b r + 1 = d)
    (hc : Common' sc.honest t (lvl d a b r + 1) (pre s dflt t d a b R sc r) [s]) :
    RootAgree s dflt t d a b R sc (r + 1) := by
  obtain ⟨p₀, hp₀⟩ := ShiftingGears.AlgorithmA.exists_honest hb (by omega)
  refine ⟨(red' t (lvl d a b r + 1) (pre s dflt t d a b R sc r) p₀ [s]).getD dflt,
    fun p hp => ?_⟩
  rw [tree_A_shift hr hsh]
  simp only [ite_true]
  have := hc p hp p₀ hp₀
  simp only [red', List.length_singleton] at this ⊢
  rw [this]

theorem block_bad_A (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (hn3 : 3 * t < Fintype.card P) (ha : 0 < a) {r : ℕ}
    (hr : r < a)
    (hI : Inv s dflt t d a b R sc r)
    (hnc : ¬ Common' sc.honest t (lvl d a b r + 1) (pre s dflt t d a b R sc r) [s]) :
    ∃ l : List P, IsVertex s l ∧ l.length = lvl d a b r + 1 ∧ (∀ a ∈ l, a ∈ sc.byz) ∧
      (∀ i (hi : i < l.length), 1 ≤ i →
        ∃ p, p ∉ sc.byz ∧ l[i] ∉ (st s dflt t d a b R sc (r + 1 - lvl d a b r) p).faulty) ∧
      ((r + 1 = a ∨ lvl d a b r + 1 = d) → ∀ i (hi : i < l.length), 1 ≤ i → i + 2 < l.length →
        ∀ p, p ∉ sc.byz → l[i] ∈ (st s dflt t d a b R sc (r + 1) p).faulty) := by
  classical
  have hH := honest_compl_ncard hb
  have hlev := lvl_lt (a := a) (b := b) hd r
  have hn' : lvl d a b r + 1 + 2 * t ≤ Fintype.card P := by omega
  have hCR := pre_childRel hrel hb hd hdn ha (by omega) hI
  have hroot : IsVertex s [s] := by simp [IsVertex]
  have hnF : ¬ Frontier' s sc.honest t (lvl d a b r + 1) (pre s dflt t d a b R sc r) [s] :=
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
      ¬ Common' sc.honest t (lvl d a b r + 1) (pre s dflt t d a b R sc r) (l.take i ++ [l[i]]) := by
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
        (fun q hq => pre_root hrel hb hd hdn ha (by omega) hI hs hq) hp,
      abs_persist' hH hn' hCR (by simp) hroot (by simp)
        (fun q hq => pre_root hrel hb hd hdn ha (by omega) hI hs hq) hq]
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
    have hmask : ∀ q ∈ sc.honest, pre s dflt t d a b R sc r q (l.take i ++ [l[i]]) = dflt :=
      fun q hq => pre_masked (by omega) ha q r (by omega) _ _ (hlv.take_append hi) (by omega) (by omega)
        (hdet q hq)
    rw [abs_persist' hH hn' hCR (hγne i hi) (hlv.take_append hi) (by omega) hmask hp,
      abs_persist' hH hn' hCR (hγne i hi) (hlv.take_append hi) (by omega) hmask hp']
  · -- at a shift, the labels are discovered, by Corollary 3
    intro hsh i hi h1 hi2 q hq
    have hli := hlen i hi
    by_contra hnot
    apply hpre i hi
    rw [faulty_A_shift hr hsh, Finset.mem_union, not_or] at hnot
    obtain ⟨hnot1, hnot2⟩ := hnot
    have hnot1' := hnot1
    rw [newFaulty, Finset.mem_union, not_or] at hnot1'
    have hqL : ∀ e ∈ (st s dflt t d a b R sc r q).faulty, e ∉ sc.honest :=
      fun e he heH => heH (hI.1 q hq e he)
    have hqL₂ : ∀ e ∈ newFaulty s dflt t d a b R sc r q, e ∉ sc.honest :=
      fun e he heH => heH (newFaulty_byz hrel hb hd hdn ha (by omega) hI hq e he)
    have hγv := hlv.take_append hi
    have hns : ¬ Suspicious t (st s dflt t d a b R sc r q).faulty
        (fill s dflt q (lvl d a b r + 1) (st s dflt t d a b R sc r q)
          (some (inbox s dflt t d a b R sc r q)) (st s dflt t d a b R sc r q).faulty)
        (l.take i ++ [l[i]]) := by
      intro hsus
      apply hnot1'.2
      simp only [discovered, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnot1'.1, l.take i, hγv, by omega, hsus⟩
    have hnsc : ∀ c ∈ children (l.take i ++ [l[i]]), c ∉ sc.honest →
        c ∉ newFaulty s dflt t d a b R sc r q →
        ¬ Suspicious t (st s dflt t d a b R sc r q).faulty
          (fill s dflt q (lvl d a b r + 1) (st s dflt t d a b R sc r q)
            (some (inbox s dflt t d a b R sc r q)) (st s dflt t d a b R sc r q).faulty)
          (l.take i ++ [l[i]] ++ [c]) := by
      intro c hc _ hcL hsus
      apply hcL
      rw [newFaulty, Finset.mem_union, discovered, Finset.mem_filter]
      refine Or.inr ⟨Finset.mem_univ _, fun h' => hcL (Finset.mem_union_left _ h'), _,
        hγv.append (Finset.mem_filter.1 hc).2, by simp; omega, hsus⟩
    have hred : ¬ Suspicious t (newFaulty s dflt t d a b R sc r q)
        (red' t (lvl d a b r + 1) (pre s dflt t d a b R sc r) q) (l.take i ++ [l[i]]) := by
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
        (fun h' => hcH (newFaulty_byz hrel hb hd hdn ha (by omega) hI hq c h')))
      hns hnsc hred
    intro p hp p' hp'
    rw [hv p hp, hv p' hp']

/-- **The end of phase A.** With `a = 3 + x (d - 1) + y` and `y < d - 3`: either the correct
processors agree on the root, or at least `x (d - 3) + y` processors other than the source are
detected. Each of the `x` full blocks without agreement detects `d - 3` new faults, and the last,
shorter block, ended by a shift, detects `y`. -/
theorem phaseA (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 4 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (hn3 : 3 * t < Fintype.card P) {x y : ℕ}
    (hy : y + 4 ≤ d) (ha : a = 3 + x * (d - 1) + y) (hI : ∀ r, Inv s dflt t d a b R sc r) :
    RootAgree s dflt t d a b R sc a ∨
      x * (d - 3) + y ≤ ((detected s dflt t d a b R sc a).erase s).card := by
  classical
  have ha0 : 0 < a := by omega
  by_cases hfin : RootAgree s dflt t d a b R sc a
  · exact Or.inl hfin
  right
  have hmul : ∀ k, (k + 1) * (d - 1) = k * (d - 1) + (d - 1) := fun k => Nat.succ_mul k (d - 1)
  have hrk_lt : ∀ k, k < x → 1 + k * (d - 1) + (d - 2) < a := fun k hk => by
    have := Nat.mul_le_mul_right (d - 1) (show k + 1 ≤ x by omega)
    rw [hmul] at this
    omega
  -- the last round of full block `k` is round `1 + k (d - 1) + (d - 2) + 1`, a shift
  have hrk_h : ∀ k, k < x → lvl d a b (1 + k * (d - 1) + (d - 2)) = d - 1 := fun k hk => by
    rw [lvl_A (hrk_lt k hk), AlgorithmB.height_block (by omega) k le_rfl]; omega
  have hrk_end : ∀ k, 1 + k * (d - 1) + (d - 2) + 1 = 1 + (k + 1) * (d - 1) := fun k => by
    rw [hmul]; omega
  have hrk_start : ∀ k, k < x →
      1 + k * (d - 1) + (d - 2) + 1 - lvl d a b (1 + k * (d - 1) + (d - 2)) =
        1 + k * (d - 1) := fun k hk => by rw [hrk_h k hk]; omega
  -- the last round of phase A is round `rf + 1`, in block `x`
  set rf := 1 + x * (d - 1) + (y + 1) with hrf
  have hrf_a : rf + 1 = a := by omega
  have hrf_h : lvl d a b rf = y + 2 := by
    rw [lvl_A (by omega), AlgorithmB.height_block (by omega) x (by omega)]
  have hrf_start : rf + 1 - lvl d a b rf = 1 + x * (d - 1) := by rw [hrf_h]; omega
  have hnc : ¬ Common' sc.honest t (lvl d a b rf + 1) (pre s dflt t d a b R sc rf) [s] :=
    fun hc => hfin (by
      have := rootAgree_of_common_A (dflt := dflt) hb (by omega) (show rf < a by omega)
        (Or.inl hrf_a) hc
      rwa [hrf_a] at this)
  -- (1) the correct processors never agree on the root of a block
  have hnoA : ∀ k, k ≤ x → ¬ RootAgree s dflt t d a b R sc (1 + k * (d - 1)) := by
    intro k hk hA
    have hfwd : ∀ j, k + j ≤ x → RootAgree s dflt t d a b R sc (1 + (k + j) * (d - 1)) := by
      intro j
      induction j with
      | zero => intro _; simpa using hA
      | succ j ih =>
        intro hj
        have hA' := ih (by omega)
        have hlt := hrk_lt (k + j) (by omega)
        have hc := common_of_rootAgree_A hrel hb (by omega) hdn ha0
          (r := 1 + (k + j) * (d - 1) + (d - 2)) (by omega) (by omega) (hI _)
          (by rwa [hrk_start _ (by omega)])
        have h1 := rootAgree_of_common_A (dflt := dflt) hb (by omega) hlt
          (Or.inr (by rw [hrk_h _ (by omega)]; omega)) hc
        rw [hrk_end] at h1
        rwa [show k + (j + 1) = k + j + 1 by omega]
    have hAx := hfwd (x - k) (by omega)
    rw [show k + (x - k) = x by omega] at hAx
    exact hnc (common_of_rootAgree_A hrel hb (by omega) hdn ha0 (r := rf) (by omega) (by omega)
      (hI _) (by rwa [hrf_start]))
  -- (2) each full block detects `d - 3` new faults other than the source
  have hcount : ∀ k, k ≤ x →
      k * (d - 3) ≤ ((detected s dflt t d a b R sc (1 + k * (d - 1))).erase s).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have hrlt := hrk_lt k (by omega)
      have hnc_k : ¬ Common' sc.honest t (lvl d a b (1 + k * (d - 1) + (d - 2)) + 1)
          (pre s dflt t d a b R sc (1 + k * (d - 1) + (d - 2))) [s] := fun hc =>
        hnoA (k + 1) hk (by
          have := rootAgree_of_common_A (dflt := dflt) hb (by omega) hrlt
            (Or.inr (by rw [hrk_h k (by omega)]; omega)) hc
          rwa [hrk_end] at this)
      obtain ⟨l, hlv, hll, -, hnew, hdet⟩ :=
        block_bad_A hrel hb (by omega) hdn hn3 ha0 hrlt (hI _) hnc_k
      have hdet := hdet (Or.inr (by rw [hrk_h k (by omega)]; omega))
      rw [hrk_h k (by omega)] at hll
      obtain ⟨hsl, hnd⟩ := AlgorithmB.path_drop hlv (by omega)
      set A' := ((l.drop 1).take (d - 3)).toFinset with hA'
      have hA'card : A'.card = d - 3 := by
        rw [hA', List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _))]
        simp
        omega
      have hdec : ∀ e ∈ A', ∃ i, ∃ hi : i < l.length, 1 ≤ i ∧ i + 2 < l.length ∧ l[i] = e := by
        intro e he
        rw [hA', List.mem_toFinset, List.mem_take_iff_getElem] at he
        obtain ⟨j, hj, rfl⟩ := he
        simp only [List.length_drop, List.getElem_drop] at hj ⊢
        exact ⟨1 + j, by omega, by omega, by omega, rfl⟩
      have hsub : A' ⊆ (detected s dflt t d a b R sc (1 + (k + 1) * (d - 1))).erase s := by
        intro e he
        rw [Finset.mem_erase]
        refine ⟨fun h => hsl (h ▸ List.mem_of_mem_take (List.mem_toFinset.1 he)), ?_⟩
        obtain ⟨i, hi, h1, hi2, rfl⟩ := hdec e he
        simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and]
        intro p hp
        rw [← hrk_end]
        exact hdet i hi h1 hi2 p hp
      have hdisj : Disjoint A' ((detected s dflt t d a b R sc (1 + k * (d - 1))).erase s) := by
        rw [Finset.disjoint_left]
        intro e he heD
        obtain ⟨i, hi, h1, -, rfl⟩ := hdec e he
        obtain ⟨p, hp, hnot⟩ := hnew i hi h1
        rw [hrk_start k (by omega)] at hnot
        simp only [detected, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and] at heD
        exact hnot (heD.2 p hp)
      have hmono : (detected s dflt t d a b R sc (1 + k * (d - 1))).erase s ⊆
          (detected s dflt t d a b R sc (1 + (k + 1) * (d - 1))).erase s :=
        Finset.erase_subset_erase _ (detected_mono (by rw [hmul]; omega))
      have := Finset.card_le_card (Finset.union_subset hsub hmono)
      rw [Finset.card_union_of_disjoint hdisj] at this
      rw [Nat.succ_mul]
      omega
  -- (3) the last block, ended by the shift at the end of phase A, detects `y` more
  obtain ⟨l, hlv, hll, -, hnew, hdet⟩ :=
    block_bad_A hrel hb (by omega) hdn hn3 ha0 (show rf < a by omega) (hI _) hnc
  have hdet := hdet (Or.inl hrf_a)
  rw [hrf_h] at hll
  obtain ⟨hsl, hnd⟩ := AlgorithmB.path_drop hlv (by omega)
  set A' := ((l.drop 1).take y).toFinset with hA'
  have hA'card : A'.card = y := by
    rw [hA', List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _))]
    simp
    omega
  have hdec : ∀ e ∈ A', ∃ i, ∃ hi : i < l.length, 1 ≤ i ∧ i + 2 < l.length ∧ l[i] = e := by
    intro e he
    rw [hA', List.mem_toFinset, List.mem_take_iff_getElem] at he
    obtain ⟨j, hj, rfl⟩ := he
    simp only [List.length_drop, List.getElem_drop] at hj ⊢
    exact ⟨1 + j, by omega, by omega, by omega, rfl⟩
  have hsub : A' ⊆ (detected s dflt t d a b R sc a).erase s := by
    intro e he
    rw [Finset.mem_erase]
    refine ⟨fun h => hsl (h ▸ List.mem_of_mem_take (List.mem_toFinset.1 he)), ?_⟩
    obtain ⟨i, hi, h1, hi2, rfl⟩ := hdec e he
    simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp
    have := hdet i hi h1 hi2 p hp
    rwa [hrf_a] at this
  have hdisj : Disjoint A' ((detected s dflt t d a b R sc (1 + x * (d - 1))).erase s) := by
    rw [Finset.disjoint_left]
    intro e he heD
    obtain ⟨i, hi, h1, -, rfl⟩ := hdec e he
    obtain ⟨p, hp, hnot⟩ := hnew i hi h1
    rw [hrf_start] at hnot
    simp only [detected, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and] at heD
    exact hnot (heD.2 p hp)
  have hmono : (detected s dflt t d a b R sc (1 + x * (d - 1))).erase s ⊆
      (detected s dflt t d a b R sc a).erase s :=
    Finset.erase_subset_erase _ (detected_mono (by omega))
  have := Finset.card_le_card (Finset.union_subset hsub hmono)
  rw [Finset.card_union_of_disjoint hdisj] at this
  have := hcount x le_rfl
  omega

end PhaseA

/-! ## Phase B -/

section HiddenGen

open ShiftingGears.AlgorithmB (red ChildRel Suspicious card_add_card_le abs_correctness)

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {H : Set P} {t h : ℕ}
  {T : P → List P → V}

/-- **Corollary 1 of the Hidden Fault Lemma, counting the discovered processors.** As B's
`abs_hidden`, but the test of the Fault Discovery Rule bounds the deviating children by
`t - |L|`, so `4 t < n + |γ| + 2 |L|` is enough. -/
theorem abs_hidden_gen (hH : Hᶜ.ncard ≤ t) (hn : (h - 1) + 2 * t < Fintype.card P)
    (hCR : ChildRel s H h T) {γ : List P}
    (hγ : γ ≠ []) (hv : IsVertex s γ) (hlt : γ.length < h) (hfaulty : ∀ e ∈ γ, e ∉ H)
    {q : P} (hq : q ∈ H) {L : Finset P} (hL : ∀ e ∈ L, e ∉ H)
    (hn4 : 4 * t < Fintype.card P + γ.length + 2 * L.card) {T' : List P → V}
    (hT' : ∀ c ∈ children γ, c ∈ H → T' (γ ++ [c]) = T q (γ ++ [c]))
    (hns : ¬ Suspicious t L T' γ) : ∃ v, ∀ p ∈ H, red dflt h T p γ = v := by
  classical
  simp only [Suspicious, not_or, not_exists, _root_.not_forall_not, not_and, not_lt] at hns
  obtain ⟨⟨v, hmaj⟩, hcount⟩ := hns
  have hcount := hcount v hmaj
  refine ⟨v, fun p hp => ?_⟩
  set C := children γ with hCdef
  set A := C.filter fun c => c ∈ H ∧ T' (γ ++ [c]) = v with hA
  have hAred : ∀ c ∈ A, red dflt h T p (γ ++ [c]) = v := by
    intro c hc
    rw [hA, Finset.mem_filter] at hc
    have hcn : c ∉ γ := (Finset.mem_filter.1 hc.1).2
    rw [abs_correctness hH hn hCR hp hc.2.1 hγ (hv.append hcn) (by simp; omega),
      ← hCR q hq c hc.2.1 γ hγ (hv.append hcn) (by simp; omega), ← hT' c hc.1 hc.2.1, hc.2.2]
  have hCcard : C.card = Fintype.card P - γ.length := card_children hv.2
  have hsplit1 := Finset.card_filter_add_card_filter_not (s := C) (· ∈ H)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := C.filter (· ∈ H)) (fun c => T' (γ ++ [c]) = v)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hA' : (C.filter fun c => c ∈ H ∧ T' (γ ++ [c]) = v) = A := rfl
  rw [hA'] at hsplit2
  have hbad : (C.filter (· ∉ H)).card + γ.length ≤ t := by
    have := card_add_card_le hH (L := γ.toFinset) (X := C.filter (· ∉ H))
      (fun e he => hfaulty e (List.mem_toFinset.1 he))
      (by
        intro e he
        rw [Finset.mem_filter] at he
        exact ⟨he.2, fun h' => (Finset.mem_filter.1 he.1).2 (List.mem_toFinset.1 h')⟩)
    rwa [List.toFinset_card_of_nodup hv.2] at this
  have hother : (C.filter fun c => c ∈ H ∧ ¬ T' (γ ++ [c]) = v).card ≤ t - L.card := by
    refine le_trans (Finset.card_le_card ?_) hcount
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, fun hcL => hL c hcL hc.2.1, hc.2.2⟩
  have hγC : γ.length ≤ Fintype.card P := by
    have := hv.2.length_le_card
    omega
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

end HiddenGen

section PhaseB

open ShiftingGears.AlgorithmB (red AbsCommon AbsFrontier abs_persist abs_correctness abs_frontier
  fill discovered Suspicious fill_congr honest_compl_ncard)

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d a b R : ℕ}
  {sc : Scenario P V (Msg P V)}

/-- In the phases A and B, agreement on the root at the start of a block makes the root common
(for the reduction of Algorithm B) at every later round of the block. -/
theorem common_of_rootAgree_B (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (ha : 0 < a) {r : ℕ} (hr0 : 0 < r) (hr : r < a + b)
    (hI : Inv s dflt t d a b R sc r) (hA : RootAgree s dflt t d a b R sc (r + 1 - lvl d a b r)) :
    AbsCommon dflt sc.honest (lvl d a b r + 1) (pre s dflt t d a b R sc r) [s] := by
  obtain ⟨v, hv⟩ := hA
  have hlev := lvl_lt (a := a) (b := b) hd r
  have hall : ∀ q ∈ sc.honest, pre s dflt t d a b R sc r q [s] = v := fun q hq => by
    rw [pre_root_stable (by omega) ha q hr0 hr]
    exact hv q hq
  have hCR := pre_childRel hrel hb hd hdn ha hr hI
  intro p hp q hq
  rw [abs_persist (honest_compl_ncard hb) (by omega) hCR (by simp) (by simp [IsVertex]) (by simp)
      hall hp,
    abs_persist (honest_compl_ncard hb) (by omega) hCR (by simp) (by simp [IsVertex]) (by simp)
      hall hq]

/-- In phase B, if the root is common at a shift, the correct processors agree on the root
after it. -/
theorem rootAgree_of_common_B (hb : sc.byz.ncard ≤ t) (hn : t < Fintype.card P) {r : ℕ}
    (har : a ≤ r) (hr : r < a + b) (hsh : lvl d a b r + 1 = d)
    (hc : AbsCommon dflt sc.honest (lvl d a b r + 1) (pre s dflt t d a b R sc r) [s]) :
    RootAgree s dflt t d a b R sc (r + 1) := by
  obtain ⟨p₀, hp₀⟩ := ShiftingGears.AlgorithmA.exists_honest hb hn
  refine ⟨red dflt (lvl d a b r + 1) (pre s dflt t d a b R sc r) p₀ [s], fun p hp => ?_⟩
  rw [tree_B har hr, ite_eq_left hsh]
  simp only [ite_true]
  have := hc p hp p₀ hp₀
  simpa [red] using this

/-- **A bad block of phase B.** If the root is not common, there is a path of faulty labels,
none of them detected at the start of the block, whose internal labels are discovered in this
round. The Hidden Fault Lemma holds since enough faults were detected: `4 t ≤ n + 2 |L|`. -/
theorem block_bad_B (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 3 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) (ha : 0 < a) {r : ℕ} (har : a ≤ r) (hr : r < a + b)
    (hI : Inv s dflt t d a b R sc r)
    (hk : ∀ q, q ∉ sc.byz → 4 * t ≤ Fintype.card P + 2 * (st s dflt t d a b R sc r q).faulty.card)
    (hnc : ¬ AbsCommon dflt sc.honest (lvl d a b r + 1) (pre s dflt t d a b R sc r) [s]) :
    ∃ l : List P, IsVertex s l ∧ l.length = lvl d a b r + 1 ∧ (∀ x ∈ l, x ∈ sc.byz) ∧
      (∀ i (hi : i < l.length), 1 ≤ i →
        ∃ p, p ∉ sc.byz ∧ l[i] ∉ (st s dflt t d a b R sc (r + 1 - lvl d a b r) p).faulty) ∧
      (∀ i (hi : i < l.length), 1 ≤ i → i + 1 < l.length →
        ∀ p, p ∉ sc.byz → l[i] ∈ (st s dflt t d a b R sc (r + 1) p).faulty) := by
  classical
  have hH := honest_compl_ncard hb
  have hlev := lvl_lt (a := a) (b := b) hd r
  have hn' : (lvl d a b r + 1 - 1) + 2 * t < Fintype.card P := by omega
  have hCR := pre_childRel hrel hb hd hdn ha hr hI
  have hroot : IsVertex s [s] := by simp [IsVertex]
  have hnF : ¬ AbsFrontier s dflt sc.honest (lvl d a b r + 1) (pre s dflt t d a b R sc r) [s] :=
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
  have hpre : ∀ i (hi : i < l.length), ¬ AbsCommon dflt sc.honest (lvl d a b r + 1)
      (pre s dflt t d a b R sc r) (l.take i ++ [l[i]]) := by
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
        (fun q hq => pre_root hrel hb hd hdn ha hr hI hs hq) hp,
      abs_persist hH hn' hCR (by simp) hroot (by simp)
        (fun q hq => pre_root hrel hb hd hdn ha hr hI hs hq) hq]
  -- the other labels are faulty
  have hl_byz : ∀ i (hi : i < l.length), 1 ≤ i → l[i] ∈ sc.byz := by
    intro i hi h1
    have hli := hlen i hi
    by_contra hq
    apply hpre i hi
    intro p hp p' hp'
    rw [abs_correctness hH hn' hCR hp hq (hne i h1 hi) (hlv.take_append hi) (by omega),
      abs_correctness hH hn' hCR hp' hq (hne i h1 hi) (hlv.take_append hi) (by omega)]
  have hall : ∀ x ∈ l, x ∈ sc.byz := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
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
    have hmask : ∀ q ∈ sc.honest, pre s dflt t d a b R sc r q (l.take i ++ [l[i]]) = dflt :=
      fun q hq => pre_masked (by omega) ha q r hr _ _ (hlv.take_append hi) (by omega)
        (by omega) (hdet q hq)
    rw [abs_persist hH hn' hCR (hγne i hi) (hlv.take_append hi) (by omega) hmask hp,
      abs_persist hH hn' hCR (hγne i hi) (hlv.take_append hi) (by omega) hmask hp']
  · -- every internal label is discovered by every correct processor, by Corollary 1
    intro i hi h1 hi2 q hq
    have hli := hlen i hi
    rw [faulty_B har hr]
    by_contra hnot
    apply hpre i hi
    rw [newFaulty, Finset.mem_union, not_or] at hnot
    have hns : ¬ Suspicious t (st s dflt t d a b R sc r q).faulty
        (fill s dflt q (lvl d a b r + 1) (st s dflt t d a b R sc r q)
          (some (inbox s dflt t d a b R sc r q)) (st s dflt t d a b R sc r q).faulty)
        (l.take i ++ [l[i]]) := by
      intro hsus
      apply hnot.2
      simp only [discovered, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnot.1, l.take i, hlv.take_append hi, by omega, hsus⟩
    have hkq := hk q hq
    obtain ⟨v, hv⟩ := abs_hidden_gen (dflt := dflt) hH hn' hCR (hγne i hi) (hlv.take_append hi)
      (by omega)
      (fun x hx hxH => hxH (hall x (by
        rw [List.take_append_getElem hi] at hx
        exact List.mem_of_mem_take hx)))
      (q := q) hq (L := (st s dflt t d a b R sc r q).faulty)
      (fun x hx hxH => hxH (hI.1 q hq x hx)) (by omega)
      (fun c _ hcH => fill_congr (fun h' => hcH (hI.1 q hq c h'))
        (fun h' => hcH (newFaulty_byz hrel hb hd hdn ha hr hI hq c h')))
      hns
    intro p hp p' hp'
    rw [hv p hp, hv p' hp']

/-- **The end of phase B.** With `b = p (d - 1)`, starting from the end of phase A: either the
correct processors agree on the root, or each of the `p` blocks detects `d - 2` new faults
other than the source. -/
theorem phaseB (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hd : 4 ≤ d)
    (hdn : d + 2 * t ≤ Fintype.card P) {k p : ℕ} (ha : 0 < a) (hbp : b = p * (d - 1))
    (hI : ∀ r, Inv s dflt t d a b R sc r) (hkB : 4 * t ≤ Fintype.card P + 2 * k)
    (hA : RootAgree s dflt t d a b R sc a ∨
      k ≤ ((detected s dflt t d a b R sc a).erase s).card) :
    RootAgree s dflt t d a b R sc (a + b) ∨
      k + p * (d - 2) ≤ ((detected s dflt t d a b R sc (a + b)).erase s).card := by
  classical
  by_cases hfin : RootAgree s dflt t d a b R sc (a + b)
  · exact Or.inl hfin
  right
  have hmul : ∀ j, (j + 1) * (d - 1) = j * (d - 1) + (d - 1) := fun j => Nat.succ_mul j (d - 1)
  have hrj_lt : ∀ j, j < p → a + j * (d - 1) + (d - 2) < a + b := fun j hj => by
    have := Nat.mul_le_mul_right (d - 1) (show j + 1 ≤ p by omega)
    rw [hmul] at this
    omega
  have hrj_h : ∀ j, j < p → lvl d a b (a + j * (d - 1) + (d - 2)) = d - 1 := fun j hj => by
    rw [lvl_B (by omega) (hrj_lt j hj),
      show a + j * (d - 1) + (d - 2) - a + 1 = 1 + j * (d - 1) + (d - 2) by omega,
      AlgorithmB.height_block (by omega) j le_rfl]
    omega
  have hrj_end : ∀ j, a + j * (d - 1) + (d - 2) + 1 = a + (j + 1) * (d - 1) := fun j => by
    rw [hmul]; omega
  have hrj_start : ∀ j, j < p →
      a + j * (d - 1) + (d - 2) + 1 - lvl d a b (a + j * (d - 1) + (d - 2)) =
        a + j * (d - 1) := fun j hj => by rw [hrj_h j hj]; omega
  have hab : a + p * (d - 1) = a + b := by rw [hbp]
  -- (1) the correct processors never agree on the root of a block
  have hnoA : ∀ j, j ≤ p → ¬ RootAgree s dflt t d a b R sc (a + j * (d - 1)) := by
    intro j hj hA
    have hfwd : ∀ i, j + i ≤ p → RootAgree s dflt t d a b R sc (a + (j + i) * (d - 1)) := by
      intro i
      induction i with
      | zero => intro _; simpa using hA
      | succ i ih =>
        intro hi
        have hA' := ih (by omega)
        have hlt := hrj_lt (j + i) (by omega)
        have hc := common_of_rootAgree_B hrel hb (by omega) hdn ha
          (r := a + (j + i) * (d - 1) + (d - 2)) (by omega) hlt (hI _)
          (by rwa [hrj_start _ (by omega)])
        have h1 := rootAgree_of_common_B (dflt := dflt) hb (by omega) (by omega) hlt
          (by rw [hrj_h _ (by omega)]; omega) hc
        rw [hrj_end] at h1
        rwa [show j + (i + 1) = j + i + 1 by omega]
    have hAp := hfwd (p - j) (by omega)
    rw [show j + (p - j) = p by omega, hab] at hAp
    exact hfin hAp
  have hk0 : k ≤ ((detected s dflt t d a b R sc a).erase s).card :=
    hA.resolve_left (by simpa using hnoA 0 (Nat.zero_le _))
  -- (2) each block detects `d - 2` new faults other than the source
  have hcount : ∀ j, j ≤ p →
      k + j * (d - 2) ≤ ((detected s dflt t d a b R sc (a + j * (d - 1))).erase s).card := by
    intro j
    induction j with
    | zero => intro _; simpa using hk0
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hrlt := hrj_lt j (by omega)
      have hnc_j : ¬ AbsCommon dflt sc.honest (lvl d a b (a + j * (d - 1) + (d - 2)) + 1)
          (pre s dflt t d a b R sc (a + j * (d - 1) + (d - 2))) [s] := fun hc =>
        hnoA (j + 1) hj (by
          have := rootAgree_of_common_B (dflt := dflt) hb (by omega) (by omega) hrlt
            (by rw [hrj_h j (by omega)]; omega) hc
          rwa [hrj_end] at this)
      have hkq : ∀ q, q ∉ sc.byz → 4 * t ≤ Fintype.card P +
          2 * (st s dflt t d a b R sc (a + j * (d - 1) + (d - 2)) q).faulty.card := by
        intro q hq
        have hsub : (detected s dflt t d a b R sc a).erase s ⊆
            (st s dflt t d a b R sc (a + j * (d - 1) + (d - 2)) q).faulty := by
          intro e he
          have he := (Finset.mem_erase.1 he).2
          simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact faulty_mono (by omega) q (he q hq)
        have := Finset.card_le_card hsub
        omega
      obtain ⟨l, hlv, hll, -, hnew, hdet⟩ :=
        block_bad_B hrel hb (by omega) hdn ha (by omega) hrlt (hI _) hkq hnc_j
      rw [hrj_h j (by omega)] at hll
      obtain ⟨hsl, hnd⟩ := AlgorithmB.path_drop hlv (by omega)
      set A' := ((l.drop 1).take (d - 2)).toFinset with hA'
      have hA'card : A'.card = d - 2 := by
        rw [hA', List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _))]
        simp
        omega
      have hdec : ∀ e ∈ A', ∃ i, ∃ hi : i < l.length, 1 ≤ i ∧ i + 1 < l.length ∧ l[i] = e := by
        intro e he
        rw [hA', List.mem_toFinset, List.mem_take_iff_getElem] at he
        obtain ⟨i, hi, rfl⟩ := he
        simp only [List.length_drop, List.getElem_drop] at hi ⊢
        exact ⟨1 + i, by omega, by omega, by omega, rfl⟩
      have hsub : A' ⊆ (detected s dflt t d a b R sc (a + (j + 1) * (d - 1))).erase s := by
        intro e he
        rw [Finset.mem_erase]
        refine ⟨fun h => hsl (h ▸ List.mem_of_mem_take (List.mem_toFinset.1 he)), ?_⟩
        obtain ⟨i, hi, h1, hi2, rfl⟩ := hdec e he
        simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and]
        intro q hq
        have := hdet i hi h1 hi2 q hq
        rwa [hrj_end] at this
      have hdisj : Disjoint A' ((detected s dflt t d a b R sc (a + j * (d - 1))).erase s) := by
        rw [Finset.disjoint_left]
        intro e he heD
        obtain ⟨i, hi, h1, -, rfl⟩ := hdec e he
        obtain ⟨q, hq, hnot⟩ := hnew i hi h1
        rw [hrj_start j (by omega)] at hnot
        simp only [detected, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and] at heD
        exact hnot (heD.2 q hq)
      have hmono : (detected s dflt t d a b R sc (a + j * (d - 1))).erase s ⊆
          (detected s dflt t d a b R sc (a + (j + 1) * (d - 1))).erase s :=
        Finset.erase_subset_erase _ (detected_mono (by rw [hmul]; omega))
      have := Finset.card_le_card (Finset.union_subset hsub hmono)
      rw [Finset.card_union_of_disjoint hdisj] at this
      rw [Nat.succ_mul]
      omega
  have := hcount p le_rfl
  rwa [hab] at this

end PhaseB

/-! ## Phase C -/

section PhaseC

open ShiftingGears.AlgorithmC (SuspiciousC discoveredC card_filter_byz card_honest
  card_biUnion_le_mul majority_of_card)

variable [Fintype P] [DecidableEq P] {s : P} {dflt : V} {t d a b R : ℕ}
  {sc : Scenario P V (Msg P V)}

/-- **Weak agreement** on `v` after round `r` of phase C: a set `S` of more than `n / 2` correct
processors such that every correct processor holds `v` at the vertex `[s, q]` of every
`q ∈ S`. -/
def Weak (s : P) (dflt : V) (t d a b R : ℕ) (sc : Scenario P V (Msg P V)) (r : ℕ) (v : V) :
    Prop :=
  ∃ S : Finset P, (∀ q ∈ S, q ∉ sc.byz) ∧ Fintype.card P < 2 * S.card ∧
    ∀ p, p ∉ sc.byz → ∀ q ∈ S, (st s dflt t d a b R sc r p).tree [s, q] = v

/-- Agreement on the root at the end of phase B gives weak agreement after C's round 2. -/
theorem weak_first (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 2 * t < Fintype.card P)
    (hI : ∀ r, Inv s dflt t d a b R sc r) (hA : RootAgree s dflt t d a b R sc (a + b)) :
    ∃ v, Weak s dflt t d a b R sc (a + b + 1) v := by
  classical
  obtain ⟨v, hv⟩ := hA
  have hh := card_honest (B := sc.byz) hb
  refine ⟨v, Finset.univ.filter (· ∉ sc.byz), fun q hq => (Finset.mem_filter.1 hq).2,
    by omega, fun p hp q hq => ?_⟩
  have hq' : q ∉ sc.byz := (Finset.mem_filter.1 hq).2
  rw [col_first hrel hq' (fun h' => hq' ((hI _).1 p hp q h'))]
  exact hv q hq'

/-- Weak agreement persists through a round of phase C. -/
theorem weak_succ (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 2 * t < Fintype.card P)
    (hI : ∀ r, Inv s dflt t d a b R sc r) {r : ℕ} (hr : a + b + 1 ≤ r) {v : V}
    (hW : Weak s dflt t d a b R sc r v) : Weak s dflt t d a b R sc (r + 1) v := by
  classical
  obtain ⟨S, -, hS, hSv⟩ := hW
  have hh := card_honest (B := sc.byz) hb
  refine ⟨Finset.univ.filter (· ∉ sc.byz), fun q hq => (Finset.mem_filter.1 hq).2,
    by omega, fun p hp q hq => ?_⟩
  have hq' : q ∉ sc.byz := (Finset.mem_filter.1 hq).2
  rw [col_succ hrel hr hq' (fun h' => hq' ((hI (r + 1)).1 p hp q h'))]
  exact majority_of_card hS (fun x hx => hSv q hq' x hx) dflt

theorem weak_le (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) (hn : 2 * t < Fintype.card P)
    (hI : ∀ r, Inv s dflt t d a b R sc r) {r : ℕ} (hr : a + b + 1 ≤ r) {v : V}
    (hW : Weak s dflt t d a b R sc r v) : ∀ r', r ≤ r' → Weak s dflt t d a b R sc r' v := by
  intro r' hr'
  induction r', hr' using Nat.le_induction with
  | base => exact hW
  | succ r' hr' ih => exact weak_succ hrel hb hn hI (by omega) ih

/-- The detected processors are faulty. -/
theorem detected_byz (hb : sc.byz.ncard ≤ t) (hn : t < Fintype.card P)
    (hI : ∀ r, Inv s dflt t d a b R sc r) {r : ℕ} {e : P}
    (he : e ∈ detected s dflt t d a b R sc r) : e ∈ sc.byz := by
  classical
  obtain ⟨p₀, hp₀⟩ := ShiftingGears.AlgorithmA.exists_honest hb hn
  exact (hI r).1 p₀ hp₀ e ((Finset.mem_filter.1 he).2 p₀ hp₀)

/-- **No new detection.** If at least `m` processors are detected after round `r` of phase C
and round `r + 1` detects no new processor, there is weak agreement after round `r + 1`: at
most `(t - m)²` correct rows differ from the common row. -/
theorem weak_of_no_new (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t) {m : ℕ} (h2 : 2 * (t + (t - m) ^ 2) < Fintype.card P)
    (hI : ∀ r, Inv s dflt t d a b R sc r) {r : ℕ} (hr : a + b + 1 ≤ r)
    (hm : m ≤ (detected s dflt t d a b R sc r).card)
    (hno : detected s dflt t d a b R sc (r + 1) ⊆ detected s dflt t d a b R sc r) :
    ∃ w, Weak s dflt t d a b R sc (r + 1) w := by
  classical
  obtain ⟨p₀, hp₀⟩ := ShiftingGears.AlgorithmA.exists_honest hb (show t < Fintype.card P by omega)
  set D := detected s dflt t d a b R sc r with hD
  have hDbyz : ∀ x ∈ D, x ∈ sc.byz := fun x hx => detected_byz hb (by omega) hI hx
  -- the undetected faulty processors
  set U := Finset.univ.filter (fun x => x ∈ sc.byz ∧ x ∉ D) with hU
  -- each passes the test at `[s, x]` for some correct processor
  have hpass : ∀ x ∈ U, ∃ w : V,
      (Finset.univ.filter fun y => y ∉ sc.byz ∧
          (st s dflt t d a b R sc r y).tree [s, x] ≠ w).card + D.card ≤ t := by
    intro x hx
    have hxD : x ∉ detected s dflt t d a b R sc (r + 1) := fun h' =>
      (Finset.mem_filter.1 hx).2.2 (hno h')
    simp only [detected, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hxD
    obtain ⟨q, hq, hxq⟩ := hxD
    rw [faulty_C (by omega), newFaultyC, Finset.mem_union, not_or] at hxq
    obtain ⟨hxL, hxdis⟩ := hxq
    set L := (st s dflt t d a b R sc r q).faulty with hL
    have hns : ¬ SuspiciousC t L (AlgorithmC.fill s dflt q (lvl d a b r + 1)
        (st s dflt t d a b R sc r q) (some (inbox s dflt t d a b R sc r q)) L) ([s] ++ [x]) := by
      intro hsus
      apply hxdis
      simp only [discoveredC, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxL, [s], by simp [IsVertexC], by rw [lvl_C (by omega)]; simp, hsus⟩
    simp only [SuspiciousC, not_or, not_exists, _root_.not_forall_not, not_and, not_lt] at hns
    obtain ⟨⟨w, hmaj⟩, hcount⟩ := hns
    have hcount := hcount w hmaj
    refine ⟨w, ?_⟩
    have hsub : (Finset.univ.filter fun y => y ∉ sc.byz ∧
          (st s dflt t d a b R sc r y).tree [s, x] ≠ w) ⊆
        Finset.univ.filter fun c => c ∉ L ∧ AlgorithmC.fill s dflt q (lvl d a b r + 1)
          (st s dflt t d a b R sc r q) (some (inbox s dflt t d a b R sc r q)) L
            ([s] ++ [x] ++ [c]) ≠ w := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hyL : y ∉ L := fun h' => hy.1 ((hI r).1 q hq y h')
      exact ⟨hyL, fun h' => hy.2 ((fill_honestC hrel (by omega) hy.1 (α := [s, x])
        (by simp [IsVertexC]) (by rw [lvl_C (by omega)]; simp) hyL).symm.trans h')⟩
    have hDL : D ⊆ L := fun e he => (Finset.mem_filter.1 he).2 q hq
    have hLt : L.card ≤ t := by
      have := card_filter_byz hb L
      rwa [Finset.filter_true_of_mem (fun e he => (hI r).1 q hq e he)] at this
    have := Finset.card_le_card hsub
    have := Finset.card_le_card hDL
    omega
  have : Nonempty V := ⟨dflt⟩
  choose! w hw using hpass
  -- the correct processors whose rows agree with the common row
  set G := Finset.univ.filter (fun y => y ∉ sc.byz ∧
    ∀ x ∈ U, (st s dflt t d a b R sc r y).tree [s, x] = w x) with hG
  set c : P → V := fun x =>
    if x ∈ U then w x else (st s dflt t d a b R sc r p₀).tree [s, x] with hc
  have hrow : ∀ y ∈ G, ∀ x, (st s dflt t d a b R sc r y).tree [s, x] = c x := by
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
  · -- counting: at most `(t - m)²` correct rows differ from the common row
    have hUD : U.card + D.card ≤ t := by
      have hdisj : Disjoint U D :=
        Finset.disjoint_left.2 fun x hx => (Finset.mem_filter.1 hx).2.2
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
      (st s dflt t d a b R sc r y).tree [s, x] ≠ w x with hDev
    have hcover : Finset.univ.filter (· ∉ sc.byz) ⊆ G ∪ U.biUnion Dev := by
      intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      by_cases hgood : ∀ x ∈ U, (st s dflt t d a b R sc r y).tree [s, x] = w x
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy', hgood⟩)
      · push Not at hgood
        obtain ⟨x, hxU, hxy⟩ := hgood
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hxU, ?_⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy', hxy⟩
    have hsum : (U.biUnion Dev).card ≤ (t - m) ^ 2 := by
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

/-- **All faults detected.** If every faulty processor is detected after round `r` of phase C,
the correct processors hold the same values at the vertices `[s, y]`. -/
theorem rows_eq (hrel : sc.Reliable) (hI : ∀ r, Inv s dflt t d a b R sc r) {r : ℕ}
    (hr : a + b + 1 ≤ r) (hall : ∀ x, x ∈ sc.byz → x ∈ detected s dflt t d a b R sc r)
    {p p' : P} (hp : p ∉ sc.byz) (hp' : p' ∉ sc.byz) (y : P) :
    (st s dflt t d a b R sc r p).tree [s, y] = (st s dflt t d a b R sc r p').tree [s, y] := by
  classical
  by_cases hy : y ∈ sc.byz
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hyD := Finset.mem_filter.1 (hall y hy)
    rw [col_masked (by omega) (hyD.2 p hp), col_masked (by omega) (hyD.2 p' hp')]
  · exact col_common hrel hr hy (fun h' => hy ((hI r).1 p hp y h'))
      (fun h' => hy ((hI r).1 p' hp' y h'))

/-- If at least `m` processors are detected after C's round 2 and every later round up to `R`
detects a new processor, with `t + 1 ≤ m + (R - (a + b))`, all faulty processors are detected
after round `R`. -/
theorem all_detected (hb : sc.byz.ncard ≤ t) (hn : t < Fintype.card P)
    (hI : ∀ r, Inv s dflt t d a b R sc r) {m : ℕ} (hR : a + b + 1 ≤ R)
    (hm : m ≤ (detected s dflt t d a b R sc (a + b + 1)).card)
    (hc : t + 1 ≤ m + (R - (a + b)))
    (hnew : ∀ r, a + b + 1 ≤ r → r + 1 ≤ R →
      ¬ detected s dflt t d a b R sc (r + 1) ⊆ detected s dflt t d a b R sc r) :
    ∀ x, x ∈ sc.byz → x ∈ detected s dflt t d a b R sc R := by
  classical
  have hcard : ∀ j, a + b + 1 + j ≤ R →
      m + j ≤ (detected s dflt t d a b R sc (a + b + 1 + j)).card := by
    intro j
    induction j with
    | zero => intro _; simpa using hm
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hss : detected s dflt t d a b R sc (a + b + 1 + j) ⊂
          detected s dflt t d a b R sc (a + b + 1 + (j + 1)) :=
        ⟨detected_mono (by omega), hnew (a + b + 1 + j) (by omega) (by omega)⟩
      have := Finset.card_lt_card hss
      omega
  have hDt : t ≤ (detected s dflt t d a b R sc R).card := by
    have := hcard (R - (a + b + 1)) (by omega)
    rw [show a + b + 1 + (R - (a + b + 1)) = R by omega] at this
    omega
  intro x hx
  by_contra hxD
  have hsub : insert x (detected s dflt t d a b R sc R) ⊆ Finset.univ.filter (· ∈ sc.byz) := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, detected_byz hb hn hI hy⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxD] at h1
  have := card_filter_byz hb (Finset.univ : Finset P)
  omega

end PhaseC

/-! ## Decisions -/

section Decide

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d a b R : ℕ)
  (sc : Scenario P V (Msg P V))

/-- Every party decides at the end of round `R`, and not before. -/
theorem status_eq (r : ℕ) (p : P) :
    status ⊤ (algH s dflt t d a b R) sc r p =
      if r = R then some (decision s dflt d a b R (st s dflt t d a b R sc r p).tree)
      else none := by
  simp only [status, algH_decide, length_hist]
  rfl

variable {s dflt t d a b R sc}

theorem decides_iff (p : P) (o : V) :
    Decides ⊤ (algH s dflt t d a b R) sc p o ↔
      decision s dflt d a b R (st s dflt t d a b R sc R p).tree = o := by
  rw [decides_iff_firstSome, firstSome_iff_of_ne R
    (fun r hr => by rw [status_eq, ite_eq_right hr]), status_eq, ite_eq_left rfl,
    Option.some.injEq]

/-- After phase B, the decision is the majority of the values at the vertices `[s, y]`. -/
theorem decision_eq (hR : a + b < R) (tr : List P → V) :
    decision s dflt d a b R tr = majority Finset.univ (fun y => tr [s, y]) dflt := by
  rw [decision, ite_eq_left hR, lvl_C hR]
  rfl

/-- Weak agreement at the decision round makes every correct processor decide its value. -/
theorem decide_of_weak (hR : a + b < R) {v : V} (hW : Weak s dflt t d a b R sc R v) {p : P}
    (hp : p ∉ sc.byz) : decision s dflt d a b R (st s dflt t d a b R sc R p).tree = v := by
  obtain ⟨S, -, hS, hSv⟩ := hW
  rw [decision_eq hR]
  exact AlgorithmC.majority_of_card hS (hSv p hp) dflt

end Decide

/-- **Main Theorem** (Section 4, with the phases of its proof sketch). Let `3 t < n` and
`4 ≤ d ≤ t - 2`. Phase A has `3 + x (d - 1) + y` rounds, with `y < d - 3`; phase B has `p`
blocks; phase C has `c ≥ 1` rounds. Let `k = x (d - 3) + y` and `m = k + p (d - 2)` be the
faults detected after phases A and B if no persistent value is reached. If `4 t ≤ n + 2 k` (the
Hidden Fault Lemma holds in phase B), `2 (t + (t - m)²) < n` (the counting of Algorithm C
holds in phase C) and `t + 1 ≤ m + c`, the hybrid solves Byzantine broadcast against at most
`t` Byzantine parties, and every honest party decides within `a + b + c` rounds. -/
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d x y p c : ℕ)
    (hn : 3 * t < Fintype.card P) (hd : 4 ≤ d) (hdt : d ≤ t - 2) (hy : y + 4 ≤ d)
    (hB : 4 * t ≤ Fintype.card P + 2 * (x * (d - 3) + y))
    (hC : 2 * (t + (t - detectedBound d x y p) ^ 2) < Fintype.card P)
    (hc : t + 1 ≤ detectedBound d x y p + c) (hc1 : 1 ≤ c) :
    Solves ⊤ (algH s dflt t d (roundsA' d x y) (roundsB' d p)
        (roundsA' d x y + roundsB' d p + c)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algH s dflt t d (roundsA' d x y) (roundsB' d p)
          (roundsA' d x y + roundsB' d p + c)) sc (roundsA' d x y + roundsB' d p + c) := by
  classical
  set a := roundsA' d x y with ha
  set b := roundsB' d p with hbdef
  set R := a + b + c with hR
  set m := detectedBound d x y p with hm
  have haeq : a = 3 + x * (d - 1) + y := rfl
  have hbeq : b = p * (d - 1) := rfl
  have hmeq : m = x * (d - 3) + y + p * (d - 2) := rfl
  have ha0 : 0 < a := by omega
  have hdn : d + 2 * t ≤ Fintype.card P := by omega
  have hRab : a + b < R := by omega
  refine ⟨fun sc hZ hrel => ?_, fun sc q _ => ⟨R, le_rfl, _, by
    rw [status_eq, ite_eq_left rfl]⟩⟩
  have hb : sc.byz.ncard ≤ t := by simpa using hZ
  have hn2 : 2 * t < Fintype.card P := by omega
  have hI := inv_all (s := s) (dflt := dflt) (a := a) (b := b) (R := R) hrel hb
    (by omega : 3 ≤ d) hdn ha0
  have hh := AlgorithmC.card_honest (B := sc.byz) hb
  -- validity: a correct source's input is in every correct row
  have hval : s ∉ sc.byz → ∀ q, q ∉ sc.byz →
      decision s dflt d a b R (st s dflt t d a b R sc R q).tree = sc.input s := by
    intro hs q hq
    exact decide_of_weak hRab ⟨Finset.univ.filter (· ∉ sc.byz),
      fun q hq => (Finset.mem_filter.1 hq).2, by omega,
      fun p hp y hy => (hI R).2.2.2 hs (by omega) p hp y (Finset.mem_filter.1 hy).2⟩ hq
  refine ⟨fun q _ => ⟨_, (decides_iff q _).2 rfl⟩, fun hs q hq => (decides_iff q _).2
    (hval hs q hq), fun q hq q' hq' v w hv hw => ?_⟩
  rw [decides_iff] at hv hw
  rw [← hv, ← hw]
  have hdec : ∀ r, a + b + 1 ≤ r → r ≤ R → ∀ v, Weak s dflt t d a b R sc r v →
      decision s dflt d a b R (st s dflt t d a b R sc R q).tree =
        decision s dflt d a b R (st s dflt t d a b R sc R q').tree := by
    intro r hr hrR v hW
    have hW' := weak_le hrel hb hn2 hI hr hW _ hrR
    rw [decide_of_weak hRab hW' hq, decide_of_weak hRab hW' hq']
  -- the phases A and B: a persistent value, or `m` faults detected
  have hPA := phaseA (dflt := dflt) (b := b) (R := R) hrel hb hd hdn hn hy haeq hI
  rcases phaseB hrel hb hd hdn ha0 hbeq hI hB hPA with hAg | hD
  · obtain ⟨v, hW⟩ := weak_first hrel hb hn2 hI hAg
    exact hdec _ le_rfl (by omega) v hW
  have hDN : m ≤ (detected s dflt t d a b R sc (a + b)).card :=
    le_trans (by omega) (le_trans hD (Finset.card_erase_le))
  have hDr : ∀ r, a + b ≤ r → m ≤ (detected s dflt t d a b R sc r).card := fun r hr =>
    hDN.trans (Finset.card_le_card (detected_mono hr))
  by_cases hnew : ∃ r, a + b + 1 ≤ r ∧ r + 1 ≤ R ∧
      detected s dflt t d a b R sc (r + 1) ⊆ detected s dflt t d a b R sc r
  · -- some round of phase C detects no new fault
    obtain ⟨r, hr, hrR, hno⟩ := hnew
    obtain ⟨v, hW⟩ := weak_of_no_new hrel hb hC hI hr (hDr r (by omega)) hno
    exact hdec (r + 1) (by omega) hrR v hW
  · -- every round of phase C detects a new fault: all faults are masked at the end
    push Not at hnew
    have hall := all_detected hb (by omega) hI (show a + b + 1 ≤ R by omega)
      (hDr _ (by omega)) (by omega) (fun r hr hrR h' => hnew r hr hrR h')
    rw [decision_eq hRab, decision_eq hRab]
    exact majority_congr dflt fun y _ => rows_eq hrel hI (by omega) hall hq hq' y

end ShiftingGears.Hybrid
