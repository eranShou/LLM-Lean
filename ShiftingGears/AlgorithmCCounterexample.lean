import ShiftingGears.AlgorithmCProof

/-!
# Theorem 3's printed bound is not enough for Algorithm C

Theorem 3 of the paper (from Dolev, Reischuk and Strong) states that Algorithm C reaches
Byzantine agreement in `t + 1` rounds if `n > 2t² - 3t + 2`. The proof of Algorithm C in
`AlgorithmCProof` instead assumes the bounds used by the paper's proof sketch, `4t < n` and
`2 (t + (t - 1)²) < n`. This file shows that the printed bound alone does not suffice for these
definitions: with `t = 2` and `n = 5` (so `n > 2t² - 3t + 2 = 4`), Algorithm C with binary values
does not solve Byzantine broadcast.

## The run

The processors are `0, …, 4`; the source `0` and processor `1` are faulty. In every round, each
faulty processor reports `true` for every vertex to processors `2` and `3`, and `false` to
processor `4`.

* With `n = 5` binary values there is always a majority, and at most `2 = t` values differ
  from it, so the test of the Fault Discovery Rule never fails: no processor is ever
  discovered (`not_suspicious`, `faulty_eq`).
* After round 1, processors `2, 3` hold `true` at the root and processor `4` holds `false`.
* After round 2, the row of `2` and `3` is `(true, true, true, true, false)` and that of `4` is
  `(false, false, true, true, false)` (`row_two`). Their majorities are `true, true, false`.
* After round 3 and the shift, processor `2`'s row is `(true, true, true, true, false)` and
  processor `4`'s is `(false, false, true, true, false)` (`row_three`): `2` decides `true` and `4`
  decides `false`.
-/

namespace ShiftingGears.AlgorithmC.Counterexample

open Cslib.Byzantine.LockStep ShiftingGears.Exponential
open ShiftingGears.AlgorithmB (IsMajority)

/-- What a faulty processor tells `q`: `true`, except to processor `4`. -/
def lie (q : Fin 5) : Bool := decide (q ≠ 4)

/-- The run: the source `0` and processor `1` are faulty and send `lie q` to every `q`, for
every vertex, in every round. -/
def sc : Scenario (Fin 5) Bool (Msg (Fin 5) Bool) where
  byz := {0, 1}
  input := fun _ => true
  adv := fun _ _ q => some (fun _ => some (lie q))

theorem reliable : sc.Reliable := fun _ _ _ h => h

theorem mem_byz {q : Fin 5} : q ∈ sc.byz ↔ q = 0 ∨ q = 1 := by
  simp [sc]

theorem byz_ncard : sc.byz.ncard ≤ 2 := by
  have : sc.byz = {0, 1} := rfl
  rw [this, Set.ncard_pair (by decide)]

/-- Algorithm C with `t = 2`, deciding after `t + 1 = 3` rounds, in the run `sc`. -/
local notation "stc" => st (0 : Fin 5) false 2 (roundsC 2) sc

/-- **The test never fails** for five binary values and `t = 2`, with nothing discovered. -/
theorem not_suspicious (tr : List (Fin 5) → Bool) (γ : List (Fin 5)) :
    ¬ SuspiciousC 2 (∅ : Finset (Fin 5)) tr γ := by
  classical
  have hcard : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
  unfold SuspiciousC IsMajority
  simp only [Finset.notMem_empty, not_false_eq_true, true_and,
    Finset.card_empty, Nat.sub_zero, hcard]
  rintro (h | ⟨v, hv, hlt⟩)
  · have hsub : (Finset.univ : Finset (Fin 5)) ⊆
        (Finset.univ.filter fun c => tr (γ ++ [c]) = true) ∪
          Finset.univ.filter fun c => tr (γ ++ [c]) = false := by
      intro c _
      cases hc : tr (γ ++ [c]) <;> simp [hc]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.univ.filter fun c => tr (γ ++ [c]) = true)
      (Finset.univ.filter fun c => tr (γ ++ [c]) = false)
    rw [hcard] at h1
    by_cases ht : 3 ≤ (Finset.univ.filter fun c => tr (γ ++ [c]) = true).card
    · exact h ⟨true, by omega⟩
    · exact h ⟨false, by omega⟩
  · have hdisj : Disjoint (Finset.univ.filter fun c => tr (γ ++ [c]) = v)
        (Finset.univ.filter fun c => tr (γ ++ [c]) ≠ v) :=
      Finset.disjoint_filter.2 fun c _ h1 h2 => h2 h1
    have := Finset.card_le_card (Finset.subset_univ
      ((Finset.univ.filter fun c => tr (γ ++ [c]) = v) ∪
        Finset.univ.filter fun c => tr (γ ++ [c]) ≠ v))
    rw [Finset.card_union_of_disjoint hdisj, hcard] at this
    omega

/-- No processor is ever discovered. -/
theorem faulty_eq : ∀ r p, (stc r p).faulty = ∅
  | 0, _ => rfl
  | r + 1, p => by
    rw [faulty_succ, newFaulty, faulty_eq r p, Finset.empty_union,
      Finset.eq_empty_iff_forall_notMem]
    intro b hb
    simp only [discoveredC, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨-, α, -, -, hsus⟩ := hb
    exact not_suspicious _ _ hsus

/-- **Delivery from a faulty processor:** `p` stores what `q` told it, `lie p`. -/
theorem fill_byz {r : ℕ} {p q : Fin 5} (hq : q ∈ sc.byz) (hqp : q ≠ p) {α : List (Fin 5)}
    (hv : IsVertexC 0 (α ++ [q])) (hl : (α ++ [q]).length = heightC r + 1)
    {L : Finset (Fin 5)} (hL : q ∉ L) :
    fill 0 false p (heightC r + 1) (stc r p) (some (inbox 0 false 2 (roundsC 2) sc r p)) L
      (α ++ [q]) = lie p := by
  rw [fill_new hv hl]
  simp [hL, hqp, claimed, inbox, deliver, hq]
  rfl

theorem not_masked (r : ℕ) (p q : Fin 5) : q ∉ (stc r p).faulty := by
  rw [faulty_eq]; simp

/-- After round 1, `p` holds at the root what the source told it. -/
theorem root_one {p : Fin 5} (hp : p ∉ sc.byz) : (stc 1 p).tree [0] = lie p := by
  rw [tree_succ, ite_eq_right (by simp [heightC]), pre]
  exact fill_byz (r := 0) (α := []) (mem_byz.2 (Or.inl rfl)) (p := p)
    (by rintro rfl; exact hp (mem_byz.2 (Or.inl rfl)))
    (by simp [IsVertexC]) (by simp [heightC]) (by rw [← faulty_succ]; exact not_masked 1 p 0)

/-- The row of a correct processor: the faulty processors' entries are what they told `p`. -/
def row (p y : Fin 5) : Bool := if y = 0 ∨ y = 1 then lie p else lie y

/-- After round 2, `p`'s row is `row p`. -/
theorem row_two {p : Fin 5} (hp : p ∉ sc.byz) (q : Fin 5) : (stc 2 p).tree [0, q] = row p q := by
  by_cases hq : q ∈ sc.byz
  · rw [row, ite_eq_left (mem_byz.1 hq), tree_succ, ite_eq_right (by simp [heightC]), pre]
    exact fill_byz (r := 1) (α := [0]) hq (p := p) (by rintro rfl; exact hp hq)
      (by simp [IsVertexC])
      (by simp [heightC]) (by rw [← faulty_succ]; exact not_masked 2 p q)
  · rw [row, ite_eq_right (fun h => hq (mem_byz.2 h)), col_two reliable hq (not_masked 2 p q),
      root_one hq]

/-- The majority of `row p`, for a correct `p`, is `lie p`. -/
theorem majority_row {p : Fin 5} (hp : p ∉ sc.byz) :
    majority Finset.univ (row p) false = lie p := by
  have hp' : p = 2 ∨ p = 3 ∨ p = 4 := by
    rw [mem_byz] at hp
    omega
  rcases hp' with rfl | rfl | rfl
  · exact majority_of_card (S := {0, 1, 2, 3}) (by rw [Fintype.card_fin]; decide) (by decide) false
  · exact majority_of_card (S := {0, 1, 2, 3}) (by rw [Fintype.card_fin]; decide) (by decide) false
  · exact majority_of_card (S := {0, 1, 4}) (by rw [Fintype.card_fin]; decide) (by decide) false

/-- After round 3 and the shift, `p`'s row is again `row p`. -/
theorem row_three {p : Fin 5} (hp : p ∉ sc.byz) (q : Fin 5) :
    (stc 3 p).tree [0, q] = row p q := by
  by_cases hq : q ∈ sc.byz
  · rw [row, ite_eq_left (mem_byz.1 hq), tree_succ, ite_eq_left (by simp [heightC]),
      compress_child]
    rw [show (fun x => pre 0 false 2 (roundsC 2) sc 2 p [0, x, q]) = fun _ => lie p from
      funext fun x => fill_byz (r := 2) (α := [0, x]) hq (p := p) (by rintro rfl; exact hp hq)
        (by simp [IsVertexC]) (by simp [heightC]) (by rw [← faulty_succ]; exact not_masked 3 p q)]
    exact majority_of_card (S := Finset.univ) (by simp) (fun _ _ => rfl) false
  · rw [row, ite_eq_right (fun h => hq (mem_byz.2 h)),
      col_succ reliable le_rfl hq (not_masked 3 p q)]
    rw [show (fun x => (stc 2 q).tree [0, x]) = row q from funext (row_two hq)]
    exact majority_row hq

/-- Every correct processor `p` decides `lie p`. -/
theorem decides_lie {p : Fin 5} (hp : p ∉ sc.byz) :
    Decides ⊤ (algC (0 : Fin 5) false 2 (roundsC 2)) sc p (lie p) := by
  rw [decides_iff, decision_eq (by decide)]
  rw [show (fun y => (stc (roundsC 2) p).tree [0, y]) = row p from funext (row_three hp)]
  exact majority_row hp

/-- **Theorem 3's bound does not suffice.** With `t = 2` and `n = 5`, `n > 2t² - 3t + 2`, but
Algorithm C, deciding after `t + 1 = 3` rounds, does not solve Byzantine broadcast with binary
values against at most `2` Byzantine parties: in the run `sc`, the correct processors `2` and `4`
decide `true` and `false`. -/
theorem theorem3_bound_insufficient :
    2 * 2 ^ 2 - 3 * 2 + 2 < Fintype.card (Fin 5) ∧
      ¬ Solves ⊤ (algC (0 : Fin 5) false 2 (roundsC 2)) (atMost 2) (BB (0 : Fin 5)) := by
  refine ⟨by simp, fun h => ?_⟩
  have h2 : (2 : Fin 5) ∉ sc.byz := by rw [mem_byz]; decide
  have h4 : (4 : Fin 5) ∉ sc.byz := by rw [mem_byz]; decide
  have := (h sc byz_ncard reliable).2.2 2 h2 4 h4 _ _ (decides_lie h2) (decides_lie h4)
  exact absurd this (by decide)

end ShiftingGears.AlgorithmC.Counterexample
