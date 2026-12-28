import ShiftingGears.AlgorithmA
import ShiftingGears.AlgorithmC

/-!
# Section 4: the hybrid of Algorithms A, B and C (Main Theorem)

Bar-Noy, Dolev, Dwork, Strong, *Shifting Gears* (PODC 1987), Main Theorem and its proof sketch
(Section 4). The hybrid has the optimal resilience `t_A` of Algorithm A. It runs Algorithm A
"until either we have a persistent value or `k` faults have been detected", then shifts to
Algorithm B, and finally to Algorithm C "after either a persistent value has been reached or a
sufficiently large number `m` of faults has been detected". Shifting into Algorithm C happens at
the end of C's round 2, so that "the number of rounds remaining will be exactly the maximum
number of undetected faults remaining".

The model and the problem come from CSLib's `Cslib.Byzantine.LockStep`, as for the other
algorithms. Each phase uses the local step of its algorithm: `AlgorithmA.step`,
`AlgorithmB.step` and `AlgorithmC.step`. All three keep the same state (`BState`): the set `L`
of discovered processors and a tree.

## The algorithm

The hybrid is given by the shift parameter `d`, used by A and B, and the lengths of its
phases. All phases use the resilience `t` in the Fault Discovery Rules and in `resolve'`.

1. **Phase A**, rounds `1, …, a`: Algorithm A. At the end of round `a` there is a shift, even
   if the paths are shorter than `d`: discovery during reduction, then the reduced value of
   the root (by `resolve'`) is the new preferred value. This is the end of round 1 of
   Algorithm B.
2. **Phase B**, rounds `a + 1, …, a + b`: Algorithm B, with its own shifts.
3. **Phase C**, from round `a + b + 1` on: Algorithm C, starting with its round 2, in which
   every processor sends its preferred value. Then C's rounds of three levels, each followed by
   `Shift_2^3`.
4. **The decision**, after `R` rounds, is that of Algorithm C, the majority of the values at the
   vertices `[s, y]`. If `R ≤ a + b` (the hybrid of A and B), it is that of Algorithm B.

`lvl` gives the length of the filled vertices after each round, and so what is sent. In the
phases A and B, the vertices are those of the tree without repetitions (`IsVertex`); in phase C,
those of the tree with repetitions (`IsVertexC`).

## Choices where the paper is not explicit

* **When the phases end.** The paper's proof sketch takes `⌊t_A / 2⌋ = x (d - 3) + y` with
  `y < d - 3`, runs A for `3 + x (d - 1) + y` rounds, then B. The goal below takes the same A
  phase. Phase B runs `p` full blocks of `d - 1` rounds, `b = p (d - 1)`. Then the first round
  of phase C is also the first round of a block of B, in which every processor sends its
  preferred value; the source sends its own as well, as in C's round 2.
* **No partial block of B.** The paper's sketch also allows `q < d - 2` further rounds of B
  before shifting into C (`m - ⌈t_A / 2⌉ = p (d - 2) + q`). These rounds are not used here:
  if the correct processors do not agree at the start of such a partial block, its root may
  still become common, and then neither a persistent value for C nor `q` new detections
  follow. With `q = 0` the number of rounds is the paper's
  `4 + (x + p) (d - 1) + y + q + t_A - m`.
* **The number of faults detected.** The goal counts the faults detected below the root: at
  least `x (d - 3) + y` in phase A and `d - 2` per block in phase B (`m`). The paper adds the
  source. Here the source is not needed in phase B, whose tree has no repetitions, and is
  counted as undetected in phase C.
* The choices of Algorithms A, B and C are kept within each phase.

The paper's bounds on message length and local computation are not modelled.
-/

namespace ShiftingGears.Hybrid

open Cslib.Byzantine.LockStep ShiftingGears.Exponential
open ShiftingGears.AlgorithmB (height BState)
open ShiftingGears.AlgorithmC (IsVertexC resolveC)

variable {P V : Type*}

/-! ### Rounds and phases -/

/-- The length of the longest filled vertices after `r` rounds of the hybrid with phases of
`a` and `b` rounds for A and B: as in Algorithm A during phase A; as in Algorithm B, from the
end of its round 1, during phase B; `1` at the end of phase B, before C's round 2; and `2`
afterwards, as in Algorithm C. -/
def lvl (d a b r : ℕ) : ℕ :=
  if r < a then height d r
  else if r < a + b then height d (r - a + 1)
  else if r = a + b then 1 else 2

/-- The rounds of phase A of the Main Theorem: `3 + x (d - 1) + y`. -/
def roundsA' (d x y : ℕ) : ℕ := 3 + x * (d - 1) + y

/-- The rounds of phase B: `p` blocks of `d - 1` rounds. -/
def roundsB' (d p : ℕ) : ℕ := p * (d - 1)

/-- The faults detected below the root if no persistent value is reached: `x (d - 3) + y` in
phase A and `d - 2` per block of phase B. -/
def detectedBound (d x y p : ℕ) : ℕ := x * (d - 3) + y + p * (d - 2)

/-! ### The local state -/

section Local

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d a b : ℕ)

/-- Round `r + 1` at processor `p`, which fills the vertices of length `lvl r + 1`: a round of
Algorithm A (with a shift at the end of round `a`), of Algorithm B, or of Algorithm C. -/
noncomputable def step (p : P) (r : ℕ) (st : BState P V) (ib : Option (Inbox P (Msg P V))) :
    BState P V :=
  let lev := lvl d a b r + 1
  if r < a then
    AlgorithmA.step s dflt t (if r + 1 = a then lev else d) p lev st ib
  else if r < a + b then AlgorithmB.step s dflt t d p lev st ib
  else AlgorithmC.step s dflt t p lev st ib

/-- The state of `p` (with input `x` and history `h`) after `r` rounds. -/
noncomputable def stateAfter (p : P) (x : V) (h : History P (Msg P V)) : ℕ → BState P V
  | 0 => ⟨∅, fun γ => if γ = [] then x else dflt⟩
  | r + 1 => step s dflt t d a b p r (stateAfter p x h r) h[r]?

/-- The vertices of the tree used in round `r + 1`: without repetitions in the phases A and B,
with repetitions in phase C. -/
def IsVertexH (r : ℕ) (α : List P) : Prop :=
  if r < a + b then IsVertex s α else IsVertexC s α

instance (r : ℕ) (α : List P) : Decidable (IsVertexH s a b r α) := by
  unfold IsVertexH; split <;> infer_instance

/-- The message of `p` in round `|h| + 1`: its values at the most recently filled level. -/
noncomputable def send (p : P) (x : V) (h : History P (Msg P V)) : Msg P V := fun α =>
  if α.length = lvl d a b h.length ∧ IsVertexH s a b h.length (α ++ [p]) then
    some ((stateAfter s dflt t d a b p x h h.length).tree α)
  else none

/-- The decision after `R` rounds: that of Algorithm C, the majority of the values at the
vertices `[s, y]`; or, if phase C has not started, that of Algorithm B. -/
noncomputable def decision (R : ℕ) (tr : List P → V) : V :=
  if a + b < R then resolveC dflt tr (lvl d a b R - 1) [s]
  else resolve dflt tr (height d (R - a + 1) - 1) [s]

end Local

/-- **The hybrid** with source `s`, default value `dflt`, resilience `t`, shift parameter `d`,
`a` rounds of Algorithm A, `b` rounds of Algorithm B, and decision round `R`. -/
noncomputable def algH [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d a b R : ℕ) :
    Protocol P V (Msg P V) V where
  send p x h _ := some (send s dflt t d a b p x h)
  decide p x h :=
    if h.length = R then
      some (decision s dflt d a b R (stateAfter s dflt t d a b p x h h.length).tree)
    else none

/-! ### The definitions behave as in the paper -/

section Sanity

/-- With `d = 4`, one round of phase A after round 2 (`x = y = 0`, `a = 3`), one block of
phase B (`p = 1`, `b = 3`) and phase C: the paths grow to 3 vertices in phase A, the shift at
the end of round 3 starts B from its round 1, B shifts at the end of its block (round 6), then
C fills the vertices `[s, x]` in round 7 and the leaves in every later round. -/
example : (List.range 10).map (lvl 4 3 3) = [0, 1, 2, 1, 2, 3, 1, 2, 2, 2] := by decide

/-- With `t = 20`, `n = 61` and `d = 5`: `⌊t / 2⌋ = 10 = 5 (d - 3) + 0`, so phase A has
`3 + 5 · 4 = 23` rounds; three blocks of B (`12` rounds) bring the detected faults to
`10 + 3 · 3 = 19`; then `2 (t + (t - 19)²) = 42 < 61`, and phase C needs `t + 1 - 19 = 2`
rounds. The hybrid decides after `37` rounds; Algorithm A alone with `d = 5` needs `39`. -/
example : roundsA' 5 5 0 = 23 ∧ roundsB' 5 3 = 12 ∧ detectedBound 5 5 0 3 = 19 ∧
    3 * 20 < 61 ∧ 4 * 20 ≤ 61 + 2 * (5 * (5 - 3) + 0) ∧ 2 * (20 + (20 - 19) ^ 2) < 61 ∧
    23 + 12 + 2 = 37 ∧ AlgorithmA.roundsA 20 5 = 39 := by decide

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d a b R : ℕ)

theorem algH_send (p : P) (x : V) (h : History P (Msg P V)) (q : P) :
    (algH s dflt t d a b R).send p x h q = some (send s dflt t d a b p x h) := rfl

theorem algH_decide (p : P) (x : V) (h : History P (Msg P V)) :
    (algH s dflt t d a b R).decide p x h =
      if h.length = R then
        some (decision s dflt d a b R (stateAfter s dflt t d a b p x h h.length).tree)
      else none := rfl

/-- The last round of phase A is a shift of Algorithm A. -/
theorem step_lastA (p : P) (st : BState P V) (ib : Option (Inbox P (Msg P V))) (ha : 0 < a) :
    step s dflt t d a b p (a - 1) st ib =
      AlgorithmA.step s dflt t (lvl d a b (a - 1) + 1) p (lvl d a b (a - 1) + 1) st ib := by
  simp [step, show a - 1 < a by omega, show a - 1 + 1 = a by omega]

end Sanity

/-- **Goal** (Main Theorem, Section 4, with the phases of its proof sketch). Let `3 t < n` and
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
  sorry

end ShiftingGears.Hybrid
