import ShiftingGears.AlgorithmB

/-!
# Section 4: Algorithm C

Bar-Noy, Dolev, Dwork, Strong, *Shifting Gears* (PODC 1987), Section 4. Algorithm C is the
algorithm of Dolev, Reischuk and Strong [DRS], recast in the paper's framework: "the repeated
application of `Shift_2^3`" to a 3-round information gathering algorithm whose tree has
repetitions. It reaches agreement in `t + 1` rounds with messages of `O(n)` values.

The model and the problem come from CSLib's `Cslib.Byzantine.LockStep`, as for the other
algorithms. The messages (`Msg`, `claimed`) and the majority vote (`majority`) are those of
`ShiftingGears.Exponential`. The local state (`BState`) and the majority test (`IsMajority`)
are those of `ShiftingGears.AlgorithmB`.

## The algorithm

* **The tree with repetitions** (`IsVertexC`). A vertex is any sequence of labels starting with
  the source `s`. Labels may repeat, so every internal vertex has `n` children. Only the levels
  `[s]`, `[s, x]` and `[s, x, y]` are used.
* **The 3-round algorithm.** Gather information for three rounds, with fault discovery and
  fault masking each round, as in Algorithm B (`SuspiciousC`, `discoveredC`, `fill`). Then
  reorder the leaves, `tree(spq) ← tree(sqp)` (Figure 5, `reorder`), so that the subtree at
  `sq` holds the values received from `q` in round 3.
* **`Shift_2^3`** (Figure 6, `compress`). After round 3, and after every later round, a
  processor computes with `resolve` the reduced values of the parents of the leaves, `sq`, and
  of the root. The resulting two-level tree is taken as the data structure after round 2, with
  `resolve(s)` as the new preferred value. So from round 3 on, each round fills the leaves
  again and is followed by a reduction (`heightC`).
* **Messages.** In round 1 the source sends its input; in round 2 each processor sends its
  value at `[s]`; from round 3 on, each processor sends its `n` values at the vertices `[s, x]`.
* **The decision**, after `t + 1` rounds (`roundsC`), is the reduced value of the root of the
  current tree (`resolveC`). After a shift this is the preferred value.

## Choices where the paper is not explicit

* **Discovery and masking** are as in Algorithm B: values from processors already discovered
  are masked when stored; one pass of the Fault Discovery Rule per round checks, against the
  `L` of the start of the round, every internal vertex whose children are filled; the newly
  discovered processors are masked too; `L` is kept across shifts. The rule is applied to the
  tree before reordering ("leaves ordered as in Figure 1"). With repetitions, the test counts
  all `n` children.
* **Reordering** is only used for the reduction; the tree is stored, and checked, in the
  original order.

## The goal, and Theorem 3

Theorem 3 of the paper states `t + 1` rounds for `n > 2t² - 3t + 2`. The proof sketch, however,
uses two majorities: "`n - 2t` is a majority of the `n` processors" (`4t < n`), and "at least
`n - t - (t - 1)²` correct processors" with identical subtrees form "a majority of `n`"
(`2 (t + (t - 1)²) < n`). The goal below takes these two bounds. Theorem 3's bound alone does not
suffice for these definitions: with `t = 2` and `n = 5`, a faulty source and one other faulty
processor can make two correct processors decide differently after 3 rounds, without being
discovered.

The paper's bounds on message length and local computation are not modelled.
-/

namespace ShiftingGears.AlgorithmC

open Cslib.Byzantine.LockStep ShiftingGears.Exponential
open ShiftingGears.AlgorithmB (IsMajority BState)

variable {P V : Type*}

/-! ### The tree with repetitions -/

/-- `α` is a vertex of the tree with repetitions rooted at `s`: it starts at `s`. -/
def IsVertexC (s : P) (α : List P) : Prop :=
  α.head? = some s

instance [DecidableEq P] (s : P) (α : List P) : Decidable (IsVertexC s α) := by
  unfold IsVertexC; infer_instance

/-! ### Rounds and shifts -/

/-- The length of the longest filled vertices after `r` rounds: `0` before round 1, then `1`
and `2`; from round 3 on, each round fills the vertices of length `3`, and the shift reduces
the tree back to length `2`. -/
def heightC (r : ℕ) : ℕ := min r 2

/-- The number of rounds after which Algorithm C decides (Theorem 3). -/
def roundsC (t : ℕ) : ℕ := t + 1

/-! ### Fault discovery -/

section Discovery

variable [Fintype P] [DecidableEq P]

open Classical in
/-- The Fault Discovery Rule's test at an internal vertex `γ = αb` of a tree with repetitions,
as in Algorithm B, over all `n` children of `γ`: (1) there is no majority value for `γ`, or
(2) there is one, `v`, but other values are stored at more than `t - |L|` children not in
`L`. -/
def SuspiciousC (t : ℕ) (L : Finset P) (tr : List P → V) (γ : List P) : Prop :=
  let f := fun c => tr (γ ++ [c])
  (¬ ∃ v, IsMajority Finset.univ f v) ∨
    ∃ v, IsMajority Finset.univ f v ∧
      t - L.card < (Finset.univ.filter fun c => c ∉ L ∧ f c ≠ v).card

open Classical in
/-- The processors newly discovered in a round whose new vertices have length `lev`: those
`b ∉ L` that label an internal vertex `αb` with filled children (`|αb| < lev`) at which the test
fails. -/
noncomputable def discoveredC (s : P) (t lev : ℕ) (L : Finset P) (tr : List P → V) :
    Finset P :=
  Finset.univ.filter fun b => b ∉ L ∧
    ∃ α, IsVertexC s (α ++ [b]) ∧ (α ++ [b]).length < lev ∧ SuspiciousC t L tr (α ++ [b])

end Discovery

/-! ### Reordering and reduction -/

/-- Figure 5: `tree(spq) ← tree(sqp)`. After reordering, the subtree at `sq` holds the values
received from `q` in the last round. -/
def reorder (tr : List P → V) : List P → V
  | [a, q, x] => tr [a, x, q]
  | γ => tr γ

/-- `resolve` on the tree with repetitions, applied to a subtree of height `k` rooted at `α`:
the stored value at a leaf, otherwise the majority of the values of all `n` children, or `dflt`
if there is none. -/
noncomputable def resolveC [Fintype P] (dflt : V) (tr : List P → V) : ℕ → List P → V
  | 0, α => tr α
  | k + 1, α => majority Finset.univ (fun c => resolveC dflt tr k (α ++ [c])) dflt

/-- Figure 6, `Shift_2^3`: reorder the leaves of a tree of height 2 and keep the reduced
values of the root and of its children. -/
noncomputable def compress [Fintype P] (dflt : V) (tr : List P → V) : List P → V := fun γ =>
  if γ.length = 1 ∨ γ.length = 2 then resolveC dflt (reorder tr) (3 - γ.length) γ else tr γ

/-! ### The local state -/

section Local

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t : ℕ)

/-- The tree after storing the new level `lev`, received in inbox `ib`, masking the processors
in `L`, as in Algorithm B but on the tree with repetitions. -/
def fill (p : P) (lev : ℕ) (st : BState P V) (ib : Option (Inbox P (Msg P V)))
    (L : Finset P) (γ : List P) : V :=
  if IsVertexC s γ ∧ γ.length = lev then
    match γ.reverse with
    | [] => dflt
    | q :: r =>
      if q ∈ L then dflt
      else if q = p then st.tree r.reverse
      else match ib with
        | some ib => claimed dflt ib q r.reverse
        | none => dflt
  else st.tree γ

/-- One round at processor `p`, in which the vertices of length `lev` are filled: gather, with
masking of the processors already in `L`; discover faults; mask the newly discovered ones too;
and, if the leaves (length `3`) were filled, shift (`compress`). -/
noncomputable def step (p : P) (lev : ℕ) (st : BState P V)
    (ib : Option (Inbox P (Msg P V))) : BState P V :=
  let L := st.faulty ∪ discoveredC s t lev st.faulty (fill s dflt p lev st ib st.faulty)
  let tr := fill s dflt p lev st ib L
  { faulty := L
    tree := if lev = 3 then compress dflt tr else tr }

/-- The state of `p` (with input `x` and history `h`) after `r` rounds. -/
noncomputable def stateAfter (p : P) (x : V) (h : History P (Msg P V)) : ℕ → BState P V
  | 0 => ⟨∅, fun γ => if γ = [] then x else dflt⟩
  | r + 1 => step s dflt t p (heightC r + 1) (stateAfter p x h r) h[r]?

/-- The message of `p` in round `|h| + 1`: its values at the most recently filled level. In
round 1 only the source sends, its input; in round 2 each processor sends its value at `[s]`;
from round 3 on, its `n` values at the vertices `[s, x]`. -/
noncomputable def send (p : P) (x : V) (h : History P (Msg P V)) : Msg P V := fun α =>
  if α.length = heightC h.length ∧ IsVertexC s (α ++ [p]) then
    some ((stateAfter s dflt t p x h h.length).tree α)
  else none

end Local

/-- **Algorithm C** with source `s`, default value `dflt`, resilience `t` (used by the Fault
Discovery Rule), and decision round `R`. -/
noncomputable def algC [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t R : ℕ) :
    Protocol P V (Msg P V) V where
  send p x h _ := some (send s dflt t p x h)
  decide p x h :=
    if h.length = R then
      some (resolveC dflt (stateAfter s dflt t p x h h.length).tree (heightC R - 1) [s])
    else none

/-! ### The definitions behave as in the paper -/

section Sanity

/-- Rounds 1 and 2 fill the root and its children; every later round fills the leaves and is
followed by a shift back to the end of round 2. -/
example : (List.range 7).map heightC = [0, 1, 2, 2, 2, 2, 2] := by decide

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t R : ℕ)

theorem algC_send (p : P) (x : V) (h : History P (Msg P V)) (q : P) :
    (algC s dflt t R).send p x h q = some (send s dflt t p x h) := rfl

theorem algC_decide (p : P) (x : V) (h : History P (Msg P V)) :
    (algC s dflt t R).decide p x h =
      if h.length = R then
        some (resolveC dflt (stateAfter s dflt t p x h h.length).tree (heightC R - 1) [s])
      else none := rfl

omit [Fintype P] [DecidableEq P] in
/-- Reordering swaps the last two labels of a leaf. -/
theorem reorder_leaf (tr : List P → V) (a q x : P) : reorder tr [a, q, x] = tr [a, x, q] := rfl

omit [DecidableEq P] in
/-- After reordering, the reduced value of `sq` is the majority of the values received from
`q`: `q`'s values at the vertices `sx`. -/
theorem compress_child (tr : List P → V) (q : P) :
    compress dflt tr [s, q] = majority Finset.univ (fun x => tr [s, x, q]) dflt := by
  simp [compress, resolveC, reorder]

omit [DecidableEq P] in
/-- After a shift, the reduced value of the root is the new preferred value, held at the root:
so the decision after a shift is the preferred value. -/
theorem resolveC_compress (tr : List P → V) :
    resolveC dflt (compress dflt tr) 1 [s] = compress dflt tr [s] := by
  simp [compress, resolveC]

end Sanity

/-- **Goal** (Theorem 3 and the Proposition for Algorithm C, Section 4, with the bounds of its
proof sketch). If `4 t < n` and `2 (t + (t - 1)²) < n`, Algorithm C solves Byzantine broadcast
against at most `t` Byzantine parties, and every honest party decides within `t + 1` rounds. -/
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t : ℕ)
    (h4 : 4 * t < Fintype.card P) (h2 : 2 * (t + (t - 1) ^ 2) < Fintype.card P) :
    Solves ⊤ (algC s dflt t (roundsC t)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algC s dflt t (roundsC t)) sc (roundsC t) := by
  sorry

end ShiftingGears.AlgorithmC
