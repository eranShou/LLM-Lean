import ShiftingGears.AlgorithmB

/-!
# Section 4: Algorithm A

Bar-Noy, Dolev, Dwork, Strong, *Shifting Gears* (PODC 1987), Section 4. Algorithm A has the
optimal resilience `t_A = ⌊(n - 1) / 3⌋`. It is obtained "by applying `Shift_1^d` to the
exponential information gathering algorithm modified to use `resolve'` in the reduction
process", and, to handle any set `V` of values (not only two), by also applying the Fault
Discovery Rule during reduction.

The model and the problem come from CSLib's `Cslib.Byzantine.LockStep`, as for the other
algorithms. The tree and the messages are those of `ShiftingGears.Exponential`. The rounds and
shifts (`height`), the gathering with masking (`fill`) and the Fault Discovery Rule
(`Suspicious`, `discovered`) are those of `ShiftingGears.AlgorithmB`.

## What changes from Algorithm B

* **The reduction `resolve'`.** A leaf keeps its stored value. An internal vertex takes the
  unique value occurring at least `t + 1` times among the reduced values of its children, if
  there is one, and the new value `⊥` otherwise. Here `⊥` is `none : Option V`. It is used only
  during reduction, never in the tree: if the root reduces to `⊥`, the processor uses the
  default value `0` (`dflt`) as its new preferred value.
* **Fault Discovery Rule During Reduction.** During a reduction, a processor `b ∉ L` is added to
  `L` if, for some internal vertex `αb`, (1) there is no majority value among the reduced values
  of the children of `αb`, or (2) there is one, `v`, but for more than `t - |L|` processors
  `y ∉ L`, the reduced value of `αby` is not `v`. This is the test `Suspicious` of Algorithm B
  applied to the reduced values (`discoveredRed`).
* **The number of rounds.** The bound of the paper's proof of the Proposition for Algorithm A
  is `(d - 1) x + y + 2`, where `t - 1 = (d - 3) x + y` and `y < d - 3` (`roundsA`).

## Choices where the paper is not explicit

The choices of Algorithm B are kept: masking of the processors already discovered when values
are stored, one pass of the Fault Discovery Rule per round against the `L` of the start of the
round, and `L` kept across shifts. In addition:

* **`⊥` counts as a value** in `resolve'`, as the paper calls it "a new value": an internal
  vertex reduces to `v` if `v` is the only element of `Option V` occurring at least `t + 1`
  times among its children's reduced values. In particular, if `⊥` also occurs `t + 1` times,
  the vertex reduces to `⊥`. Likewise the majority of rule (1) during reduction is taken among
  elements of `Option V`.
* **When reduction discovers faults.** At each shift, after the faults discovered during the
  round's information gathering have been added, one pass of the rule during reduction checks
  every internal vertex of the tree being reduced, against that `L`. The final reduction, for the
  decision, discovers nothing that could matter.
* **The decision** is the reduced value of the root after `R` rounds, or the default if it is
  `⊥`.
-/

namespace ShiftingGears.AlgorithmA

open Cslib.Byzantine.LockStep ShiftingGears.Exponential ShiftingGears.AlgorithmB

variable {P V : Type*}

/-! ### The reduction `resolve'` -/

section Resolve

variable [Fintype P] [DecidableEq P]

open Classical in
/-- The unique element of `Option V` taken by at least `t + 1` members of `C` under `f`, or `⊥`
(`none`) if there is no unique such element. -/
noncomputable def frequent (t : ℕ) (C : Finset P) (f : P → Option V) : Option V :=
  if h : ∃! x, t + 1 ≤ (C.filter (f · = x)).card then h.exists.choose else none

/-- `resolve'`, applied to a subtree of height `k` rooted at `α`: the stored value at a leaf,
otherwise the unique value occurring at least `t + 1` times among the children's reduced
values, otherwise `⊥`. -/
noncomputable def resolve' (t : ℕ) (tr : List P → V) : ℕ → List P → Option V
  | 0, α => some (tr α)
  | k + 1, α => frequent t (children α) fun c => resolve' t tr k (α ++ [c])

open Classical in
/-- The processors discovered during the reduction of a tree `tr` of height `h` (paths of `h`
vertices): those `b ∉ L` labelling an internal vertex `αb` at which the reduced values of the
children fail the test of the Fault Discovery Rule. -/
noncomputable def discoveredRed (s : P) (t h : ℕ) (L : Finset P) (tr : List P → V) :
    Finset P :=
  Finset.univ.filter fun b => b ∉ L ∧
    ∃ α, IsVertex s (α ++ [b]) ∧ (α ++ [b]).length < h ∧
      Suspicious t L (fun γ => resolve' t tr (h - γ.length) γ) (α ++ [b])

end Resolve

/-! ### The local state -/

section Local

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d : ℕ)

/-- One round of Algorithm A at processor `p`, filling the vertices of length `lev`: gather with
masking and discover faults, as in Algorithm B; then, if the paths have reached `d` vertices,
shift: discover faults during the reduction, and keep only the reduced value of the root (the
default if it is `⊥`). -/
noncomputable def step (p : P) (lev : ℕ) (st : BState P V)
    (ib : Option (Inbox P (Msg P V))) : BState P V :=
  let L := st.faulty ∪ discovered s t lev st.faulty (fill s dflt p lev st ib st.faulty)
  let tr := fill s dflt p lev st ib L
  if lev = d then
    { faulty := L ∪ discoveredRed s t lev L tr
      tree := fun γ => if γ = [s] then (resolve' t tr (lev - 1) [s]).getD dflt else dflt }
  else { faulty := L, tree := tr }

/-- The state of `p` (with input `x` and history `h`) after `r` rounds. -/
noncomputable def stateAfter (p : P) (x : V) (h : History P (Msg P V)) : ℕ → BState P V
  | 0 => ⟨∅, fun γ => if γ = [] then x else dflt⟩
  | r + 1 => step s dflt t d p (height d r + 1) (stateAfter p x h r) h[r]?

/-- The message of `p` in round `|h| + 1`: its values at the most recently filled level. -/
noncomputable def send (p : P) (x : V) (h : History P (Msg P V)) : Msg P V := fun α =>
  if α.length = height d h.length ∧ IsVertex s (α ++ [p]) then
    some ((stateAfter s dflt t d p x h h.length).tree α)
  else none

end Local

/-- **Algorithm A** with source `s`, default value `dflt`, resilience `t` (used by the Fault
Discovery Rules and by `resolve'`), shifting parameter `d`, and decision round `R`. -/
noncomputable def algA [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d R : ℕ) :
    Protocol P V (Msg P V) V where
  send p x h _ := some (send s dflt t d p x h)
  decide p x h :=
    if h.length = R then
      some ((resolve' t (stateAfter s dflt t d p x h h.length).tree (height d R - 1) [s]).getD
        dflt)
    else none

/-- The number of rounds after which Algorithm A decides: `(d - 1) x + y + 2`, where
`t - 1 = (d - 3) x + y` and `y < d - 3` (proof of the Proposition for Algorithm A). -/
def roundsA (t d : ℕ) : ℕ :=
  (d - 1) * ((t - 1) / (d - 3)) + (t - 1) % (d - 3) + 2

/-! ### The definitions behave as in the paper -/

section Sanity

/-- With `t = 9` and `d = 5`: `t - 1 = 4 * 2 + 0` (`x = 4`, `y = 0`), so Algorithm A decides
after `4 * 4 + 0 + 2 = 18` rounds. -/
example : roundsA 9 5 = 18 := by decide

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d R : ℕ)

theorem algA_send (p : P) (x : V) (h : History P (Msg P V)) (q : P) :
    (algA s dflt t d R).send p x h q = some (send s dflt t d p x h) := rfl

theorem algA_decide (p : P) (x : V) (h : History P (Msg P V)) :
    (algA s dflt t d R).decide p x h =
      if h.length = R then
        some ((resolve' t (stateAfter s dflt t d p x h h.length).tree (height d R - 1) [s]).getD
          dflt)
      else none := rfl

/-- A leaf keeps its stored value. -/
theorem resolve'_zero (tr : List P → V) (α : List P) : resolve' t tr 0 α = some (tr α) := rfl

omit [Fintype P] [DecidableEq P] in
open Classical in
/-- If `v` is the only element of `Option V` taken by at least `t + 1` members of `C`, then
`frequent` returns it. -/
theorem frequent_eq {C : Finset P} {f : P → Option V} {x : Option V}
    (h : ∃! y, t + 1 ≤ (C.filter (f · = y)).card) (hx : t + 1 ≤ (C.filter (f · = x)).card) :
    frequent t C f = x := by
  rw [frequent, dite_eq_left_of_eq_true (eq_true h)]
  exact h.unique h.exists.choose_spec hx

end Sanity

/-- **Goal** (Theorem 1 and the Proposition for Algorithm A, Section 4). If `3 t < n` and
`4 ≤ d ≤ t - 2` (the paper's range of `d`), Algorithm A solves Byzantine broadcast against at
most `t` Byzantine parties, and every honest party decides within `roundsA t d` rounds. -/
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d : ℕ)
    (hd : 4 ≤ d) (hdt : d ≤ t - 2) (hn : 3 * t < Fintype.card P) :
    Solves ⊤ (algA s dflt t d (roundsA t d)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algA s dflt t d (roundsA t d)) sc (roundsA t d) := by
  sorry

end ShiftingGears.AlgorithmA
