import ShiftingGears.Exponential

/-!
# Section 4: Algorithm B

Bar-Noy, Dolev, Dwork, Strong, *Shifting Gears* (PODC 1987), Section 4. Algorithm B is
"simply the repeated application of `Shift_1^d` to the exponential information gathering
algorithm", run with the fault discovery and fault masking rules of Section 3, and with the
reduction function `resolve`.

The model and the problem (`Protocol`, `Scenario`, `Solves`, `BB`, `TerminatesBy`) come from
CSLib's `Cslib.Byzantine.LockStep`, as for the exponential algorithm. The tree (`IsVertex`,
`children`), the messages (`Msg`, `claimed`) and the reduction (`majority`, `resolve`) are
reused from `ShiftingGears.Exponential`.

## The algorithm

Each processor `p` keeps a tree, as in the exponential algorithm, and a set `L_p` of processors
it has discovered to be faulty, initially empty. In each round:

1. **Gathering.** `p` stores at each vertex `α ++ [q]` of the new level what `q` claimed for
   `α`, or its own value at `α` if `q = p`.
2. **Fault discovery.** A processor `b ∉ L_p` is added to `L_p` if, for some internal vertex
   `αb` whose children are filled, (1) there is no majority value for `αb`, or (2) a majority
   value exists but other values are stored at more than `t - |L_p|` children of `αb` not in
   `L_p` (`Suspicious`).
3. **Fault masking.** Every value received from a processor in `L_p` in this round is replaced
   by the default value `0` (`dflt`).
4. **Shifting.** When the paths of the tree reach `d` vertices, `p` computes the reduced value
   of the root with `resolve`, and continues as if it had just finished round 1, with this
   value at the root (`Shift_1^d`). So shifts happen at the end of rounds `d`, `2d - 1`,
   `3d - 2`, … (Figure 4 of the paper, with `d = 4`: rounds 4, 7, 10, 13).

After `R` rounds, `p` decides the reduced value of the root of its current tree. The paper's
bound (proof of the Proposition for Algorithm B) is `R = (d - 1) x + y + 2`, where
`t - 1 = (d - 2) x + y` and `y < d - 2` (`roundsB`).

## Choices where the paper is not explicit

* **Order of discovery and masking within a round.** Values from processors already in `L_p`
  are masked when they are stored. Discovery then looks at this tree. Values that the newly
  discovered processors sent in the same round are masked as well, since the paper says: "if
  `b` is added to `L` in round `r`, then any messages from `b` in round `r` and any subsequent
  round are replaced".
* **Which vertices are checked.** In each round, every internal vertex whose children are
  filled is checked, in one pass, against `L_p` as it was at the start of the round.
* **`L_p` is kept across shifts.** Only the tree is reduced.
* **Own values and the root.** As in the exponential algorithm, a processor uses its own value
  for its own vertex, since CSLib's complete graph has no loops. The root is never filled by
  masking: in round 1 no internal vertex has its children filled yet, so `L_p` is still empty,
  and after a shift the root holds the reduced value.
* **What is not modelled.** The paper's bounds on message length and local computation.
-/

namespace ShiftingGears.AlgorithmB

open Cslib.Byzantine.LockStep ShiftingGears.Exponential

variable {P V : Type*}

/-! ### Rounds and shifts -/

/-- The length of the longest filled vertices after `r` rounds: `0` before round 1, and `1`
right after a shift. A round fills the vertices one longer, and a shift happens when they reach
length `d`. -/
def height (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if height d r + 1 = d then 1 else height d r + 1

/-- The number of rounds after which Algorithm B decides: `(d - 1) x + y + 2`, where
`t - 1 = (d - 2) x + y` and `y < d - 2` (proof of the Proposition for Algorithm B). -/
def roundsB (t d : ℕ) : ℕ :=
  (d - 1) * ((t - 1) / (d - 2)) + (t - 1) % (d - 2) + 2

/-! ### Fault discovery -/

open Classical in
/-- `v` is stored at a strict majority of `C` under `f`: a *majority value*. -/
def IsMajority (C : Finset P) (f : P → V) (v : V) : Prop :=
  C.card < 2 * (C.filter (f · = v)).card

section Discovery

variable [Fintype P] [DecidableEq P]

open Classical in
/-- The Fault Discovery Rule's test at an internal vertex `γ = αb` of a tree `tr`, for a
resilience `t` and a set `L` of processors already discovered: (1) there is no majority value
for `γ`, or (2) there is one, `v`, but other values are stored at more than `t - |L|` children
of `γ` not in `L`. -/
def Suspicious (t : ℕ) (L : Finset P) (tr : List P → V) (γ : List P) : Prop :=
  let f := fun c => tr (γ ++ [c])
  (¬ ∃ v, IsMajority (children γ) f v) ∨
    ∃ v, IsMajority (children γ) f v ∧
      t - L.card < ((children γ).filter fun c => c ∉ L ∧ f c ≠ v).card

open Classical in
/-- The processors newly discovered in a round whose new vertices have length `lev`: those
`b ∉ L` that label an internal vertex `αb` with filled children (`|αb| < lev`) at which the test
fails. -/
noncomputable def discovered (s : P) (t lev : ℕ) (L : Finset P) (tr : List P → V) :
    Finset P :=
  Finset.univ.filter fun b => b ∉ L ∧
    ∃ α, IsVertex s (α ++ [b]) ∧ (α ++ [b]).length < lev ∧ Suspicious t L tr (α ++ [b])

end Discovery

/-! ### The local state -/

/-- What a processor knows: the set `L` of processors it has discovered to be faulty, and its
information gathering tree. The entry of `tree` at `[]`, which is not a vertex, holds the
processor's input, which the source sends in round 1. -/
structure BState (P V : Type*) where
  faulty : Finset P
  tree : List P → V

section Local

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d : ℕ)

/-- The tree after storing the new level `lev`, received in inbox `ib`, masking the processors
in `L`. The value at a new vertex `α ++ [q]` is the default if `q ∈ L`, otherwise `p`'s own
value at `α` if `q = p`, otherwise what `q` claimed for `α` (the default if `q` sent nothing
legitimate). The other vertices keep their values. -/
def fill (p : P) (lev : ℕ) (st : BState P V) (ib : Option (Inbox P (Msg P V)))
    (L : Finset P) (γ : List P) : V :=
  if IsVertex s γ ∧ γ.length = lev then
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
and, if the paths have reached `d` vertices, shift: keep only the reduced value of the root. -/
noncomputable def step (p : P) (lev : ℕ) (st : BState P V)
    (ib : Option (Inbox P (Msg P V))) : BState P V :=
  let L := st.faulty ∪ discovered s t lev st.faulty (fill s dflt p lev st ib st.faulty)
  let tr := fill s dflt p lev st ib L
  { faulty := L
    tree := if lev = d then fun γ => if γ = [s] then resolve dflt tr (lev - 1) [s] else dflt
      else tr }

/-- The state of `p` (with input `x` and history `h`) after `r` rounds. -/
noncomputable def stateAfter (p : P) (x : V) (h : History P (Msg P V)) : ℕ → BState P V
  | 0 => ⟨∅, fun γ => if γ = [] then x else dflt⟩
  | r + 1 => step s dflt t d p (height d r + 1) (stateAfter p x h r) h[r]?

/-- The message of `p` in round `|h| + 1`: its values at the most recently filled level. In
round 1 only the source sends, its input; right after a shift, each processor sends its new
preferred value (the value at the root). -/
noncomputable def send (p : P) (x : V) (h : History P (Msg P V)) : Msg P V := fun α =>
  if α.length = height d h.length ∧ IsVertex s (α ++ [p]) then
    some ((stateAfter s dflt t d p x h h.length).tree α)
  else none

end Local

/-- **Algorithm B** with source `s`, default value `dflt`, resilience `t` (used by the Fault
Discovery Rule), shifting parameter `d`, and decision round `R`. -/
noncomputable def algB [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d R : ℕ) :
    Protocol P V (Msg P V) V where
  send p x h _ := some (send s dflt t d p x h)
  decide p x h :=
    if h.length = R then
      some (resolve dflt (stateAfter s dflt t d p x h h.length).tree (height d R - 1) [s])
    else none

/-! ### The definitions behave as in the paper -/

section Sanity

/-- Figure 4 of the paper (`d = 4`): the tree grows during rounds 1–4, and shifts back to the
root at the end of rounds 4, 7, 10 and 13. -/
example : (List.range 14).map (height 4) = [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1] := by
  decide

/-- With `t = 7` and `d = 4`: `t - 1 = 2 * 3 + 0`, so Algorithm B decides after
`3 * 3 + 0 + 2 = 11` rounds. -/
example : roundsB 7 4 = 11 := by decide

/-- After round 1 at least one vertex is filled, and the paths never exceed `d` vertices. -/
theorem height_pos_le {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (hr : 0 < r) :
    0 < height d r ∧ height d r < d := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · simp [height]; omega
    · have := ih hr'
      simp only [height]
      split_ifs <;> omega

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d R : ℕ)

theorem algB_send (p : P) (x : V) (h : History P (Msg P V)) (q : P) :
    (algB s dflt t d R).send p x h q = some (send s dflt t d p x h) := rfl

theorem algB_decide (p : P) (x : V) (h : History P (Msg P V)) :
    (algB s dflt t d R).decide p x h =
      if h.length = R then
        some (resolve dflt (stateAfter s dflt t d p x h h.length).tree (height d R - 1) [s])
      else none := rfl

end Sanity

/-- **Goal** (Theorem 2 and the Proposition for Algorithm B, Section 4). If `4 t < n` and
`d ≥ 3`, Algorithm B solves Byzantine broadcast against at most `t` Byzantine parties, and
every honest party decides within `roundsB t d` rounds. -/
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d : ℕ)
    (hd : 3 ≤ d) (hn : 4 * t < Fintype.card P) :
    Solves ⊤ (algB s dflt t d (roundsB t d)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algB s dflt t d (roundsB t d)) sc (roundsB t d) := by
  sorry

end ShiftingGears.AlgorithmB
