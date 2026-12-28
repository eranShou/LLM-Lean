# LLM-Lean

Lean 4 proofs of four Byzantine broadcast algorithms from

> A. Bar-Noy, D. Dolev, C. Dwork, H. R. Strong. *Shifting Gears: Changing Algorithms on the Fly
> to Expedite Byzantine Agreement.* PODC 1987.

* **The exponential algorithm** of Section 3 ("Exponential Information Gathering with Recursive
  Majority Voting"), with `3t < n`, deciding after `t + 1` rounds.
* **Algorithm B** of Section 4: the exponential algorithm with fault discovery, fault masking
  and repeated shifting, with `4t < n`.
* **Algorithm A** of Section 4: like Algorithm B, but with the reduction `resolve'` and fault
  discovery during reduction, with the optimal resilience `3t < n`.
* **Algorithm C** of Section 4 (from Dolev, Reischuk and Strong): a tree with repetitions and
  repeated shifting back to round 2, deciding after `t + 1` rounds with `O(n)`-value messages.

The paper is in this repository as a PDF. All four proofs are complete: there is no `sorry`,
and the four main theorems depend only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## The exponential algorithm (Section 3)

### The result

```lean
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t : ℕ)
    (hn : 3 * t < Fintype.card P) :
    Solves ⊤ (eig s dflt t) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V), TerminatesBy ⊤ (eig s dflt t) sc (t + 1)
```

With `n` parties and `3t < n`, the algorithm `eig s dflt t` solves Byzantine broadcast with
source `s` on the complete network. This holds in every reliable run with at most `t`
Byzantine parties. The theorem has two parts:

* **Correctness** (`Solves … (BB s)`): every honest party decides; if the source is honest, each
  honest party decides the source's input (validity); and any two honest parties decide the same
  value (agreement).
* **Termination** (`TerminatesBy … (t + 1)`): in every run, every honest party decides within
  `t + 1` rounds. In fact every party decides exactly at round `t + 1`.

### The model comes from formal_podc

The model and the problem statement, for all four algorithms, come from
[formal_podc](https://github.com/vasnesterov/formal_podc), and are not defined here.
formal_podc brings in a CSLib fork (`vasnesterov/cslib`, branch `podc`) with its synchronous
Byzantine model `Cslib.Byzantine.LockStep`, and Mathlib:

* `Protocol`: deterministic lock-step rounds. A party's state is its input and the list of
  inboxes it has received.
* `Scenario`: a fixed set `byz` of Byzantine parties, the inputs, and arbitrary messages from
  the Byzantine parties. Inboxes are indexed by the true sender and there are no signatures, so
  this is the unauthenticated Byzantine model of the paper.
* `Solves`, `atMost`, `BB`, `Decides` (a party's first decision) and `TerminatesBy`.

Mathlib's complete graph `⊤` has no loops, so a party never receives its own messages. For its
own vertex, a party uses its own stored value, as the paper intends.

### The algorithm

Only the algorithm is defined here (`ShiftingGears/Exponential.lean`):

* **The tree.** A vertex is a list of distinct labels starting with the source:
  `[s, q₁, …, qₖ]` (`IsVertex`). The children of `α` are `α ++ [q]` for each `q ∉ α`
  (`children`). The value at `α ++ [q]` means "`q` said that … `q₁` said that the source said".
* **Gathering** (`send`, `tree`). In round `k + 1`, each party sends its values at the vertices
  of length `k`. A receiver stores what `q` claimed for `α` at `α ++ [q]`, or the default value
  `dflt` if `q` sent nothing usable.
* **Deciding** (`resolve`, `majority`). After `t + 1` rounds, each party computes the reduced
  value of the root bottom-up. A leaf keeps its stored value. An internal vertex takes the
  strict majority of its children's values, or `dflt` if there is no strict majority.
* `eig s dflt t` is the resulting `Protocol`.

### The proof

The proof follows the paper. `reduced p α` is the value party `p` computes for vertex `α`, and
`α` is *common* when all honest parties compute the same reduced value for it.

1. **Facts about runs.**
   * `treeAt_child`: if `q` is honest, every party stores at `α ++ [q]` the value `q` stores
     at `α`.
   * `status_eq`: every party decides exactly at round `t + 1`.
   * `decides_iff`: so a party's decision is its reduced value at the root.
2. **Counting.**
   * `majority_eq`: a strict majority value is the one `majority` returns.
   * `majority_congr`: `majority` depends only on the values of the set it counts.
   * `card_children`: a vertex `α` has `n − |α|` children.
3. **Correctness Lemma** (`correctness`). If the last label `q` of a vertex is honest, every
   party's reduced value there is the value `q` stores. This is proved by induction on the
   height of the subtree. At an internal vertex `α` of length at most `t`, at least
   `n − |α| − t` of the `n − |α|` children are honest. That is a strict majority because
   `3t < n`.
4. **Common frontier** (`commonFrontier_root`). Every path from the root to a leaf has `t + 1`
   distinct labels, so at least one of them is honest. By the Correctness Lemma, the vertex
   ending at that label is common.
5. **Frontier Lemma** (`frontier`). If every path below `α` contains a common vertex, then `α`
   is common. This is proved by induction on height. If `α` itself is not common, every child
   has a common frontier, so every child is common. Then all honest parties take the majority
   of the same values.
6. **`solves`.**
   * Agreement: the Frontier Lemma at the root.
   * Validity: the Correctness Lemma at the root `[s]`.
   * Termination: `status_eq`.

## Algorithm B (Section 4)

### The result

```lean
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d : ℕ)
    (hd : 3 ≤ d) (ht : 1 ≤ t) (hn : 4 * t < Fintype.card P) :
    Solves ⊤ (algB s dflt t d (roundsB t d)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algB s dflt t d (roundsB t d)) sc (roundsB t d)
```

With `t ≥ 1`, `4t < n` and `d ≥ 3`, Algorithm B solves Byzantine broadcast against at most `t`
Byzantine parties, and every honest party decides within `roundsB t d = (d − 1)x + y + 2`
rounds, where `t − 1 = (d − 2)x + y` and `y < d − 2`. This is the round count of the paper's
proof of the Proposition for Algorithm B. (Section 4 also states `⌈(t+1)/d⌉(d+1)` rounds, which
does not match that proof.)

The paper assumes `t ≥ 1` (Section 2), and the theorem needs it: for `t = 0` and `n = 1` the
root has no children at the decision round, so the decision is the default value.

### The algorithm

Algorithm B is defined in `ShiftingGears/AlgorithmB.lean`. It reuses the tree, the messages and
`resolve` of the exponential algorithm. Each processor `p` also keeps a set `L_p` of processors
it has discovered to be faulty. In each round:

1. **Gathering** (`fill`): as in the exponential algorithm.
2. **Fault discovery** (`Suspicious`, `discovered`): `b ∉ L_p` is added to `L_p` if, at some
   internal vertex `αb` whose children are filled, there is no majority value, or there is one
   but other values are stored at more than `t − |L_p|` children not in `L_p`.
3. **Fault masking**: values received from processors in `L_p` are replaced by the default.
4. **Shifting** (`Shift_1^d`): when the paths reach `d` vertices, `p` reduces its tree to the
   root's reduced value and continues as if round 1 had just ended. `height` gives the length
   of the paths after each round. For `d = 4` it shifts after rounds 4, 7, 10, 13, as in
   Figure 4 of the paper.

After `roundsB t d` rounds, `p` decides the reduced value of the root of its current tree.

The paper leaves some details open. The choices made here are listed at the top of
`AlgorithmB.lean`:

* Values from processors already in `L_p` are masked when stored. Values that newly discovered
  processors sent in the same round are masked as well.
* In each round, every internal vertex whose children are filled is checked, against `L_p` as
  it was at the start of the round.
* `L_p` is kept across shifts.

### The proof

The proof (`ShiftingGears/AlgorithmBProof.lean`) follows the paper's proof sketch, in three
layers.

1. **A family of trees.** These lemmas hold for any trees `T p` whose honest labels pass values
   on correctly (`ChildRel`), so they apply to every block:
   * `abs_correctness`: the Correctness Lemma.
   * `abs_persist`: the Persistence Lemma, at any vertex.
   * `abs_frontier`: the Frontier Lemma.
   * `not_suspicious`: the test of the Fault Discovery Rule never fails at an honest label.
   * `abs_hidden`: Corollary 1 of the Hidden Fault Lemma. If a vertex whose labels are all
     faulty passes the test for some honest processor, it is common. This is where `n > 4t` is
     needed.
2. **The invariant of a run** (`Inv`, `inv_all`). Up to the decision round, for honest `p` and
   `q`:
   * `p` discovers only faulty processors;
   * `p` stores at `α ++ [q]` what `q` stores at `α`;
   * with an honest source, every root holds the source's input.

   The three facts are proved together by induction on rounds. An honest source is never
   discovered in a later block only because the honest roots agree there.
3. **Counting.**
   * `block_bad`: if the root is not common at the end of a block, the source is faulty and
     some path to a leaf has only faulty labels. None of them was detected at the start of the
     block, since its vertices would then be masked and common. All its internal labels are
     detected during the block, by Corollary 1.
   * `final_common`: if the honest roots ever agree at the start of a block, they agree in
     every later block. Otherwise each of the `x` full blocks detects `d − 2` new faults other
     than the source, and the last block's path adds `y + 1` more, plus the source. That makes
     `(d − 2)x + y + 2 = t + 1` faulty parties, which is impossible. So the root is common at the
     decision round.
   * `solves`: agreement from `final_common`, validity from `abs_persist`, and termination
     from `status_eq`.

## Algorithm A (Section 4)

### The result

```lean
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t d : ℕ)
    (hd : 4 ≤ d) (hdt : d ≤ t - 2) (hn : 3 * t < Fintype.card P) :
    Solves ⊤ (algA s dflt t d (roundsA t d)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algA s dflt t d (roundsA t d)) sc (roundsA t d)
```

With `3t < n` and `4 ≤ d ≤ t − 2` (the paper's range of `d`), Algorithm A solves Byzantine
broadcast against at most `t` Byzantine parties, and every honest party decides within
`roundsA t d = (d − 1)x + y + 2` rounds, where `t − 1 = (d − 3)x + y` and `y < d − 3`. This is
the round count of the paper's proof of the Proposition for Algorithm A.

### The algorithm

Algorithm A is defined in `ShiftingGears/AlgorithmA.lean`. It reuses the tree and the messages
of the exponential algorithm, and the rounds, gathering, fault discovery and masking of
Algorithm B. What changes:

* **The reduction `resolve'`** (`frequent`). A leaf keeps its stored value. An internal vertex
  takes the unique value occurring at least `t + 1` times among its children's reduced values,
  or the new value `⊥` (`none`) if there is none. If the root reduces to `⊥`, the processor uses
  the default value.
* **Fault discovery during reduction** (`discoveredRed`). At each shift, `b ∉ L_p` is added to
  `L_p` if the reduced values of the children of some internal vertex `αb` fail the test of
  the Fault Discovery Rule (`Suspicious`).

The choices made where the paper is not explicit are listed at the top of `AlgorithmA.lean`.
The choices of Algorithm B are kept. In addition:

* `⊥` counts as a value in `resolve'` and in the test during reduction.
* At each shift, the test during reduction runs once, over the whole tree, against `L_p` after
  the round's gathering.

### The proof

The proof (`ShiftingGears/AlgorithmAProof.lean`) has the structure of the proof for
Algorithm B.

1. **A family of trees**, with `red'`, the reduced value under `resolve'`:
   * `abs_correctness'`: the Correctness Lemma.
   * `abs_persist'`: the Weak Persistence Lemma.
   * `abs_frontier'`: the Frontier Lemma.
   * `abs_K`: if a vertex whose labels are all faulty passes the test of the Fault Discovery
     Rule for an honest processor, at least `t + 1` honest children store the same value `v`
     there. Then every honest processor reduces the vertex to `v` or `⊥` (`red'_cases`). This
     is where `3t < n` is needed.
   * `abs_cor3`: Corollary 3, which the paper states without proof. Let `αb` be a vertex whose
     labels are all faulty, other than a leaf or the parent of a leaf. If some honest
     processor does not discover `b`, by either rule, then `αb` is common. Proof: by `abs_K`,
     `αb` and its faulty children not yet discovered each reduce to a fixed value or `⊥`. The
     test during reduction then bounds the other values, and `⊥`, to at most `t` children.
2. **The invariant of a run** (`Inv`, `inv_all`), as for Algorithm B. Neither rule discovers an
   honest processor (`newFaulty_byz`, `discoveredRed_byz`). No bound on the round is needed:
   vertices have at most `d ≤ t − 2` labels, so the counting always works.
3. **Counting.**
   * `block_bad`: if the root is not common at the end of a block, the source is faulty and
     some path to a leaf has only faulty labels, none detected at the start of the block. At a
     shift, all its labels below the root except the last two are then detected, by
     Corollary 3.
   * `final_common`: otherwise each of the `x` full blocks detects `d − 3` new faults, and the
     last block adds `y + 1` more, plus the source: `(d − 3)x + y + 2 = t + 1` faulty parties,
     which is impossible.
   * `solves`: agreement from `final_common`, validity from `abs_persist'`, and termination
     from `status_eq`.

## Algorithm C (Section 4)

### The result

```lean
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t : ℕ)
    (h4 : 4 * t < Fintype.card P) (h2 : 2 * (t + (t - 1) ^ 2) < Fintype.card P) :
    Solves ⊤ (algC s dflt t (roundsC t)) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V),
        TerminatesBy ⊤ (algC s dflt t (roundsC t)) sc (roundsC t)
```

With `4t < n` and `2(t + (t − 1)²) < n`, Algorithm C solves Byzantine broadcast against at most
`t` Byzantine parties, and every honest party decides at round `roundsC t = t + 1`.

These are the bounds used by the paper's proof sketch: "`n − 2t` is a majority of the `n`
processors", and "at least `n − t − (t − 1)²` correct processors" form a majority. Theorem 3 of
the paper states the weaker bound `n > 2t² − 3t + 2`. That bound alone is not enough for these
definitions: with `t = 2` and `n = 5`, a faulty source and one other faulty processor can make
two correct processors decide differently after 3 rounds without being discovered. This
counterexample was worked out by hand, not checked in Lean.

### The algorithm

Algorithm C is defined in `ShiftingGears/AlgorithmC.lean`. It reuses the messages and the
majority vote of the exponential algorithm, and the state of Algorithm B.

* **The tree with repetitions** (`IsVertexC`): a vertex is any sequence of labels starting with
  the source, so every internal vertex has `n` children. Only the levels `[s]`, `[s, x]` and
  `[s, x, y]` are used.
* **Rounds** (`heightC`): rounds 1 and 2 fill the root and its children. Every later round
  fills the leaves and is followed by `Shift_2^3`, back to the end of round 2.
* **Fault discovery and masking** (`SuspiciousC`, `discoveredC`, `fill`): as in Algorithm B,
  over all `n` children, on the tree before reordering.
* **The shift** (`reorder`, `compress`): reorder the leaves, `tree(spq) ← tree(sqp)`
  (Figure 5), so that the subtree at `sq` holds what `q` sent; then keep the majority values
  of the root and of its children (Figure 6). The new value at `sq` is the majority of what `q`
  sent (`compress_child`).
* **Messages:** round 1, the source's input; round 2, each processor's value at `[s]`; later
  rounds, each processor's `n` values at the vertices `[s, x]`.
* **The decision**, after `t + 1` rounds, is the reduced value of the root.

The choices made where the paper is not explicit are listed at the top of `AlgorithmC.lean`.
They are those of Algorithm B.

### The proof

The proof (`ShiftingGears/AlgorithmCProof.lean`) follows the paper's proof sketch.

1. **The entries of the tree.** After round 2, and after each shift, a processor's value at
   `[s, q]` is determined by what `q` sent (`col_two`, `col_succ`), or is the default if `q` is
   masked (`col_masked`). So the honest parties agree on the entries of the honest parties
   (`col_common`).
2. **The invariant of a run** (`Inv`, `inv_all`). Honest parties discover only faulty parties
   (`newFaulty_byz`), and with an honest source, every honest party holds the source's input at
   the vertex of every honest party.
3. **Weak agreement** (`Weak`): more than `n / 2` honest parties at whose vertices all honest
   parties hold the same value `v`. It persists through each shift (`weak_le`), and at the
   decision round every honest party decides `v` (`decide_of_weak`).
4. **Agreement with a faulty source**, in three cases:
   * `weak_two`: if some party does not discover the source in round 2, its test shows that
     at least `n − 2t` honest parties had the same value after round 1. That is a majority
     since `4t < n`, so there is weak agreement.
   * `weak_of_no_new`: if some later round detects no new fault, every undetected fault passed
     the test at its vertex for some honest party. So the rows of at most `(t − 1)²` honest
     parties differ from a common row. The others form a majority since
     `2(t + (t − 1)²) < n`, so there is weak agreement.
   * `all_detected`, `rows_eq`: otherwise every round detects a new fault, so all faults are
     detected and masked by round `t + 1`, and the honest parties' rows are identical.
5. **`solves`.**
   * Validity: weak agreement on the source's input after round 2.
   * Agreement: the three cases above.
   * Termination: `status_eq`.

## Building

You need [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.35.0-rc3`)
and the pinned version of formal_podc are set in `lean-toolchain` and `lakefile.toml`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

To check the axioms, run `#print axioms ShiftingGears.Exponential.solves`,
`#print axioms ShiftingGears.AlgorithmB.solves`, `#print axioms ShiftingGears.AlgorithmA.solves`
and `#print axioms ShiftingGears.AlgorithmC.solves` in a file that imports `ShiftingGears`.

## Files

* `ShiftingGears/Exponential.lean`: the exponential algorithm and its proof.
* `ShiftingGears/AlgorithmB.lean`: the definitions of Algorithm B.
* `ShiftingGears/AlgorithmBProof.lean`: the proof for Algorithm B.
* `ShiftingGears/AlgorithmA.lean`: the definitions of Algorithm A.
* `ShiftingGears/AlgorithmAProof.lean`: the proof for Algorithm A.
* `ShiftingGears/AlgorithmC.lean`: the definitions of Algorithm C.
* `ShiftingGears/AlgorithmCProof.lean`: the proof for Algorithm C.
* `ShiftingGears.lean`: the library root.
* `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: the build setup.
