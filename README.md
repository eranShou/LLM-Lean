# LLM-Lean

A Lean 4 proof of the exponential algorithm in Section 3 ("Exponential Information Gathering
with Recursive Majority Voting") of

> A. Bar-Noy, D. Dolev, C. Dwork, H. R. Strong. *Shifting Gears: Changing Algorithms on the Fly
> to Expedite Byzantine Agreement.* PODC 1987.

The paper is in this repository as a PDF. The proof is complete: there is no `sorry`, and the
main theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The result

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

## The model comes from formal_podc

The model and the problem statement come from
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

## The algorithm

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

## The proof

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

## Building

You need [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.35.0-rc3`)
and the pinned version of formal_podc are set in `lean-toolchain` and `lakefile.toml`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

To check the axioms, run `#print axioms ShiftingGears.Exponential.solves` in a file that
imports `ShiftingGears`.

## Files

* `ShiftingGears/Exponential.lean`: the algorithm and the whole proof.
* `ShiftingGears.lean`: the library root.
* `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: the build setup.
