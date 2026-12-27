import Cslib.Computability.Distributed.Byzantine.LockStep.Agreement

/-!
# Section 3: the exponential algorithm

Bar-Noy, Dolev, Dwork, Strong, *Shifting Gears: Changing Algorithms on the Fly to Expedite
Byzantine Agreement* (PODC 1987), Section 3: "Exponential Information Gathering with Recursive
Majority Voting".

## Model (Section 2)

The model and the problem are taken from CSLib (`Cslib.Byzantine.LockStep`):

* `Protocol P I M O`: deterministic synchronous lock-step rounds. A party's state is its input and
  its history (the list of inboxes received so far).
* `Scenario P I M`: a static set `byz` of Byzantine parties, the inputs, and arbitrary messages
  from Byzantine parties (any function of round, sender and receiver). Inboxes are indexed by
  the true sender and there are no signatures: the "unauthenticated Byzantine" model.
* `Solves ⊤ alg (atMost t) (BB s)`: on the complete network, in every reliable run with at most
  `t` Byzantine parties, the first decisions satisfy *Byzantine broadcast* with sender `s`:
  termination, validity (an honest `s`'s input is decided by every honest party) and agreement.

## The tree

A vertex of the information gathering tree is the sequence of labels from the root, so the root
is `[s]` and the child of `α` labelled `q` is `α ++ [q]`. The value at `[s, …, b, q]` means
"`q` said `b` said … the source said". The children of `α` are labelled by the parties not in
`α` ("without repetitions").

The complete graph `⊤` of Mathlib has no loops, so a party gets no message from itself. For
its own child `α ++ [p]`, party `p` uses its own value at `α`, as the paper intends.
-/

namespace ShiftingGears.Exponential

open Cslib.Byzantine.LockStep

variable {P V : Type*}

/-- `α` is a vertex of the tree rooted at `s`: it starts at `s` and repeats no label. -/
def IsVertex (s : P) (α : List P) : Prop :=
  α.head? = some s ∧ α.Nodup

instance [DecidableEq P] (s : P) (α : List P) : Decidable (IsVertex s α) := by
  unfold IsVertex; infer_instance

/-- A message claims a value for each sequence; `none` means no legitimate value. -/
abbrev Msg (P V : Type*) := List P → Option V

section Tree

variable [DecidableEq P] (s : P) (dflt : V)

/-- The value `q` claimed for `α` in inbox `ib`, or the default if `q` sent nothing
legitimate. -/
def claimed (ib : Inbox P (Msg P V)) (q : P) (α : List P) : V :=
  ((ib q).bind (· α)).getD dflt

/-- The tree, on reversed sequences: `treeRev … (q :: r)` is the value at `r.reverse ++ [q]`. -/
def treeRev (p : P) (x : V) (h : History P (Msg P V)) : List P → V
  | [] => if p = s then x else dflt
  | q :: r =>
    if IsVertex s (r.reverse ++ [q]) then
      if q = p then treeRev p x h r
      else match h[r.length]? with
        | some ib => claimed dflt ib q r.reverse
        | none => dflt
    else dflt

/-- `tree s dflt p x h α`: the value `p` (with input `x` and history `h`) stores at `α`.
The value at a vertex `α ++ [q]` is what `q` claimed for `α` in round `|α| + 1`, the default
if that round has not happened yet, and `p`'s own value at `α` if `q = p`. The entry at `[]`,
which is not a vertex, holds the source's input; non-vertices store the default. -/
def tree (p : P) (x : V) (h : History P (Msg P V)) (α : List P) : V :=
  treeRev s dflt p x h α.reverse

/-- In each round `p` broadcasts its values at the level `|α| = |h|` for which `α ++ [p]` is a
vertex. In round 1 that is only `α = []` with `p = s`: the source broadcasts its input. -/
def send (p : P) (x : V) (h : History P (Msg P V)) : Msg P V := fun α =>
  if α.length = h.length ∧ IsVertex s (α ++ [p]) then some (tree s dflt p x h α) else none

end Tree

section Reduction

variable [Fintype P] [DecidableEq P]

/-- The children of `α` are labelled by the parties not in `α`. -/
def children (α : List P) : Finset P :=
  Finset.univ.filter (· ∉ α)

open Classical in
/-- The value taken by a strict majority of `C` under `f`, or `dflt` if there is none. -/
noncomputable def majority (C : Finset P) (f : P → V) (dflt : V) : V :=
  if h : ∃ v, C.card < 2 * (C.filter (f · = v)).card then h.choose else dflt

/-- `resolve`, applied to a subtree of height `k` rooted at `α`: the stored value at a leaf,
otherwise the majority of the children's values, or `dflt` if there is none. -/
noncomputable def resolve (dflt : V) (tr : List P → V) : ℕ → List P → V
  | 0, α => tr α
  | k + 1, α => majority (children α) (fun q => resolve dflt tr k (α ++ [q])) dflt

/-- The exponential algorithm with source `s`, default `dflt` and resilience `t`: gather
information for `t + 1` rounds, then decide on the reduced value of the root. -/
noncomputable def eig (s : P) (dflt : V) (t : ℕ) : Protocol P V (Msg P V) V where
  send p x h _ := some (send s dflt p x h)
  decide p x h :=
    if h.length = t + 1 then some (resolve dflt (tree s dflt p x h) t [s]) else none

theorem eig_send (s : P) (dflt : V) (t : ℕ) (p : P) (x : V) (h : History P (Msg P V)) (q : P) :
    (eig s dflt t).send p x h q = some (send s dflt p x h) := rfl

theorem eig_decide (s : P) (dflt : V) (t : ℕ) (p : P) (x : V) (h : History P (Msg P V)) :
    (eig s dflt t).decide p x h =
      if h.length = t + 1 then some (resolve dflt (tree s dflt p x h) t [s]) else none := rfl

end Reduction

/-! ### Notions used in the proof -/

section Run

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t : ℕ) (sc : Scenario P V (Msg P V))

/-- `tree_p(α)` after `r` rounds. -/
noncomputable def treeAt (r : ℕ) (p : P) (α : List P) : V :=
  tree s dflt p (sc.input p) (hist ⊤ (eig s dflt t) sc r p) α

/-- The reduced value `resolve_p(α)` computed by `p` from its tree after `t + 1` rounds. -/
noncomputable def reduced (p : P) (α : List P) : V :=
  resolve dflt (treeAt s dflt t sc (t + 1) p) (t + 1 - α.length) α

/-- `α` is *common*: every honest party computes the same reduced value for it. -/
def Common (α : List P) : Prop :=
  ∀ p ∈ sc.honest, ∀ q ∈ sc.honest, reduced s dflt t sc p α = reduced s dflt t sc q α

/-- The subtree rooted at `α` has a *common frontier*: every path from `α` to a leaf contains a
common vertex. A path is given by its leaf `l`, and its vertices are the prefixes of `l` that
extend `α`. -/
def CommonFrontier (α : List P) : Prop :=
  ∀ l, IsVertex s l → l.length = t + 1 → α <+: l →
    ∃ β, α <+: β ∧ β <+: l ∧ Common s dflt t sc β

end Run

/-! ### The definitions behave as in the paper -/

section Sanity

variable [DecidableEq P] (s : P) (dflt : V)

/-- The value at `α` is fixed after round `|α|`. -/
theorem tree_take (p : P) (x : V) (h : History P (Msg P V)) (k : ℕ) (α : List P)
    (hk : α.length ≤ k) : tree s dflt p x (h.take k) α = tree s dflt p x h α := by
  suffices H : ∀ r : List P, r.length ≤ k →
      treeRev s dflt p x (h.take k) r = treeRev s dflt p x h r from H _ (by simpa using hk)
  intro r
  induction r with
  | nil => intro _; rfl
  | cons q r ih =>
    intro hr
    have hr' : r.length < k := by simpa using hr
    simp only [treeRev, ih hr'.le, List.getElem?_take, hr', ite_true]

variable [Fintype P] (t : ℕ) (sc : Scenario P V (Msg P V))

/-- If `q` is honest, then once round `|α| + 1` is over, every party `p` stores at the
vertex `α ++ [q]` the value that `q` stores at `α`. -/
theorem treeAt_child (hrel : sc.Reliable) {r : ℕ} {p q : P} {α : List P} (hq : q ∉ sc.byz)
    (hv : IsVertex s (α ++ [q])) (hr : α.length < r) :
    treeAt s dflt t sc r p (α ++ [q]) = treeAt s dflt t sc r q α := by
  by_cases hqp : q = p
  · subst hqp
    simp [treeAt, tree, treeRev, hv]
  · have hadj : (⊤ : SimpleGraph P).Adj q p := by simpa using hqp
    have key : tree s dflt q (sc.input q) (hist ⊤ (eig s dflt t) sc α.length q) α
        = tree s dflt q (sc.input q) (hist ⊤ (eig s dflt t) sc r q) α := by
      rw [← take_hist ⊤ (eig s dflt t) sc hr.le q, tree_take _ _ _ _ _ _ _ le_rfl]
    rw [treeAt, treeAt, ← key]
    simp [tree, treeRev, hv, hqp, getElem?_hist ⊤ (eig s dflt t) sc hr p, claimed,
      deliver_honest ⊤ (eig s dflt t) sc hrel hq hadj, eig_send, send]

/-- If the source is honest, then from round 1 on every party stores its input at the root. -/
theorem treeAt_root (hrel : sc.Reliable) {r : ℕ} (p : P) (hs : s ∉ sc.byz) (hr : 0 < r) :
    treeAt s dflt t sc r p [s] = sc.input s := by
  have h := treeAt_child s dflt t sc hrel (α := []) (p := p) hs (by simp [IsVertex]) hr
  simpa [treeAt, tree, treeRev] using h

/-- Honest or not, every party decides at the end of round `t + 1`, and not before. -/
theorem status_eq (r : ℕ) (p : P) :
    status ⊤ (eig s dflt t) sc r p =
      if r = t + 1 then some (reduced s dflt t sc p [s]) else none := by
  by_cases h : r = t + 1
  · subst h
    simp only [status, eig_decide, length_hist, ite_true, reduced, List.length_singleton,
      Nat.add_sub_cancel]
    rfl
  · simp [status, eig_decide, h]

end Sanity

/-! ### Counting -/

section Counting

variable [Fintype P] [DecidableEq P]

omit [Fintype P] in
open Classical in
/-- If a strict majority of `C` has value `v` under `f`, then `majority` returns `v`. -/
theorem majority_eq {C : Finset P} {f : P → V} {v : V} (dflt : V)
    (h : C.card < 2 * (C.filter (f · = v)).card) : majority C f dflt = v := by
  have hex : ∃ w, C.card < 2 * (C.filter (f · = w)).card := ⟨v, h⟩
  rw [majority, dite_eq_left_of_eq_true (eq_true hex)]
  by_contra hne
  have hw := hex.choose_spec
  have hdisj : Disjoint (C.filter (f · = hex.choose)) (C.filter (f · = v)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hne (h1.symm.trans h2)
  have h1 := Finset.card_union_of_disjoint hdisj
  have h2 := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset (f · = hex.choose) C)
      (Finset.filter_subset (f · = v) C))
  omega

omit [Fintype P] [DecidableEq P] in
open Classical in
/-- `majority` only looks at the values on `C`. -/
theorem majority_congr {C : Finset P} {f g : P → V} (dflt : V) (h : ∀ c ∈ C, f c = g c) :
    majority C f dflt = majority C g dflt := by
  have hf : ∀ v, C.filter (f · = v) = C.filter (g · = v) := fun v =>
    Finset.filter_congr (fun x hx => by rw [h x hx])
  simp only [majority, hf]

omit [Fintype P] [DecidableEq P] in
/-- Adding a new label to a vertex gives a vertex. -/
theorem IsVertex.append {s c : P} {α : List P} (hv : IsVertex s α) (hc : c ∉ α) :
    IsVertex s (α ++ [c]) := by
  obtain ⟨hh, hnd⟩ := hv
  refine ⟨?_, ?_⟩
  · cases α with
    | nil => simp at hh
    | cons a α => simpa using hh
  · simp only [List.nodup_append, hnd, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, List.mem_singleton, true_and]
    rintro a ha b rfl rfl
    exact hc ha

/-- A vertex `α` has `n - |α|` children. -/
theorem card_children {α : List P} (hα : α.Nodup) :
    (children α).card = Fintype.card P - α.length := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ α)
  have he : Finset.univ.filter (· ∈ α) = α.toFinset := by ext; simp
  rw [he, List.toFinset_card_of_nodup hα, Finset.card_univ] at h
  rw [children]
  omega

end Counting

/-! ### The Correctness Lemma -/

section Correctness

variable [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t : ℕ) (sc : Scenario P V (Msg P V))

/-- **Correctness Lemma.** If the last label `q` of a vertex `β ++ [q]` is honest, then every
party's reduced value there is the value `q` stores at `β`. In particular the vertex is
common. -/
theorem correctness (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (hn : 3 * t < Fintype.card P) (p : P) {β : List P} {q : P} (hq : q ∉ sc.byz)
    (hv : IsVertex s (β ++ [q])) (hl : (β ++ [q]).length ≤ t + 1) :
    reduced s dflt t sc p (β ++ [q]) = treeAt s dflt t sc (t + 1) q β := by
  suffices H : ∀ k β q, q ∉ sc.byz → IsVertex s (β ++ [q]) → (β ++ [q]).length + k = t + 1 →
      resolve dflt (treeAt s dflt t sc (t + 1) p) k (β ++ [q]) = treeAt s dflt t sc (t + 1) q β
    from H _ β q hq hv (by omega)
  intro k
  induction k with
  | zero =>
    intro β q hq hv hl
    exact treeAt_child s dflt t sc hrel hq hv (by simp at hl; omega)
  | succ k ih =>
    intro β q hq hv hl
    have hlt : β.length < t + 1 := by simp at hl; omega
    simp only [resolve]
    apply majority_eq
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2
      (Finset.card_le_card (s := children (β ++ [q]) ∩ sc.honestFinset) ?_))
    · have hC := card_children (α := β ++ [q]) hv.2
      have hU := Finset.card_union_add_card_inter (children (β ++ [q])) sc.honestFinset
      have hU' := Finset.card_le_univ (children (β ++ [q]) ∪ sc.honestFinset)
      have hH := sc.sub_le_card_honestFinset hb
      simp at hl hC
      omega
    · classical
      intro c hc
      rw [Finset.mem_inter, children, Finset.mem_filter, Scenario.mem_honestFinset] at hc
      rw [Finset.mem_filter, children, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, hc.1.2⟩, ?_⟩
      rw [ih (β ++ [q]) c hc.2 (hv.append hc.1.2) (by simp at hl ⊢; omega),
        treeAt_child s dflt t sc hrel hq hv hlt]

/-- **Common frontier.** Every path from the root to a leaf has `t + 1` distinct labels, so one
of them is honest, and by the Correctness Lemma the vertex ending there is common. -/
theorem commonFrontier_root (hrel : sc.Reliable) (hb : sc.byz.ncard ≤ t)
    (hn : 3 * t < Fintype.card P) : CommonFrontier s dflt t sc [s] := by
  intro l hl hlen _
  -- some label of `l` is honest
  obtain ⟨q, hql, hq⟩ : ∃ q ∈ l, q ∉ sc.byz := by
    by_contra! H
    have hsub : (l.toFinset : Set P) ⊆ sc.byz := fun x hx => H x (by simpa using hx)
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hl.2] at this
    omega
  obtain ⟨β, γ, rfl⟩ := List.append_of_mem hql
  have hpre : β ++ [q] <+: β ++ q :: γ := ⟨γ, by simp⟩
  have hhead : (β ++ [q]).head? = some s := by
    cases β with
    | nil => simpa using hl.1
    | cons b β => simpa using hl.1
  refine ⟨β ++ [q], ?_, hpre, ?_⟩
  · obtain ⟨a, r, har⟩ : ∃ a r, β ++ [q] = a :: r := by
      cases β with
      | nil => exact ⟨q, [], rfl⟩
      | cons b β => exact ⟨b, β ++ [q], rfl⟩
    rw [har] at hhead ⊢
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact ⟨r, rfl⟩
  · have hv : IsVertex s (β ++ [q]) := ⟨hhead, hl.2.sublist hpre.sublist⟩
    have hle : (β ++ [q]).length ≤ t + 1 := hlen ▸ hpre.length_le
    intro p _ p' _
    rw [correctness s dflt t sc hrel hb hn p hq hv hle,
      correctness s dflt t sc hrel hb hn p' hq hv hle]

/-- **Frontier Lemma.** If the subtree rooted at a vertex `α` has a common frontier, then `α`
is common. -/
theorem frontier {α : List P} (hv : IsVertex s α) (hl : α.length ≤ t + 1)
    (hF : CommonFrontier s dflt t sc α) : Common s dflt t sc α := by
  suffices H : ∀ k α, IsVertex s α → α.length + k = t + 1 → CommonFrontier s dflt t sc α →
      Common s dflt t sc α from H (t + 1 - α.length) α hv (by omega) hF
  intro k
  induction k with
  | zero =>
    intro α hv hl hF
    obtain ⟨β, h1, h2, hβ⟩ := hF α hv (by omega) (List.prefix_refl α)
    rwa [h1.eq_of_length (le_antisymm h1.length_le h2.length_le)]
  | succ k ih =>
    intro α hv hl hF
    by_cases hα : Common s dflt t sc α
    · exact hα
    -- the frontier lies strictly below `α`, so every child has a common frontier
    have hchild : ∀ c ∈ children α, Common s dflt t sc (α ++ [c]) := by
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
    intro p _ p' _
    have hk : t + 1 - α.length = k + 1 := by omega
    simp only [reduced, hk, resolve]
    apply majority_congr
    intro c hc
    have := hchild c hc p ‹_› p' ‹_›
    simp only [reduced] at this
    rwa [show t + 1 - (α ++ [c]).length = k by simp; omega] at this

/-- Every party's first (and only) decision is its reduced value at the root. -/
theorem decides_iff (p : P) (o : V) :
    Decides ⊤ (eig s dflt t) sc p o ↔ reduced s dflt t sc p [s] = o := by
  rw [decides_iff_firstSome, firstSome_iff_of_ne (t + 1) (fun r hr => by simp [status_eq, hr])]
  simp [status_eq]

end Correctness
/-- **Goal** (Proposition, Section 3). The exponential algorithm solves Byzantine broadcast
in `t + 1` rounds against at most `t` Byzantine parties, if `3 t < n`. -/
theorem solves [Fintype P] [DecidableEq P] (s : P) (dflt : V) (t : ℕ)
    (hn : 3 * t < Fintype.card P) :
    Solves ⊤ (eig s dflt t) (atMost t) (BB s) ∧
      ∀ sc : Scenario P V (Msg P V), TerminatesBy ⊤ (eig s dflt t) sc (t + 1) := by
  refine ⟨fun sc hZ hrel => ?_, fun sc p _ =>
    ⟨t + 1, le_rfl, reduced s dflt t sc p [s], by simp [status_eq]⟩⟩
  have hb : sc.byz.ncard ≤ t := by simpa using hZ
  have hroot : IsVertex s [s] := by simp [IsVertex]
  -- agreement: the root is common
  have hcommon : Common s dflt t sc [s] :=
    frontier s dflt t sc hroot (by simp) (commonFrontier_root s dflt t sc hrel hb hn)
  refine ⟨fun p _ => ⟨_, (decides_iff s dflt t sc p _).2 rfl⟩, fun hs p _ => ?_,
    fun p hp q hq v w hv hw => ?_⟩
  · -- validity: the Correctness Lemma at the root
    rw [decides_iff]
    simpa [treeAt, tree, treeRev] using
      correctness s dflt t sc hrel hb hn p (β := []) hs (by simpa using hroot) (by simp)
  · rw [decides_iff] at hv hw
    rw [← hv, ← hw]
    exact hcommon p hp q hq

end ShiftingGears.Exponential
