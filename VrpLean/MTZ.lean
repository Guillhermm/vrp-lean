import VrpLean.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Miller-Tucker-Zemlin constraints

For arc variables `x i j ∈ {0, 1}` between customers, the constraints ask for numbers `u i` with
`u i - u j + M * x i j ≤ M - 1` for all `i ≠ j`. The classical form has `M = n`, the number of customers;
`M = n + 1` gives `u i - u j + (n + 1) * x i j ≤ n`.

`V` holds the customers only, so a cycle of chosen arcs never passes through the depot: it is a subtour.
The constraints hold for some `u` exactly when the chosen arcs contain no cycle (`exists_mtz_iff`).
-/

namespace VRP

open Relation

variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The Miller-Tucker-Zemlin constraints with constant `M`. -/
def MTZ (M : R) (x : V → V → R) (u : V → R) : Prop :=
  ∀ i j, i ≠ j → u i - u j + M * x i j ≤ M - 1

/-- `x` is binary and has no loops. The degree constraints are not part of it: a customer may have two successors. -/
structure IsArcVector (x : V → V → R) : Prop where
  zero_or_one : ∀ i j, x i j = 0 ∨ x i j = 1
  no_loop : ∀ i, x i i = 0

/-- The arc from `i` to `j` is chosen. -/
def Chosen (x : V → V → R) (i j : V) : Prop :=
  x i j = 1

/-- Following one or more chosen arcs never leads back to the start. -/
def NoSubtour (x : V → V → R) : Prop :=
  ∀ i, ¬ TransGen (Chosen x) i i

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem IsArcVector.ne {x : V → V → R} (hx : IsArcVector x) {i j : V} (h : x i j = 1) : i ≠ j := by
  rintro rfl
  simp [hx.no_loop] at h

/-- Along chosen arcs `u` grows by at least one. -/
theorem MTZ.add_one_le {M : R} {x : V → V → R} {u : V → R} (h : MTZ M x u) (hx : IsArcVector x)
    {i j : V} (hij : TransGen (Chosen x) i j) : u i + 1 ≤ u j := by
  have step : ∀ {a b}, Chosen x a b → u a + 1 ≤ u b := fun {a b} hab => by
    have := h a b (hx.ne hab)
    rw [show x a b = 1 from hab] at this
    linarith
  induction hij with
  | single hab => exact step hab
  | tail _ hbc ih => linarith [step hbc]

/-- The constraints forbid subtours, whatever the constant and with no bounds on `u`. -/
theorem MTZ.noSubtour {M : R} {x : V → V → R} {u : V → R} (h : MTZ M x u) (hx : IsArcVector x) :
    NoSubtour x := fun _ hi => by
  linarith [h.add_one_le hx hi]

/-- The constraints cut off nothing else: without subtours there is a valid `u` between `1` and `n`. -/
theorem NoSubtour.exists_mtz [Fintype V] {M : R} (hM : (Fintype.card V : R) ≤ M) {x : V → V → R}
    (hx : IsArcVector x) (h : NoSubtour x) :
    ∃ u : V → R, MTZ M x u ∧ ∀ i, 1 ≤ u i ∧ u i ≤ Fintype.card V := by
  classical
  let before (i : V) : Finset V := {k | TransGen (Chosen x) k i}
  have card_lt (i : V) : (before i).card + 1 ≤ Fintype.card V :=
    Finset.card_lt_univ_of_notMem (x := i) (by simpa [before] using h i)
  have bounds (i : V) : (1 : R) ≤ (before i).card + 1 ∧ ((before i).card + 1 : R) ≤ Fintype.card V :=
    ⟨by linarith [Nat.cast_nonneg (α := R) (before i).card], by exact_mod_cast card_lt i⟩
  refine ⟨fun i => (before i).card + 1, fun i j _ => ?_, bounds⟩
  rcases hx.zero_or_one i j with h0 | h1
  · rw [h0]
    linarith [(bounds i).2, (bounds j).1]
  · have hlt : (before i).card + 1 ≤ (before j).card := by
      refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
      · simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.tail h1
      · have : i ∈ before i := hsub (by simpa [before] using TransGen.single (r := Chosen x) h1)
        exact h i (by simpa [before] using this)
    have : ((before i).card + 1 : R) ≤ (before j).card := by exact_mod_cast hlt
    rw [h1]
    linarith

/-- The Miller-Tucker-Zemlin constraints can be met exactly when the chosen arcs contain no subtour. -/
theorem exists_mtz_iff [Fintype V] {M : R} (hM : (Fintype.card V : R) ≤ M) {x : V → V → R}
    (hx : IsArcVector x) : (∃ u, MTZ M x u) ↔ NoSubtour x :=
  ⟨fun ⟨_, h⟩ => h.noSubtour hx, fun h => (h.exists_mtz hM hx).imp fun _ => And.left⟩

/-- The same with `u` restricted to `[1, n]`, as models usually state it. -/
theorem exists_mtz_bounded_iff [Fintype V] {M : R} (hM : (Fintype.card V : R) ≤ M) {x : V → V → R}
    (hx : IsArcVector x) :
    (∃ u, MTZ M x u ∧ ∀ i, 1 ≤ u i ∧ u i ≤ Fintype.card V) ↔ NoSubtour x :=
  ⟨fun ⟨_, h, _⟩ => h.noSubtour hx, fun h => h.exists_mtz hM hx⟩

omit [IsStrictOrderedRing R] in
/-- The form `u i - u j + (n + 1) * x i j ≤ n`. -/
theorem mtz_succ_iff (n : R) (x : V → V → R) (u : V → R) :
    MTZ (n + 1) x u ↔ ∀ i j, i ≠ j → u i - u j + (n + 1) * x i j ≤ n := by
  simp [MTZ]

theorem infix_flatten {routes : List (List V)} {r : List V} (hr : r ∈ routes) :
    r <:+: routes.flatten := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hr
  exact ⟨s.flatten, t.flatten, by simp⟩

/-- In a list without repetitions, a customer sits right after the one it follows. -/
theorem idxOf_of_infix [DecidableEq V] {l : List V} (hl : l.Nodup) {i j : V} (h : [i, j] <:+: l) :
    l.idxOf j = l.idxOf i + 1 := by
  obtain ⟨s, t, rfl⟩ := h
  have hij : i ≠ j := by
    rintro rfl
    simp [List.nodup_append] at hl
  simp only [List.append_assoc, List.nodup_append, List.cons_append, List.nil_append] at hl
  have hi : i ∉ s := fun hs => hl.2.2 i hs i (by simp) rfl
  have hj : j ∉ s := fun hs => hl.2.2 j hs j (by simp) rfl
  simp [List.idxOf_append, hi, hj, hij, Nat.add_comm]

open Classical in
/-- The arc variables of a set of routes. -/
noncomputable def arcs (routes : List (List V)) (i j : V) : R :=
  if Follows routes i j then 1 else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem arcs_eq_one {routes : List (List V)} {i j : V} :
    arcs (R := R) routes i j = 1 ↔ Follows routes i j := by
  simp [arcs]

omit [IsStrictOrderedRing R] in
theorem Instance.Feasible.idxOf_succ [DecidableEq V] {I : Instance V R} {routes : List (List V)}
    (h : I.Feasible routes) {i j : V} (hij : Follows routes i j) :
    routes.flatten.idxOf j = routes.flatten.idxOf i + 1 := by
  obtain ⟨r, hr, hinf⟩ := hij
  exact idxOf_of_infix h.nodup (hinf.trans (infix_flatten hr))

/-- The arcs of a feasible set of routes are binary, loop-free and without subtours. -/
theorem Instance.Feasible.arcs {I : Instance V R} {routes : List (List V)} (h : I.Feasible routes) :
    IsArcVector (arcs (R := R) routes) ∧ NoSubtour (arcs (R := R) routes) := by
  classical
  refine ⟨⟨fun i j => ?_, fun i => ?_⟩, fun i hi => ?_⟩
  · unfold VRP.arcs
    split_ifs <;> simp
  · have : ¬ Follows routes i i := fun hf => by have := h.idxOf_succ hf; omega
    simp [VRP.arcs, this]
  · have lt : ∀ {a b}, TransGen (Chosen (VRP.arcs (R := R) routes)) a b →
        routes.flatten.idxOf a < routes.flatten.idxOf b := fun {a b} hab => by
      induction hab with
      | single h1 => have := h.idxOf_succ (arcs_eq_one.mp h1); omega
      | tail _ h1 ih => have := h.idxOf_succ (arcs_eq_one.mp h1); omega
    exact lt_irrefl _ (lt hi)

/-- Every feasible set of routes satisfies the Miller-Tucker-Zemlin constraints for some `u`. -/
theorem Instance.Feasible.exists_mtz [Fintype V] {I : Instance V R} {routes : List (List V)}
    (h : I.Feasible routes) {M : R} (hM : (Fintype.card V : R) ≤ M) :
    ∃ u : V → R, MTZ M (VRP.arcs routes) u ∧ ∀ i, 1 ≤ u i ∧ u i ≤ Fintype.card V :=
  h.arcs.2.exists_mtz hM h.arcs.1

end VRP
