import VrpLean
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat

/-! Small instances that show the definitions mean what they should, and an audit of the axioms used. -/

namespace VRP

/-- Four customers with one unit of demand each and vehicles that carry two. -/
def four : Instance (Fin 4) ℚ := ⟨fun _ => 1, 2⟩

example : four.Feasible [[0, 1], [2, 3]] :=
  ⟨by decide, by decide, by decide, by simp [four]⟩

example : ¬ four.Feasible [[0, 1, 2], [3]] := fun h => by
  have := h.capacity [0, 1, 2] (by simp)
  simp [four] at this
  norm_num at this

example : ¬ four.Feasible [[0, 1], [2]] := fun h => by simpa using h.covers 3

example : ¬ four.Feasible [[0, 1], [1, 2], [3]] := fun h => by simpa using h.nodup

/-- The cycle 0 → 1 → 2 → 0 has an arc in and an arc out of every customer, and still no valid `u`. -/
def triangle (i j : Fin 3) : ℚ := if j = i + 1 then 1 else 0

example (u : Fin 3 → ℚ) : ¬ MTZ 3 triangle u := fun h => by
  have h01 := h 0 1 (by decide)
  have h12 := h 1 2 (by decide)
  have h20 := h 2 0 (by decide)
  simp [triangle] at h01 h12 h20
  linarith

/-- `n ≤ M` is needed: with two customers and `M = 1` a single arc has no valid `u`. -/
example (u : Fin 2 → ℚ) : ¬ MTZ 1 (fun i j => if i = 0 ∧ j = 1 then 1 else 0) u := fun h => by
  have h01 := h 0 1 (by decide)
  have h10 := h 1 0 (by decide)
  simp at h01 h10
  linarith

/-- The path 0 → 1 → 2 has the valid `u = (1, 2, 3)`. -/
def path (i j : Fin 3) : ℚ := if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 then 1 else 0

example : MTZ 3 path ![1, 2, 3] := by
  unfold MTZ path
  decide +kernel

/-- Two customers served by one vehicle: `0` first, then `1`. -/
example : (⟨fun _ => 1, 2⟩ : Instance (Fin 2) ℚ).Model (fun i j => if i = 0 ∧ j = 1 then 1 else 0)
    ![1, 0] ![0, 1] ![1, 2] := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

/-- `0 < demand i` is needed in `model_iff`: with zero demands the model accepts the cycle 0 → 1 → 0. -/
example : (⟨fun _ => 0, 1⟩ : Instance (Fin 2) ℚ).Model (fun i j => if i = j then 0 else 1)
    ![0, 0] ![0, 0] ![0, 0] := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

/-- info: 'VRP.exists_mtz_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_mtz_iff

/-- info: 'VRP.exists_mtz_bounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_mtz_bounded_iff

/-- info: 'VRP.Instance.Feasible.exists_mtz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Instance.Feasible.exists_mtz

/-- info: 'VRP.exists_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_routes

/-- info: 'VRP.model_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms model_iff

end VRP
