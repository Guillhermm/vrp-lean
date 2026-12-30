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

/-- `0 < demand i` cannot be weakened to `0 ≤ demand i` in `model_iff`: with zero demands the model accepts the cycle 0 → 1 → 0. -/
example : (⟨fun _ => 0, 1⟩ : Instance (Fin 2) ℚ).Model (fun i j => if i = j then 0 else 1)
    ![0, 0] ![0, 0] ![0, 0] := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

/-- Travel takes 1 everywhere, service is instantaneous, and customer `1` only opens at time 5. -/
def late : Windows (Fin 2) ℚ := ⟨fun _ _ => 1, fun _ => 1, fun _ => 1, fun _ => 0, ![0, 5], ![3, 6], 0, 10⟩

example : late.OnTime [0, 1] := by
  simp [Windows.OnTime, Windows.OnTimeFrom, late]
  norm_num

/-- In the other order the vehicle waits for `1` and misses the window of `0`. -/
example : ¬ late.OnTime [1, 0] := by
  simp [Windows.OnTime, Windows.OnTimeFrom, late]
  norm_num

/-- One craft, two targets, two cells: leave in cell 0, visit `0` in cell 0 and `1` from cell 0 to cell 1, return in cell 1. -/
def pathZ (_ : Fin 1) (i : Option (Fin 2)) (c : Fin 2) (j : Option (Fin 2)) (c' : Fin 2) : ℚ :=
  if (i, c, j, c') ∈ [(none, 0, some 0, 0), (some 0, 0, some 1, 0), (some 1, 1, none, 1)] then 1 else 0

def pathW (_ : Fin 1) (j : Fin 2) (c c' : Fin 2) : ℚ :=
  if (j, c, c') ∈ [(0, 0, 0), (1, 0, 1)] then 1 else 0

example : CellFlow pathZ pathW fun _ => ![1, 2] := by
  constructor <;> decide +kernel

/-- One craft and one target; a transfer lasts from 1 to 2 and costs its departure time plus 1. -/
def hop : Mission (Fin 1) (Fin 1) ℚ where
  admissible _ _ _ _ := True
  cost _ _ t _ := t + 1
  demand _ := 1
  capacity _ := 1
  budget _ := ⊤
  ready _ := 0
  due _ := 4
  stayMin _ := 1
  stayMax _ := ⊤
  horizon := 4
  durationMin := 1
  durationMax := 2

/-- Leave at 0, reach the target at 1, leave it at 2 and be back at 3. -/
def hopSolution : hop.Solution where
  launch _ := 0
  stops _ := [(0, 1, 2)]
  finish _ := 3
  valid _ _ := by
    refine ⟨⟨?_, ?_, ?_, ?_, trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, le_top⟩, ⟨?_, ?_, ?_, ?_, trivial⟩⟩ <;>
      norm_num [hop]
  nodup _ := by simp
  assigned j := ⟨0, by simp [Subsingleton.elim j 0], fun _ _ => Subsingleton.elim _ _⟩
  capacity _ := by simp [hop]
  budget _ := le_top

example : hopSolution.cost = 4 := by
  simp [Mission.Solution.cost, hopSolution, Mission.tripCost, Mission.costFrom, hop]
  norm_num

/-- Cells `[0, 2]` and `[2, 4]`; a transfer is priced as if it left when its cell opens. -/
def hopCells : Cells (Fin 2) hop where
  lower := ![0, 2]
  upper := ![2, 4]
  cover t h0 h4 := by
    rcases le_total t 2 with h | h
    · exact ⟨0, h0, h⟩
    · exact ⟨1, h, h4⟩
  kept _ _ _ _ := True
  price _ c _ _ := ![0, 2] c + 1
  safe_drop := by intros; trivial
  price_le _ _ _ _ _ _ _ h _ _ _ _ := by simpa [hop] using h

example : ∃ z w u, CellRelaxation hopCells z w u ∧
    ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', hopCells.price i c j c' * z k i c j c' ≤ hopSolution.cost :=
  hopSolution.relax (by norm_num [hop]) (by norm_num [hop]) hopCells

/-- The single cell `[0, 4]`, priced at 1. -/
def hopCell : Cells (Fin 1) hop where
  lower _ := 0
  upper _ := 4
  cover _ h0 h4 := ⟨0, h0, h4⟩
  kept _ _ _ _ := True
  price _ _ _ _ := 1
  safe_drop := by intros; trivial
  price_le _ _ _ _ _ _ _ h _ _ _ _ := by simpa [hop] using h

example : Refines hopCells hopCell fun _ => 0 where
  lower_le := Fin.forall_fin_two.2 (by norm_num [hopCell, hopCells])
  le_upper := Fin.forall_fin_two.2 (by norm_num [hopCell, hopCells])
  kept := by intros; trivial
  price_le _ := Fin.forall_fin_two.2 (by norm_num [hopCell, hopCells])

/-- Radii 1 and 49, where every speed is rational: the bodies move at 1 and 1/7, the Hohmann ellipse has momentum 7/5. -/
theorem farOrbits : Orbits (1 : ℚ) 49 1 (1 / 7) (7 / 5) := by
  constructor <;> norm_num

/-- The two ends of the Hohmann ellipse are on one arc, and their burns are exactly the floors. -/
example : State.OnArc (⟨0, 7 / 5, 0⟩ : State ℚ) (-1 / 50) (7 / 5) 1 ∧
    State.OnArc (⟨0, 1 / 35, 0⟩ : State ℚ) (-1 / 50) (7 / 5) 49 ∧
    State.burnSq (⟨0, 7 / 5, 0⟩ : State ℚ) 1 = (7 / 5 / 1 - 1) ^ 2 ∧
    State.burnSq (⟨0, 1 / 35, 0⟩ : State ℚ) (1 / 7) = (1 / 7 - 7 / 5 / 49) ^ 2 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [State.burnSq]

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

/-- info: 'VRP.model_timeWindows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms model_timeWindows_iff

/-- info: 'VRP.CellFlow.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CellFlow.shape

/-- info: 'VRP.Mission.bound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mission.bound_le

/-- info: 'VRP.Mission.isEmpty_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mission.isEmpty_solution

/-- info: 'VRP.Refines.bound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Refines.bound_le

/-- info: 'VRP.Cells.ofBoxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cells.ofBoxes

/-- info: 'VRP.Cells.refines_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cells.refines_refine

/-- info: 'VRP.State.floor_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms State.floor_inner

/-- info: 'VRP.State.floor_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms State.floor_outer

/-- info: 'VRP.State.floor_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms State.floor_total

/-- info: 'VRP.Mission.ArcCost.hohmann_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mission.ArcCost.hohmann_le

/-- info: 'VRP.CellPlan.relax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CellPlan.relax

/-- info: 'VRP.CellRelaxation.exists_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CellRelaxation.exists_plan

/-- Opposite positions at radii 1 and 49: with `x = 0` the Lambert form is the Hohmann transfer. -/
example : Chord (1 : ℚ) 49 0 1 50 50 7 5 ∧
    (Lambert.depart 1 5 0 ((1 - 49) / 50) (2 * 7 * 1 / 50) 0 1 : State ℚ) = ⟨0, 7 / 5, 0⟩ ∧
    (Lambert.arrive 49 5 0 ((1 - 49) / 50) (2 * 7 * 1 / 50) 0 1 : State ℚ) = ⟨0, 1 / 35, 0⟩ := by
  refine ⟨by constructor <;> norm_num, ?_, ?_⟩ <;> norm_num [Lambert.depart, Lambert.arrive]

/-- One target, times from 0 to 2, transfers that last 1. -/
noncomputable def jumpMission : Mission (Fin 1) (Fin 1) ℝ where
  admissible _ _ _ _ := True
  cost _ _ _ _ := 0
  demand _ := 0
  capacity _ := 0
  budget _ := ⊤
  ready _ := 0
  due _ := 2
  stayMin _ := 0
  stayMax _ := ⊤
  horizon := 2
  durationMin := 1
  durationMax := 1

open Classical in
/-- A cost that jumps from 1 to 0 just after departure time 0. -/
noncomputable def jumpCost (_ _ : Option (Fin 1)) (t _ : ℝ) : WithTop ℝ := if t ≤ 0 then ((1 : ℝ) : WithTop ℝ) else 0

/-- The regularized cost takes the lower side of the jump: it is 0 at time 0, where the cost is 1. -/
example (i j : Option (Fin 1)) : jumpMission.envelope jumpCost i j 0 1 = 0 ∧ jumpCost i j 0 1 = ((1 : ℝ) : WithTop ℝ) := by
  have nonneg : ∀ i j t d, jumpMission.Domain t d → 0 ≤ jumpCost i j t d := fun i j t d _ => by
    unfold jumpCost
    split_ifs
    · exact WithTop.coe_le_coe.2 zero_le_one
    · exact le_rfl
  have near : jumpMission.Near (jumpCost i j) 0 1 0 := fun ε hε => by
    have h : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    have h1 := min_le_left (ε / 2) 1
    have h2 := min_le_right (ε / 2) 1
    refine ⟨min (ε / 2) 1, 1, ⟨h.le, ?_, le_rfl, le_rfl⟩, ?_, by simpa using hε, ?_⟩
    · show _ ≤ (2 : ℝ)
      linarith
    · rw [sub_zero, abs_of_pos h]
      linarith
    · simp only [jumpCost, not_le.2 h, ite_false]
      exact WithTop.coe_le_coe.2 (by linarith)
  refine ⟨le_antisymm (near.envelope_le nonneg) ?_, by simp [jumpCost]⟩
  cases h : jumpMission.envelope jumpCost i j 0 1 with
  | top => exact le_top
  | coe x => exact WithTop.coe_le_coe.2 ((Mission.near_of_envelope h).nonneg nonneg)

/-- info: 'VRP.Tight.optimum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tight.optimum_le

/-- info: 'VRP.tendsto_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tendsto_optimum

/-- info: 'VRP.eventually_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eventually_infeasible

/-- info: 'VRP.Lambert.floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lambert.floor

/-- info: 'VRP.sampled_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sampled_bound

/-- info: 'VRP.Cells.optimum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cells.optimum_le

/-- info: 'VRP.exists_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_tight

/-- info: 'VRP.tendsto_optimum_of_lowerSemicontinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tendsto_optimum_of_lowerSemicontinuous

section Real

open Real

/-- Opposite positions at radii 1 and 49: chord, half perimeter, angle parameter and the square roots they need. -/
theorem geometry : Lambert.chord 1 49 π = 50 ∧ Lambert.halfPerimeter 1 49 π = 50 ∧ Lambert.angleParameter 1 49 π = 0 ∧
    √(49 : ℝ) = 7 ∧ √((50 : ℝ) / 2) = 5 ∧ √((2 : ℝ) / 50 ^ 3) = 1 / 250 := by
  have hc : Lambert.chord 1 49 π = 50 := by
    rw [Lambert.chord, cos_pi, show (1 : ℝ) ^ 2 + 49 ^ 2 - 2 * 1 * 49 * -1 = 50 ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  refine ⟨hc, by rw [Lambert.halfPerimeter, hc]; norm_num, by simp [Lambert.angleParameter], ?_, ?_, ?_⟩
  · rw [show (49 : ℝ) = 7 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  · rw [show (50 : ℝ) / 2 = 5 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  · rw [show (2 : ℝ) / 50 ^ 3 = (1 / 250) ^ 2 by norm_num]; exact sqrt_sq (by norm_num)

/-- Opposite positions at radii 1 and 49, half a period of the ellipse between them: the root of the time equation is 0
and the cost is that of the Hohmann transfer, so the floor is attained. -/
example : Lambert.unknown 1 49 π (125 * π) = 0 ∧
    Lambert.transferCost 1 49 π (125 * π) = Lambert.hohmannCost 1 49 := by
  obtain ⟨hc, hs, hl, h7, h5, h250⟩ := geometry
  have h75 : √((2 : ℝ) * 1 * 49 / (1 + 49)) = 7 / 5 := by
    rw [show (2 : ℝ) * 1 * 49 / (1 + 49) = (7 / 5) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  have h0 : Tof.TF 0 0 = π / 2 := by simp [Tof.TF]
  have hu : Lambert.unknown 1 49 π (125 * π) = 0 := by
    have h := Lambert.unknown_spec (r₁ := 1) (r₂ := 49) (φ := π) (d := 125 * π) one_pos (by norm_num) (by norm_num)
      (by positivity)
    rw [hl, hs, h250] at h
    have e : Tof.TF (Lambert.unknown 1 49 π (125 * π)) 0 = Tof.TF 0 0 := by
      rw [h.2, h0]
      ring
    exact (Tof.strictAntiOn_TF (l := 0) (by norm_num) one_pos).injOn h.1 (by norm_num) e
  have hy : Tof.Y 0 0 = 1 := by simp [Tof.Y]
  refine ⟨hu, ?_⟩
  have e1 : (Lambert.departure 1 49 π (125 * π)).burnSq (1 / √1) = (2 / 5) ^ 2 := by
    simp only [Lambert.departure, hu, hl, hc, hs, h5, hy, one_mul, h7, sin_pi_div_two, sqrt_one, Lambert.depart,
      State.burnSq]
    norm_num
  have e2 : (Lambert.arrival 1 49 π (125 * π)).burnSq (1 / √49) = (4 / 35) ^ 2 := by
    simp only [Lambert.arrival, hu, hl, hc, hs, h5, hy, one_mul, h7, sin_pi_div_two, Lambert.arrive, State.burnSq]
    norm_num
  rw [Lambert.transferCost, e1, e2, sqrt_sq (by norm_num), sqrt_sq (by norm_num), Lambert.hohmannCost, h75, h7, sqrt_one,
    show (7 : ℝ) / 5 / 1 - 1 / 1 = 2 / 5 by norm_num, show (7 : ℝ) / 5 / 49 - 1 / 7 = -(4 / 35) by norm_num, abs_neg,
    abs_of_pos (by norm_num), abs_of_pos (by norm_num)]

/-- The depot at radius 1 and one target at radius 49, with periods 2π and 686π. -/
noncomputable def twoBodies : Bodies (Fin 1) where
  radius i := if i = none then 1 else 49
  longitude _ := 0
  motion i := if i = none then 1 else 1 / 343
  radius_pos i := by split_ifs <;> norm_num
  radius_ne i j hij := by
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · simp
    · simp
    · exact absurd (congrArg some (Subsingleton.elim i j)) hij

/-- One cell for the whole horizon, priced at the Hohmann cost, under the convention that leaves angle `π` undefined. -/
noncomputable example : Cells Unit (jumpMission.withCost twoBodies.costOffPi ⊤) :=
  twoBodies.cells jumpMission twoBodies.costOffPi ⊤ (fun i j _ t d _ => twoBodies.cost_le_costOffPi i j t d)
    (fun _ => 0) (fun _ => 2) (fun _ h0 h2 => ⟨(), h0, h2⟩) (fun i _ j _ => i ≠ j)
    (fun i _ j _ => Lambert.hohmannCost (twoBodies.radius i) (twoBodies.radius j)) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ => .floor le_rfl) fun _ _ _ _ h h' => absurd h h'

/-- Departures for which the two bodies are at opposite positions. -/
theorem opposite (d : ℝ) : twoBodies.angle none (some 0) ((d / 343 - π) * (343 / 342)) d = π := by
  have e : twoBodies.lifted none (some 0) ((d / 343 - π) * (343 / 342)) d - 2 * π * (0 : ℤ) = π := by
    simp only [Bodies.lifted, twoBodies, reduceCtorEq, ite_true, ite_false]
    push_cast; ring
  have := twoBodies.angle_eq_of_mem (i := none) (j := some 0) (k := 0) (t := (d / 343 - π) * (343 / 342)) (d := d)
    (by rw [e]; exact ⟨pi_pos.le, by linarith [pi_pos]⟩)
  rw [this, e]

/-- The parabolic transfer between opposite positions costs more than the Hohmann one: at least 3/5, against 18/35. -/
theorem parabola : 3 / 5 ≤ Lambert.transferCost 1 49 π (500 / 3) := by
  obtain ⟨hc, hs, hl, h7, h5, h250⟩ := geometry
  have hu : Lambert.unknown 1 49 π (500 / 3) = 1 := by
    have h := Lambert.unknown_spec (r₁ := 1) (r₂ := 49) (d := 500 / 3) one_pos (by norm_num) (by norm_num) π
      (by norm_num)
    rw [hl, hs, h250] at h
    have e : Tof.TF (Lambert.unknown 1 49 π (500 / 3)) 0 = Tof.TF 1 0 := by
      rw [h.2]; simp [Tof.TF]; norm_num
    exact (Tof.strictAntiOn_TF (l := 0) (by norm_num) one_pos).injOn h.1 (by norm_num) e
  have hy : Tof.Y 1 0 = 1 := by simp [Tof.Y]
  have e1 : (Lambert.departure 1 49 π (500 / 3)).burnSq (1 / √1) = 1 / 5 := by
    simp only [Lambert.departure, hu, hl, hc, hs, h5, hy, one_mul, h7, sin_pi_div_two, sqrt_one, Lambert.depart,
      State.burnSq]
    norm_num
  have e2 : (Lambert.arrival 1 49 π (500 / 3)).burnSq (1 / √49) = 13 / 245 := by
    simp only [Lambert.arrival, hu, hl, hc, hs, h5, hy, one_mul, h7, sin_pi_div_two, Lambert.arrive, State.burnSq]
    norm_num
  rw [Lambert.transferCost, e1, e2]
  have a1 : (2 / 5 : ℝ) ≤ √(1 / 5) := le_sqrt_of_sq_le (by norm_num)
  have a2 : (1 / 5 : ℝ) ≤ √(13 / 245) := le_sqrt_of_sq_le (by norm_num)
  linarith

/-- A number above the floor, 3/5 against 18/35, from an enclosure on the opposite positions with a parabolic arc. -/
example : twoBodies.Certified none (some 0)
    {p | twoBodies.angle none (some 0) p.1 p.2 = π ∧ p.2 = 500 / 3} (3 / 5) :=
  .enclosure {(π, 500 / 3)} (fun p hp => Prod.ext hp.1 hp.2) fun a ha => by
    rw [Set.mem_singleton_iff.1 ha]
    simpa [twoBodies] using parabola

/-- That set is not empty. -/
example : ∃ p : ℝ × ℝ, twoBodies.angle none (some 0) p.1 p.2 = π ∧ p.2 = 500 / 3 := ⟨(_, _), opposite _, rfl⟩

/-- An empty box has every bound. -/
example : twoBodies.Certified none (some 0) ∅ 1000 :=
  .split 0 Fin.elim0 Fin.elim0 (fun _ h => absurd h (Set.notMem_empty _)) (fun m => m.elim0) fun m => m.elim0

end Real

/-- info: 'VRP.Lambert.through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lambert.through

/-- info: 'VRP.Tof.strictAntiOn_TF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tof.strictAntiOn_TF

/-- info: 'VRP.Tof.existsUnique_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tof.existsUnique_root

/-- info: 'VRP.Tof.root_mem_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tof.root_mem_box

/-- info: 'VRP.Refines.infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Refines.infeasible

/-- info: 'VRP.Lambert.hohmann_le_burns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lambert.hohmann_le_burns

/-- info: 'VRP.Tof.hasDerivAt_TF_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tof.hasDerivAt_TF_x

/-- info: 'VRP.Tof.root_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tof.root_anti

/-- info: 'VRP.Tof.cosh_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tof.cosh_branch

/-- info: 'VRP.Lambert.unknown_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lambert.unknown_spec

/-- info: 'VRP.Lambert.hohmann_le_transferCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lambert.hohmann_le_transferCost

/-- info: 'VRP.Bodies.hohmann_le_leg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bodies.hohmann_le_leg

/-- info: 'VRP.Tof.TFx_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tof.TFx_neg

/-- info: 'VRP.Tof.hasDerivAt_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tof.hasDerivAt_root

/-- info: 'VRP.Lambert.hasDerivAt_transferCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lambert.hasDerivAt_transferCost

/-- info: 'VRP.Lambert.le_transferCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lambert.le_transferCost

/-- info: 'VRP.Lambert.unknown_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lambert.unknown_mem

/-- info: 'VRP.Lambert.transferCost_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lambert.transferCost_scale

/-- info: 'VRP.Bodies.exists_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bodies.exists_rates

/-- info: 'VRP.Bodies.Certified.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bodies.Certified.le

/-- info: 'VRP.Bodies.cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bodies.cells

/-- info: 'VRP.Bodies.certified_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bodies.certified_iff

/-- info: 'VRP.Bodies.validity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bodies.validity

end VRP
