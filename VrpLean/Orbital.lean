import VrpLean.BoxCosts
import VrpLean.LambertCost
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The mission between bodies on circular orbits

`Bodies.cost` is the arc cost of the interplanetary paper: the transfer angle comes from the departure time, the duration
and the motion of the two bodies, and the cost is `Lambert.transferCost` at that angle. That this formula gives the burns
of the physical arc is a fact the paper cites, not proved here. The time unit is the one that makes the gravitational
parameter 1. At angle `π` the paper keeps two conventions, the value of the formula
(`Bodies.cost`) or an undefined transfer (`Bodies.costOffPi`). The Hohmann floor holds under both.
-/

open Real Set

namespace VRP

/-- Bodies on circular orbits in one plane, moving in the positive sense: radius, longitude at time 0 and angular speed.
The angular speed is free data, as in the paper, where it may be a rounded number; it enters only through the angle. -/
structure Bodies (V : Type*) where
  radius : Option V → ℝ
  longitude : Option V → ℝ
  motion : Option V → ℝ
  radius_pos : ∀ i, 0 < radius i
  radius_ne : ∀ i j, i ≠ j → radius i ≠ radius j

variable {V K : Type*}

namespace Bodies

variable (B : Bodies V)

/-- The angle from the position of `i` at departure to that of `j` at arrival, between 0 and `2 π`. -/
noncomputable def angle (i j : Option V) (t d : ℝ) : ℝ :=
  2 * π * Int.fract ((B.longitude j - B.longitude i + B.motion j * (t + d) - B.motion i * t) / (2 * π))

/-- The two burns of the transfer that leaves `i` at `t` and lasts `d`. -/
noncomputable def cost (i j : Option V) (t d : ℝ) : WithTop ℝ :=
  (Lambert.transferCost (B.radius i) (B.radius j) (B.angle i j t d) d : ℝ)

open Classical in
/-- The same cost, undefined when the two positions are opposite. -/
noncomputable def costOffPi (i j : Option V) (t d : ℝ) : WithTop ℝ :=
  if B.angle i j t d = π then ⊤ else B.cost i j t d

theorem angle_mem (i j : Option V) (t d : ℝ) : B.angle i j t d ∈ Ico 0 (2 * π) := by
  have h := Int.fract_nonneg ((B.longitude j - B.longitude i + B.motion j * (t + d) - B.motion i * t) / (2 * π))
  have h' := Int.fract_lt_one ((B.longitude j - B.longitude i + B.motion j * (t + d) - B.motion i * t) / (2 * π))
  have hπ : 0 < 2 * π := by positivity
  exact ⟨mul_nonneg hπ.le h, by simpa [angle] using mul_lt_mul_of_pos_left h' hπ⟩

/-- The angle differs from the difference of longitudes by whole turns. -/
theorem angle_eq (i j : Option V) (t d : ℝ) : ∃ k : ℤ, B.angle i j t d =
    (B.longitude j + B.motion j * (t + d)) - (B.longitude i + B.motion i * t) - k * (2 * π) := by
  refine ⟨⌊(B.longitude j - B.longitude i + B.motion j * (t + d) - B.motion i * t) / (2 * π)⌋, ?_⟩
  have hπ : 2 * π ≠ 0 := by positivity
  rw [angle, Int.fract, mul_sub, mul_div_cancel₀ _ hπ]
  ring

theorem cost_le_costOffPi (i j : Option V) (t d : ℝ) : B.cost i j t d ≤ B.costOffPi i j t d := by
  unfold costOffPi
  split_ifs
  · exact le_top
  · exact le_rfl

theorem floor_cost {i j : Option V} (hij : i ≠ j) (t d : ℝ) :
    ((Lambert.hohmannCost (B.radius i) (B.radius j) : ℝ) : WithTop ℝ) ≤ B.cost i j t d :=
  WithTop.coe_le_coe.2 (Lambert.hohmann_le_transferCost (B.radius_pos i) (B.radius_pos j) (B.radius_ne i j hij)
    ⟨(B.angle_mem i j t d).1, (B.angle_mem i j t d).2.le⟩)

theorem floor_costOffPi {i j : Option V} (hij : i ≠ j) (t d : ℝ) :
    ((Lambert.hohmannCost (B.radius i) (B.radius j) : ℝ) : WithTop ℝ) ≤ B.costOffPi i j t d :=
  (B.floor_cost hij t d).trans (B.cost_le_costOffPi i j t d)

end Bodies

/-- If the cost is nowhere below the Hohmann floor, allowed transfers respect it. The hypothesis holds for both conventions
(`Bodies.floor_cost`, `Bodies.floor_costOffPi`) and for their regularized costs (`Mission.le_envelope_of_forall_le`). -/
theorem Bodies.hohmann_le_leg (B : Bodies V) (P : Mission V K ℝ) {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ}
    {limit : WithTop ℝ} (hδ : ∀ i j, i ≠ j → ∀ t d, P.Domain t d →
      ((Lambert.hohmannCost (B.radius i) (B.radius j) : ℝ) : WithTop ℝ) ≤ δ i j t d) (i j : Option V) (t t' : ℝ)
    (hij : i ≠ j) (h : (P.withCost δ limit).Leg i j t t') :
    Lambert.hohmannCost (B.radius i) (B.radius j) ≤ (P.withCost δ limit).cost i j t (t' - t) := by
  have hp := hδ i j hij t (t' - t) ⟨h.start_nonneg, by rw [add_sub_cancel]; exact h.le_horizon, h.durationMin_le,
    h.le_durationMax⟩
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 h.admissible.1
  have hc : (P.withCost δ limit).cost i j t (t' - t) = x := by simp [Mission.withCost, ← hx]
  rw [hc]
  rw [← hx] at hp
  exact WithTop.coe_le_coe.1 hp

/-- Cell prices raised to the Hohmann floor stay valid. -/
noncomputable def Bodies.raise {C : Type*} (B : Bodies V) (P : Mission V K ℝ)
    {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ} {limit : WithTop ℝ}
    (hδ : ∀ i j, i ≠ j → ∀ t d, P.Domain t d →
      ((Lambert.hohmannCost (B.radius i) (B.radius j) : ℝ) : WithTop ℝ) ≤ δ i j t d) (N : Cells C (P.withCost δ limit)) :
    Cells C (P.withCost δ limit) :=
  N.raise (fun i j => Lambert.hohmannCost (B.radius i) (B.radius j)) (B.hohmann_le_leg P hδ)

end VRP
