import VrpLean.Lambert
import VrpLean.TimeOfFlight

/-!
# The transfer cost between two circular orbits

`transferCost r₁ r₂ φ d` is the function `G` of the interplanetary paper: the two burns of the Lambert form for a
transfer of angle `φ` and duration `d` between circular orbits, with gravitational parameter 1. The unknown of the form
is the root of the time equation. The cost is at least that of the Hohmann transfer (`hohmann_le_transferCost`).
-/

open Real Set

namespace VRP.Lambert

section Geometry

variable (r₁ r₂ φ : ℝ)

noncomputable def chord : ℝ := √(r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * cos φ)

noncomputable def halfPerimeter : ℝ := (r₁ + r₂ + chord r₁ r₂ φ) / 2

/-- The parameter `λ` of the form. -/
noncomputable def angleParameter : ℝ := √(r₁ * r₂) * cos (φ / 2) / halfPerimeter r₁ r₂ φ

/-- The unknown of the form for the duration `d`: the root of the time equation. It has no meaning for `d ≤ 0`. -/
noncomputable def unknown (d : ℝ) : ℝ :=
  Classical.epsilon fun x => -1 < x ∧ Tof.TF x (angleParameter r₁ r₂ φ) = √(2 / halfPerimeter r₁ r₂ φ ^ 3) * d

/-- The velocity at the departure. -/
noncomputable def departure (d : ℝ) : State ℝ :=
  depart r₁ √(halfPerimeter r₁ r₂ φ / 2) (angleParameter r₁ r₂ φ) ((r₁ - r₂) / chord r₁ r₂ φ)
    (2 * √(r₁ * r₂) * sin (φ / 2) / chord r₁ r₂ φ) (unknown r₁ r₂ φ d)
    (Tof.Y (unknown r₁ r₂ φ d) (angleParameter r₁ r₂ φ))

/-- The velocity at the arrival. -/
noncomputable def arrival (d : ℝ) : State ℝ :=
  arrive r₂ √(halfPerimeter r₁ r₂ φ / 2) (angleParameter r₁ r₂ φ) ((r₁ - r₂) / chord r₁ r₂ φ)
    (2 * √(r₁ * r₂) * sin (φ / 2) / chord r₁ r₂ φ) (unknown r₁ r₂ φ d)
    (Tof.Y (unknown r₁ r₂ φ d) (angleParameter r₁ r₂ φ))

/-- The sum of the two burns. -/
noncomputable def transferCost (d : ℝ) : ℝ :=
  √((departure r₁ r₂ φ d).burnSq (1 / √r₁)) + √((arrival r₁ r₂ φ d).burnSq (1 / √r₂))

/-- The cost of the Hohmann transfer. -/
noncomputable def hohmannCost : ℝ :=
  |√(2 * r₁ * r₂ / (r₁ + r₂)) / r₁ - 1 / √r₁| + |√(2 * r₁ * r₂ / (r₁ + r₂)) / r₂ - 1 / √r₂|

end Geometry

variable {r₁ r₂ φ d : ℝ}

section

variable (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂)
include h1 h2 hne

theorem radicand_pos (φ : ℝ) : 0 < r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * cos φ := by
  have := mul_le_mul_of_nonneg_left (cos_le_one φ) (by positivity : 0 ≤ 2 * r₁ * r₂)
  have := pow_pos (abs_pos.2 (sub_ne_zero.2 hne)) 2
  rw [sq_abs] at this
  linarith [sub_sq r₁ r₂]

theorem isChord_abs (φ : ℝ) : Chord r₁ r₂ (cos (φ / 2)) |sin (φ / 2)| (chord r₁ r₂ φ) (halfPerimeter r₁ r₂ φ)
    √(r₁ * r₂) √(halfPerimeter r₁ r₂ φ / 2) := by
  have hrad := radicand_pos h1 h2 hne φ
  have hc : 0 < chord r₁ r₂ φ := sqrt_pos.2 hrad
  have hs : 0 < halfPerimeter r₁ r₂ φ := by unfold halfPerimeter; linarith
  exact {
    pos₁ := h1
    pos₂ := h2
    half_nonneg := abs_nonneg _
    half := by rw [sq_abs]; exact cos_sq_add_sin_sq _
    chord_pos := hc
    chord := by rw [sq_abs, chord, sq_sqrt hrad.le, ← cos_two_mul', mul_div_cancel₀ φ two_ne_zero]
    perimeter := by unfold halfPerimeter; ring
    root_nonneg := sqrt_nonneg _
    root := sq_sqrt (by positivity)
    scale_nonneg := sqrt_nonneg _
    scale := sq_sqrt (by positivity) }

theorem chord_isChord (hφ : φ ∈ Icc 0 (2 * π)) :
    Chord r₁ r₂ (cos (φ / 2)) (sin (φ / 2)) (chord r₁ r₂ φ) (halfPerimeter r₁ r₂ φ) √(r₁ * r₂)
      √(halfPerimeter r₁ r₂ φ / 2) := by
  have h := isChord_abs h1 h2 hne φ
  rwa [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2]))] at h

theorem param_sq (φ : ℝ) : angleParameter r₁ r₂ φ ^ 2 = 1 - chord r₁ r₂ φ / halfPerimeter r₁ r₂ φ :=
  parameter_sq (isChord_abs h1 h2 hne φ)

theorem param_mem (φ : ℝ) : angleParameter r₁ r₂ φ ∈ Ioo (-1 : ℝ) 1 := by
  have h := isChord_abs h1 h2 hne φ
  have := div_pos h.chord_pos (half_perimeter_pos h)
  exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by rw [param_sq h1 h2 hne]; linarith))

/-- The unknown is the one root of the time equation. -/
theorem unknown_spec (φ : ℝ) (hd : 0 < d) : -1 < unknown r₁ r₂ φ d ∧
    Tof.TF (unknown r₁ r₂ φ d) (angleParameter r₁ r₂ φ) = √(2 / halfPerimeter r₁ r₂ φ ^ 3) * d := by
  have hl := param_mem h1 h2 hne φ
  have hs := half_perimeter_pos (isChord_abs h1 h2 hne φ)
  exact Classical.epsilon_spec (Tof.existsUnique_root hl.1 hl.2 (by positivity)).exists

end

/-- Each burn is at least that of the Hohmann transfer. -/
theorem hohmann_le_burns (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂) (hφ : φ ∈ Icc 0 (2 * π)) :
    (√(2 * r₁ * r₂ / (r₁ + r₂)) / r₁ - 1 / √r₁) ^ 2 ≤ (departure r₁ r₂ φ d).burnSq (1 / √r₁) ∧
      (√(2 * r₁ * r₂ / (r₁ + r₂)) / r₂ - 1 / √r₂) ^ 2 ≤ (arrival r₁ r₂ φ d).burnSq (1 / √r₂) :=
  floor_each (chord_isChord h1 h2 hne hφ) (sqrt_nonneg _) (Tof.Y_sq (Tof.sq_lt_of_mem (param_mem h1 h2 hne φ)).le)
    (by positivity) (by positivity) (by rw [div_pow, one_pow, sq_sqrt h1.le]) (by rw [div_pow, one_pow, sq_sqrt h2.le])
    (sqrt_nonneg _) (sq_sqrt (by positivity))

/-- The transfer cost is at least that of the Hohmann transfer, for every angle and duration. -/
theorem hohmann_le_transferCost (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂) (hφ : φ ∈ Icc 0 (2 * π)) :
    hohmannCost r₁ r₂ ≤ transferCost r₁ r₂ φ d := by
  have h := hohmann_le_burns (d := d) h1 h2 hne hφ
  exact add_le_add (abs_le_sqrt h.1) (abs_le_sqrt h.2)

/-- The floor is zero between equal radii. -/
theorem hohmannCost_self {r : ℝ} (h : 0 < r) : hohmannCost r r = 0 := by
  have e : 2 * r * r / (r + r) = r := by field_simp; ring
  have : √r / r = 1 / √r := by
    have := sqrt_pos.2 h
    rw [div_eq_div_iff h.ne' this.ne', one_mul, mul_self_sqrt h.le]
  simp [hohmannCost, e, this]

end VRP.Lambert
