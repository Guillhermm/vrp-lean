import VrpLean.Hohmann
import Mathlib.Tactic.LinearCombination

/-!
# The Lambert cost lies above the Hohmann floor

The Lancaster-Blanchard form writes the arc between two positions through one unknown `x`. For every `x`, whether or
not it solves the time equation, the velocities at the two ends share the energy `-(1 - x ^ 2) / s` and the angular
momentum, and the conic launched from the first position passes through the second (`through`). So their burns respect
the Hohmann floor (`floor_each`, `floor`).

The transfer angle enters through the cosine `p` and the sine `q` of its half. Which `x` corresponds to a given
duration is the subject of `TimeOfFlight`.
-/

namespace VRP

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Two positions at radii `r₁` and `r₂`: half angle `(p, q)`, chord `c`, half perimeter `s` of the triangle they form
with the center, and square roots `m` of `r₁ * r₂` and `γ` of `s / 2`. -/
structure Chord (r₁ r₂ p q c s m γ : R) : Prop where
  pos₁ : 0 < r₁
  pos₂ : 0 < r₂
  half_nonneg : 0 ≤ q
  half : p ^ 2 + q ^ 2 = 1
  chord_pos : 0 < c
  chord : c ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * (p ^ 2 - q ^ 2)
  perimeter : 2 * s = r₁ + r₂ + c
  root_nonneg : 0 ≤ m
  root : m ^ 2 = r₁ * r₂
  scale_nonneg : 0 ≤ γ
  scale : γ ^ 2 = s / 2

namespace Lambert

/-- The velocity at the departure, in the Lancaster-Blanchard form with parameters `l`, `ρ`, `κ`. -/
def depart (r₁ γ l ρ κ x y : R) : State R where
  radial := γ * ((l * y - x) - ρ * (l * y + x)) / r₁
  along := γ * (κ * (y + l * x)) / r₁
  normal := 0

/-- The velocity at the arrival. -/
def arrive (r₂ γ l ρ κ x y : R) : State R where
  radial := -(γ * ((l * y - x) + ρ * (l * y + x)) / r₂)
  along := γ * (κ * (y + l * x)) / r₂
  normal := 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem speed_identity {l ρ κ x y : R} (hy : y ^ 2 = 1 - l ^ 2 * (1 - x ^ 2)) (hκ : κ ^ 2 = 1 - ρ ^ 2) :
    ((l * y - x) - ρ * (l * y + x)) ^ 2 + (κ * (y + l * x)) ^ 2 =
      2 * ((1 + l ^ 2) + ρ * (1 - l ^ 2)) - (1 - x ^ 2) * ((1 + l ^ 2) + ρ * (1 - l ^ 2)) ^ 2 := by
  have h : ((l * y - x) - ρ * (l * y + x)) ^ 2 + (κ * (y + l * x)) ^ 2 =
      (l ^ 2 * (1 - ρ) ^ 2 + κ ^ 2) * y ^ 2 + 2 * l * x * y * (κ ^ 2 - (1 - ρ ^ 2)) + (1 + ρ) ^ 2 * x ^ 2 +
        κ ^ 2 * l ^ 2 * x ^ 2 := by ring
  rw [h, hκ, hy]
  ring

variable {r₁ r₂ p q c s m γ x y : R}

theorem half_perimeter_pos (h : Chord r₁ r₂ p q c s m γ) : 0 < s := by
  linarith [h.perimeter, h.pos₁, h.pos₂, h.chord_pos]

theorem parameter_sq (h : Chord r₁ r₂ p q c s m γ) : (m * p / s) ^ 2 = 1 - c / s := by
  have hs := half_perimeter_pos h
  have hc : c = 2 * s - r₁ - r₂ := by linarith [h.perimeter]
  have hq : q ^ 2 = 1 - p ^ 2 := by linarith [h.half]
  have h1 := h.chord
  rw [hq, hc] at h1
  have h2 : r₁ * r₂ * p ^ 2 = s * (s - c) := by
    rw [hc]
    linarith
  rw [div_pow, mul_pow, h.root, h2]
  field_simp

theorem slope_sq (h : Chord r₁ r₂ p q c s m γ) : (2 * m * q / c) ^ 2 = 1 - ((r₁ - r₂) / c) ^ 2 := by
  have hc := h.chord_pos
  have hp : p ^ 2 = 1 - q ^ 2 := by linarith [h.half]
  have h1 := h.chord
  rw [hp] at h1
  have h2 : 4 * (r₁ * r₂) * q ^ 2 = c ^ 2 - (r₁ - r₂) ^ 2 := by linarith
  rw [div_pow, div_pow, show (2 * m * q) ^ 2 = 4 * m ^ 2 * q ^ 2 by ring, h.root, h2, sub_div,
    div_self (by positivity)]

/-- The size of the angular momentum. -/
def momentum (γ l κ x y : R) : R := γ * (κ * (y + l * x))

theorem momentum_nonneg (h : Chord r₁ r₂ p q c s m γ) (hy0 : 0 ≤ y)
    (hy : y ^ 2 = 1 - (m * p / s) ^ 2 * (1 - x ^ 2)) : 0 ≤ momentum γ (m * p / s) (2 * m * q / c) x y := by
  have hs := half_perimeter_pos h
  have hc := h.chord_pos
  have h1 : (m * p / s * x) ^ 2 ≤ y ^ 2 := by
    rw [hy, mul_pow]
    have := parameter_sq h
    have : 0 < c / s := div_pos hc hs
    linarith
  have h2 := (abs_le.1 (abs_le_of_sq_le_sq h1 hy0)).1
  have := h.root_nonneg
  have := h.half_nonneg
  exact mul_nonneg h.scale_nonneg (mul_nonneg (by positivity) (by linarith))

theorem depart_onArc (h : Chord r₁ r₂ p q c s m γ) (hy : y ^ 2 = 1 - (m * p / s) ^ 2 * (1 - x ^ 2)) :
    (depart r₁ γ (m * p / s) ((r₁ - r₂) / c) (2 * m * q / c) x y).OnArc (-(1 - x ^ 2) / s)
      (momentum γ (m * p / s) (2 * m * q / c) x y) r₁ := by
  have hs := half_perimeter_pos h
  have hc := h.chord_pos
  have hr := h.pos₁
  have hR : (1 + (m * p / s) ^ 2) + (r₁ - r₂) / c * (1 - (m * p / s) ^ 2) = 2 * r₁ / s := by
    rw [parameter_sq h]
    field_simp
    rw [show s + (s - c) = r₁ + r₂ by linarith [h.perimeter]]
    ring
  have hv := speed_identity hy (slope_sq h)
  rw [hR] at hv
  constructor
  · simp only [depart]
    rw [div_pow, div_pow, mul_pow, mul_pow γ, h.scale, ← add_div, ← mul_add, hv]
    field_simp
    ring
  · simp only [depart, momentum]
    field_simp
    ring

theorem arrive_onArc (h : Chord r₁ r₂ p q c s m γ) (hy : y ^ 2 = 1 - (m * p / s) ^ 2 * (1 - x ^ 2)) :
    (arrive r₂ γ (m * p / s) ((r₁ - r₂) / c) (2 * m * q / c) x y).OnArc (-(1 - x ^ 2) / s)
      (momentum γ (m * p / s) (2 * m * q / c) x y) r₂ := by
  have hs := half_perimeter_pos h
  have hc := h.chord_pos
  have hr := h.pos₂
  have hR : (1 + (m * p / s) ^ 2) + -((r₁ - r₂) / c) * (1 - (m * p / s) ^ 2) = 2 * r₂ / s := by
    rw [parameter_sq h]
    field_simp
    rw [show s + (s - c) = r₁ + r₂ by linarith [h.perimeter]]
    ring
  have hv := speed_identity (ρ := -((r₁ - r₂) / c)) (κ := 2 * m * q / c) hy
    ((slope_sq h).trans (by rw [neg_sq]))
  rw [hR, neg_mul, sub_neg_eq_add] at hv
  constructor
  · simp only [arrive]
    rw [neg_sq, div_pow, div_pow, mul_pow, mul_pow γ, h.scale, ← add_div, ← mul_add, hv]
    field_simp
    ring
  · simp only [arrive, momentum]
    field_simp
    ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem core {l ρ : R} (hy : y ^ 2 = 1 - l ^ 2 * (1 - x ^ 2)) :
    (y + l * x) ^ 2 * ((1 - l ^ 2) + ρ * (1 + l ^ 2)) =
      ((1 + l ^ 2) + ρ * (1 - l ^ 2)) * (1 - l ^ 2) - 2 * l * (y + l * x) * ((l * y - x) - ρ * (l * y + x)) := by
  linear_combination ((1 + l ^ 2) + ρ * (1 - l ^ 2)) * hy

/-- The conic launched by `depart` passes through the second position. This is the equation `h ^ 2 / r = 1 + e cos θ` of
the conic at the arrival angle, with the double angle written in `p` and `q`. -/
theorem through (h : Chord r₁ r₂ p q c s m γ) (hy : y ^ 2 = 1 - (m * p / s) ^ 2 * (1 - x ^ 2)) :
    momentum γ (m * p / s) (2 * m * q / c) x y ^ 2 / r₂ =
      1 + (momentum γ (m * p / s) (2 * m * q / c) x y ^ 2 / r₁ - 1) * (p ^ 2 - q ^ 2) -
        momentum γ (m * p / s) (2 * m * q / c) x y *
          (depart r₁ γ (m * p / s) ((r₁ - r₂) / c) (2 * m * q / c) x y).radial * (2 * p * q) := by
  have hs := half_perimeter_pos h
  have hc := h.chord_pos
  have h1 := h.pos₁
  have h2 := h.pos₂
  have hl := parameter_sq h
  have hco := core (ρ := (r₁ - r₂) / c) hy
  have hmp : m * p = m * p / s * s := by field_simp
  have hρ : r₁ - r₂ = (r₁ - r₂) / c * c := by field_simp
  simp only [momentum, depart]
  generalize hL : m * p / s = l at *
  generalize hP : (r₁ - r₂) / c = ρ at *
  generalize hA : (l * y - x) - ρ * (l * y + x) = A at *
  generalize hw : y + l * x = w at *
  have hcD : c = s * (1 - l ^ 2) := by rw [hl]; field_simp; ring
  have h12 : r₁ + r₂ = s * (1 + l ^ 2) := by linarith [h.perimeter]
  have hr : 2 * r₁ = s * ((1 + l ^ 2) + ρ * (1 - l ^ 2)) := by linear_combination h12 + hρ + ρ * hcD
  have key : 2 * (s * w ^ 2 * (r₁ - r₂ * (p ^ 2 - q ^ 2)) * r₁) = 2 * (c ^ 2 * r₁ - l * s ^ 2 * c * w * A) := by
    have e : 2 * (r₁ * (r₁ - r₂ * (p ^ 2 - q ^ 2))) = c * (s * ((1 - l ^ 2) + ρ * (1 + l ^ 2))) := by
      linear_combination -h.chord + (r₁ + r₂) * hρ + ρ * c * h12 + c * hcD
    linear_combination s * w ^ 2 * e + s ^ 2 * c * hco - c ^ 2 * hr - c * s * ((1 + l ^ 2) + ρ * (1 - l ^ 2)) * hcD
  have hk := h.half
  have hg := h.scale
  have hm := h.root
  have t1 : (γ * (2 * m * q / c * w)) ^ 2 = 2 * s * (r₁ * r₂) * q ^ 2 * w ^ 2 / c ^ 2 := by
    rw [← hm, mul_pow, hg]; field_simp
  have t2 : γ * (2 * m * q / c * w) * (γ * A / r₁) * (2 * p * q) = 2 * l * s ^ 2 * q ^ 2 * w * A / (c * r₁) := by
    rw [show γ * (2 * m * q / c * w) * (γ * A / r₁) * (2 * p * q) = γ ^ 2 * (m * p) * (4 * q ^ 2 * w * A / (c * r₁)) by
      field_simp; ring, hg, hmp]
    ring
  rw [t1, t2]
  field_simp
  linear_combination q ^ 2 * key + c ^ 2 * r₁ * hk

/-- Each burn is at least the corresponding one of the Hohmann transfer, for every value of `x`. -/
theorem floor_each (h : Chord r₁ r₂ p q c s m γ) (hy0 : 0 ≤ y) (hy : y ^ 2 = 1 - (m * p / s) ^ 2 * (1 - x ^ 2))
    {s₁ s₂ g : R} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h₁ : s₁ ^ 2 = 1 / r₁) (h₂ : s₂ ^ 2 = 1 / r₂) (hg : 0 ≤ g)
    (hg2 : g ^ 2 = 2 * r₁ * r₂ / (r₁ + r₂)) :
    (g / r₁ - s₁) ^ 2 ≤ (depart r₁ γ (m * p / s) ((r₁ - r₂) / c) (2 * m * q / c) x y).burnSq s₁ ∧
      (g / r₂ - s₂) ^ 2 ≤ (arrive r₂ γ (m * p / s) ((r₁ - r₂) / c) (2 * m * q / c) x y).burnSq s₂ := by
  have hm := momentum_nonneg h hy0 hy
  rcases le_total r₁ r₂ with hr | hr
  · have o : Orbits r₁ r₂ s₁ s₂ g := ⟨h.pos₁, hr, hs₁, hs₂, h₁, h₂, hg, hg2⟩
    refine ⟨State.floor_inner o hm (depart_onArc h hy) (arrive_onArc h hy), ?_⟩
    rw [← neg_sq, neg_sub]
    exact State.floor_outer o hm (depart_onArc h hy) (arrive_onArc h hy)
  · have o : Orbits r₂ r₁ s₂ s₁ g := ⟨h.pos₂, hr, hs₂, hs₁, h₂, h₁, hg, by rw [hg2]; ring⟩
    refine ⟨?_, State.floor_inner o hm (arrive_onArc h hy) (depart_onArc h hy)⟩
    rw [← neg_sq, neg_sub]
    exact State.floor_outer o hm (arrive_onArc h hy) (depart_onArc h hy)

/-- Equal radii at angle zero are excluded: the two positions would coincide. -/
theorem no_coincidence : ¬ Chord r₁ r₁ p 0 c s m γ := by
  intro h
  have h1 := h.chord
  have h2 := h.half
  have h3 : p ^ 2 = 1 := by linarith
  rw [h3] at h1
  have := pow_pos h.chord_pos 2
  linarith

/-- The two burns together cost at least the Hohmann transfer. -/
theorem floor (h : Chord r₁ r₂ p q c s m γ) (hy0 : 0 ≤ y) (hy : y ^ 2 = 1 - (m * p / s) ^ 2 * (1 - x ^ 2))
    {s₁ s₂ g : R} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h₁ : s₁ ^ 2 = 1 / r₁) (h₂ : s₂ ^ 2 = 1 / r₂) (hg : 0 ≤ g)
    (hg2 : g ^ 2 = 2 * r₁ * r₂ / (r₁ + r₂)) {b₁ b₂ : R} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (e₁ : b₁ ^ 2 = (depart r₁ γ (m * p / s) ((r₁ - r₂) / c) (2 * m * q / c) x y).burnSq s₁)
    (e₂ : b₂ ^ 2 = (arrive r₂ γ (m * p / s) ((r₁ - r₂) / c) (2 * m * q / c) x y).burnSq s₂) :
    |g / r₁ - s₁| + |g / r₂ - s₂| ≤ b₁ + b₂ := by
  have h' := floor_each h hy0 hy hs₁ hs₂ h₁ h₂ hg hg2
  rw [← e₁, ← e₂] at h'
  exact add_le_add (abs_le_of_sq_le_sq h'.1 hb₁) (abs_le_of_sq_le_sq h'.2 hb₂)

end Lambert

end VRP
