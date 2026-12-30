import VrpLean.Hohmann

/-!
# The Lambert cost lies above the Hohmann floor

The Lancaster-Blanchard form writes the arc between two positions through one unknown `x`. For every `x`, whether or
not it solves the time equation, the velocities given by the form are those of an arc with energy `-(1 - x ^ 2) / s`,
so their burns respect the Hohmann floor (`Lambert.floor`).

The transfer angle enters through the cosine `p` and the sine `q` of its half. Which `x` corresponds to a given
duration, and that the form describes the actual arc, are not treated here.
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

/-- The two burns of the Lambert form, from an orbit of radius `r₁` to one of radius `r₂`, cost at least the Hohmann
transfer, for every value of `x`. -/
theorem floor (h : Chord r₁ r₂ p q c s m γ) (hy0 : 0 ≤ y) (hy : y ^ 2 = 1 - (m * p / s) ^ 2 * (1 - x ^ 2))
    {s₁ s₂ g : R} (ho : if r₁ ≤ r₂ then Orbits r₁ r₂ s₁ s₂ g else Orbits r₂ r₁ s₂ s₁ g) {b₁ b₂ : R} (h₁ : 0 ≤ b₁)
    (h₂ : 0 ≤ b₂) (hb₁ : b₁ ^ 2 = (depart r₁ γ (m * p / s) ((r₁ - r₂) / c) (2 * m * q / c) x y).burnSq s₁)
    (hb₂ : b₂ ^ 2 = (arrive r₂ γ (m * p / s) ((r₁ - r₂) / c) (2 * m * q / c) x y).burnSq s₂) :
    |g / r₁ - s₁| + |g / r₂ - s₂| ≤ b₁ + b₂ := by
  have hm := momentum_nonneg h hy0 hy
  split_ifs at ho
  · exact State.floor_total ho hm (depart_onArc h hy) (arrive_onArc h hy) h₁ h₂ hb₁ hb₂
  · linarith [State.floor_total ho hm (arrive_onArc h hy) (depart_onArc h hy) h₂ h₁ hb₂ hb₁]

end Lambert

end VRP
