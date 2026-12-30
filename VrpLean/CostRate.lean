import VrpLean.BoxBound
import VrpLean.LambertCost
import VrpLean.RootRate

/-!
# How fast the transfer cost changes

The cost is differentiable in the angle and the duration, with the closed formulas `rateAngle` and `rateDuration`
(`hasDerivAt_transferCost`). Bounds on the two rates over a box give the bound of the box: from samples
(`le_transferCost`) or, keeping the signs, from one point (`exists_rates`). Two evaluations of the time of flight enclose
the unknown over the box (`unknown_mem`).
-/

open Real Set Filter Topology

namespace VRP.Lambert

/-- The rate of one burn when the quantities of the form move at the primed rates: (G3) and (G4) of the paper. -/
noncomputable def burnRate (r v γ l ρ κ x γ' l' ρ' κ' x' : ℝ) : ℝ :=
  let y := Tof.Y x l
  let y' := (l ^ 2 * x * x' - l * (1 - x ^ 2) * l') / y
  let a := l * y - x
  let b := l * y + x
  let w := y + l * x
  let a' := l' * y + l * y' - x'
  let b' := l' * y + l * y' + x'
  let w' := y' + l' * x + l * x'
  let V := γ * (a - ρ * b) / r
  let W := γ * (κ * w) / r
  let V' := (γ' * (a - ρ * b) + γ * (a' - ρ' * b - ρ * b')) / r
  let W' := (γ' * (κ * w) + γ * (κ' * w + κ * w')) / r
  (V * V' + (W - v) * W') / √(V ^ 2 + (W - v) ^ 2)

theorem hasDerivAt_Y_comp {l x : ℝ → ℝ} {θ l' x' : ℝ} (hl : HasDerivAt l l' θ) (hx : HasDerivAt x x' θ)
    (h : l θ ^ 2 < 1) : HasDerivAt (fun z => Tof.Y (x z) (l z))
      ((l θ ^ 2 * x θ * x' - l θ * (1 - x θ ^ 2) * l') / Tof.Y (x θ) (l θ)) θ := by
  have h0 : 1 - l θ ^ 2 * (1 - x θ ^ 2) ≠ 0 := by rw [← Tof.Y_sq h.le]; exact (pow_pos (Tof.Y_pos h) 2).ne'
  have h1 := (((hl.fun_pow 2).fun_mul ((hx.fun_pow 2).const_sub 1)).const_sub 1).sqrt h0
  refine HasDerivAt.congr_deriv (f := fun z => Tof.Y (x z) (l z)) h1 ?_
  change _ / (2 * Tof.Y (x θ) (l θ)) = _
  have := (Tof.Y_pos (x := x θ) h).ne'
  field_simp
  norm_num
  ring

theorem hasDerivAt_norm {V W : ℝ → ℝ} {θ V' W' : ℝ} (hV : HasDerivAt V V' θ) (hW : HasDerivAt W W' θ)
    (h : V θ ^ 2 + W θ ^ 2 + 0 ^ 2 ≠ 0) :
    HasDerivAt (fun z => √(V z ^ 2 + W z ^ 2 + 0 ^ 2)) ((V θ * V' + W θ * W') / √(V θ ^ 2 + W θ ^ 2)) θ := by
  refine ((((hV.fun_pow 2).fun_add (hW.fun_pow 2)).add_const (0 ^ 2)).sqrt h).congr_deriv ?_
  rw [zero_pow two_ne_zero, add_zero] at *
  have := sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) h.symm)
  field_simp
  norm_num
  ring

theorem hasDerivAt_burn {γ l ρ κ x : ℝ → ℝ} {θ γ' l' ρ' κ' x' : ℝ} (hγ : HasDerivAt γ γ' θ) (hl : HasDerivAt l l' θ)
    (hρ : HasDerivAt ρ ρ' θ) (hκ : HasDerivAt κ κ' θ) (hx : HasDerivAt x x' θ) (h : l θ ^ 2 < 1) (r v : ℝ)
    (hB : (depart r (γ θ) (l θ) (ρ θ) (κ θ) (x θ) (Tof.Y (x θ) (l θ))).burnSq v ≠ 0) :
    HasDerivAt (fun z => √((depart r (γ z) (l z) (ρ z) (κ z) (x z) (Tof.Y (x z) (l z))).burnSq v))
      (burnRate r v (γ θ) (l θ) (ρ θ) (κ θ) (x θ) γ' l' ρ' κ' x') θ := by
  have hy := hasDerivAt_Y_comp hl hx h
  simp only [depart, State.burnSq] at hB ⊢
  have ha := (hl.fun_mul hy).fun_sub hx
  have hb := (hl.fun_mul hy).fun_add hx
  have hw := hy.fun_add (hl.fun_mul hx)
  have hV := (hγ.fun_mul (ha.fun_sub (hρ.fun_mul hb))).div_const r
  have hW := ((hγ.fun_mul (hκ.fun_mul hw)).div_const r).sub_const v
  refine (hasDerivAt_norm hV hW hB).congr_deriv ?_
  simp only [burnRate]
  congr 5
  all_goals ring

theorem arrive_burnSq (r γ l ρ κ x y v : ℝ) :
    (arrive r γ l ρ κ x y).burnSq v = (depart r γ l (-ρ) κ x y).burnSq v := by
  simp only [arrive, depart, State.burnSq]
  ring

/-- The parameter `ρ` of the form. -/
noncomputable def skew (r₁ r₂ φ : ℝ) : ℝ := (r₁ - r₂) / chord r₁ r₂ φ

/-- The parameter `κ` of the form. -/
noncomputable def slope (r₁ r₂ φ : ℝ) : ℝ := 2 * √(r₁ * r₂) * sin (φ / 2) / chord r₁ r₂ φ

/-- The parameter `γ` of the form. -/
noncomputable def scale (r₁ r₂ φ : ℝ) : ℝ := √(halfPerimeter r₁ r₂ φ / 2)

/-- The normalized duration. -/
noncomputable def time (r₁ r₂ φ d : ℝ) : ℝ := √(2 / halfPerimeter r₁ r₂ φ ^ 3) * d

section

variable {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂)
include h1 h2 hne

theorem kappa_sq (φ : ℝ) : slope r₁ r₂ φ ^ 2 = 1 - skew r₁ r₂ φ ^ 2 := by
  have := slope_sq (isChord_abs h1 h2 hne φ)
  rw [← skew] at this
  rw [← this, slope, div_pow, div_pow, mul_pow, mul_pow _ |sin (φ / 2)|, sq_abs]

/-- The rates of the geometry, as in the paper. -/
theorem hasDerivAt_chord (φ : ℝ) : HasDerivAt (chord r₁ r₂)
    (angleParameter r₁ r₂ φ * slope r₁ r₂ φ * halfPerimeter r₁ r₂ φ) φ := by
  have hr := radicand_pos h1 h2 hne φ
  have h := isChord_abs h1 h2 hne φ
  have hc := h.chord_pos.ne'
  have hs := (half_perimeter_pos h).ne'
  refine HasDerivAt.congr_deriv (f := chord r₁ r₂)
    ((((hasDerivAt_cos φ).const_mul (2 * r₁ * r₂)).const_sub (r₁ ^ 2 + r₂ ^ 2)).sqrt hr.ne') ?_
  change _ / (2 * chord r₁ r₂ φ) = _
  have h4 : sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by rw [← sin_two_mul, mul_div_cancel₀ φ two_ne_zero]
  rw [h4, angleParameter, slope]
  field_simp
  linear_combination (-(sin (φ / 2) * cos (φ / 2))) * h.root

theorem hasDerivAt_half (φ : ℝ) : HasDerivAt (halfPerimeter r₁ r₂)
    (angleParameter r₁ r₂ φ * slope r₁ r₂ φ * halfPerimeter r₁ r₂ φ / 2) φ :=
  ((hasDerivAt_chord h1 h2 hne φ).const_add (r₁ + r₂)).div_const 2

theorem hasDerivAt_param (φ : ℝ) : HasDerivAt (angleParameter r₁ r₂)
    (-(slope r₁ r₂ φ * chord r₁ r₂ φ / (4 * halfPerimeter r₁ r₂ φ)) -
      angleParameter r₁ r₂ φ ^ 2 * slope r₁ r₂ φ / 2) φ := by
  have h := isChord_abs h1 h2 hne φ
  have hc := h.chord_pos.ne'
  have hs := (half_perimeter_pos h).ne'
  have hh : HasDerivAt (fun φ : ℝ => φ / 2) (1 / 2) φ := (hasDerivAt_id φ).div_const 2
  refine HasDerivAt.congr_deriv (f := angleParameter r₁ r₂)
    ((((hasDerivAt_cos (φ / 2)).comp φ hh).const_mul √(r₁ * r₂)).fun_div (hasDerivAt_half h1 h2 hne φ) hs) ?_
  simp only [Function.comp, angleParameter, slope]
  field_simp
  ring

theorem hasDerivAt_skew (φ : ℝ) : HasDerivAt (skew r₁ r₂)
    (-(skew r₁ r₂ φ * angleParameter r₁ r₂ φ * slope r₁ r₂ φ * halfPerimeter r₁ r₂ φ / chord r₁ r₂ φ)) φ := by
  have hc := (isChord_abs h1 h2 hne φ).chord_pos.ne'
  refine HasDerivAt.congr_deriv (f := skew r₁ r₂)
    ((hasDerivAt_const φ (r₁ - r₂)).fun_div (hasDerivAt_chord h1 h2 hne φ) hc) ?_
  simp only [skew]
  field_simp
  ring

theorem hasDerivAt_slope (φ : ℝ) : HasDerivAt (slope r₁ r₂)
    (skew r₁ r₂ φ ^ 2 * angleParameter r₁ r₂ φ * halfPerimeter r₁ r₂ φ / chord r₁ r₂ φ) φ := by
  have h := isChord_abs h1 h2 hne φ
  have hc := h.chord_pos.ne'
  have hs := (half_perimeter_pos h).ne'
  have hh : HasDerivAt (fun φ : ℝ => φ / 2) (1 / 2) φ := (hasDerivAt_id φ).div_const 2
  refine HasDerivAt.congr_deriv (f := slope r₁ r₂)
    ((((hasDerivAt_sin (φ / 2)).comp φ hh).const_mul (2 * √(r₁ * r₂))).fun_div (hasDerivAt_chord h1 h2 hne φ) hc) ?_
  rw [show skew r₁ r₂ φ ^ 2 = 1 - slope r₁ r₂ φ ^ 2 by rw [kappa_sq h1 h2 hne]; ring]
  simp only [Function.comp, angleParameter, slope]
  field_simp

theorem scale_pos (φ : ℝ) : 0 < scale r₁ r₂ φ :=
  sqrt_pos.2 (half_pos (half_perimeter_pos (isChord_abs h1 h2 hne φ)))

theorem hasDerivAt_scale (φ : ℝ) : HasDerivAt (scale r₁ r₂)
    (angleParameter r₁ r₂ φ * slope r₁ r₂ φ * halfPerimeter r₁ r₂ φ / (8 * scale r₁ r₂ φ)) φ := by
  have hs := half_perimeter_pos (isChord_abs h1 h2 hne φ)
  refine HasDerivAt.congr_deriv (f := scale r₁ r₂)
    (((hasDerivAt_half h1 h2 hne φ).div_const 2).sqrt (half_pos hs).ne') ?_
  change _ / (2 * scale r₁ r₂ φ) = _
  have := (scale_pos h1 h2 hne φ).ne'
  field_simp
  norm_num

theorem hasDerivAt_time (φ : ℝ) : HasDerivAt (fun φ => √(2 / halfPerimeter r₁ r₂ φ ^ 3))
    (-(3 / 4 * angleParameter r₁ r₂ φ * slope r₁ r₂ φ * √(2 / halfPerimeter r₁ r₂ φ ^ 3))) φ := by
  have hs := half_perimeter_pos (isChord_abs h1 h2 hne φ)
  have h0 : 0 < 2 / halfPerimeter r₁ r₂ φ ^ 3 := by positivity
  refine (((hasDerivAt_const φ (2 : ℝ)).fun_div ((hasDerivAt_half h1 h2 hne φ).fun_pow 3) (by positivity)).sqrt
    h0.ne').congr_deriv ?_
  have hk := sqrt_pos.2 h0
  have hk2 := sq_sqrt h0.le
  generalize √(2 / halfPerimeter r₁ r₂ φ ^ 3) = k at *
  rw [div_eq_iff (by positivity)]
  have : k * k = 2 / halfPerimeter r₁ r₂ φ ^ 3 := by rw [← hk2]; ring
  rw [show -(3 / 4 * angleParameter r₁ r₂ φ * slope r₁ r₂ φ * k) * (2 * k) =
    -(3 / 2 * angleParameter r₁ r₂ φ * slope r₁ r₂ φ) * (k * k) by ring, this]
  field_simp
  norm_num
  ring

end

/-- The derivative of the unknown in the angle. -/
noncomputable def unknownAngle (r₁ r₂ φ d : ℝ) : ℝ :=
  let l := angleParameter r₁ r₂ φ
  let κ := slope r₁ r₂ φ
  let x := unknown r₁ r₂ φ d
  (-(3 / 4 * l * κ * time r₁ r₂ φ d) + 2 * l ^ 2 / Tof.Y x l *
    (-(κ * chord r₁ r₂ φ / (4 * halfPerimeter r₁ r₂ φ)) - l ^ 2 * κ / 2)) / Tof.TFx x l

/-- The derivative of the unknown in the duration. -/
noncomputable def unknownDuration (r₁ r₂ φ d : ℝ) : ℝ :=
  √(2 / halfPerimeter r₁ r₂ φ ^ 3) / Tof.TFx (unknown r₁ r₂ φ d) (angleParameter r₁ r₂ φ)

/-- The derivative of the cost in the angle, by the closed formulas of the paper. -/
noncomputable def rateAngle (r₁ r₂ φ d : ℝ) : ℝ :=
  let c := chord r₁ r₂ φ
  let s := halfPerimeter r₁ r₂ φ
  let l := angleParameter r₁ r₂ φ
  let ρ := skew r₁ r₂ φ
  let κ := slope r₁ r₂ φ
  let γ := scale r₁ r₂ φ
  let x := unknown r₁ r₂ φ d
  let l' := -(κ * c / (4 * s)) - l ^ 2 * κ / 2
  let ρ' := -(ρ * l * κ * s / c)
  let κ' := ρ ^ 2 * l * s / c
  let γ' := l * κ * s / (8 * γ)
  let x' := unknownAngle r₁ r₂ φ d
  burnRate r₁ (1 / √r₁) γ l ρ κ x γ' l' ρ' κ' x' + burnRate r₂ (1 / √r₂) γ l (-ρ) κ x γ' l' (-ρ') κ' x'

/-- The derivative of the cost in the duration. -/
noncomputable def rateDuration (r₁ r₂ φ d : ℝ) : ℝ :=
  let l := angleParameter r₁ r₂ φ
  let ρ := skew r₁ r₂ φ
  let κ := slope r₁ r₂ φ
  let γ := scale r₁ r₂ φ
  let x := unknown r₁ r₂ φ d
  let x' := unknownDuration r₁ r₂ φ d
  burnRate r₁ (1 / √r₁) γ l ρ κ x 0 0 0 0 x' + burnRate r₂ (1 / √r₂) γ l (-ρ) κ x 0 0 0 0 x'

theorem burnRate_linear (r v γ l ρ κ x γ' l' ρ' κ' x₁ x₂ p q : ℝ) :
    burnRate r v γ l ρ κ x (γ' * p) (l' * p) (ρ' * p) (κ' * p) (p * x₁ + q * x₂) =
      p * burnRate r v γ l ρ κ x γ' l' ρ' κ' x₁ + q * burnRate r v γ l ρ κ x 0 0 0 0 x₂ := by
  simp only [burnRate]
  ring

theorem transferCost_eq (r₁ r₂ φ d : ℝ) : transferCost r₁ r₂ φ d =
    √((depart r₁ (scale r₁ r₂ φ) (angleParameter r₁ r₂ φ) (skew r₁ r₂ φ) (slope r₁ r₂ φ) (unknown r₁ r₂ φ d)
      (Tof.Y (unknown r₁ r₂ φ d) (angleParameter r₁ r₂ φ))).burnSq (1 / √r₁)) +
    √((depart r₂ (scale r₁ r₂ φ) (angleParameter r₁ r₂ φ) (-skew r₁ r₂ φ) (slope r₁ r₂ φ) (unknown r₁ r₂ φ d)
      (Tof.Y (unknown r₁ r₂ φ d) (angleParameter r₁ r₂ φ))).burnSq (1 / √r₂)) := by
  rw [← arrive_burnSq]
  rfl

theorem hohmann_burn_ne {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂) :
    0 < (√(2 * r₁ * r₂ / (r₁ + r₂)) / r₁ - 1 / √r₁) ^ 2 := by
  have hq := sqrt_pos.2 h1
  have h0 : 0 ≤ 2 * r₁ * r₂ / (r₁ + r₂) := by positivity
  refine lt_of_le_of_ne (sq_nonneg _) fun h => hne ?_
  have h3 : √(2 * r₁ * r₂ / (r₁ + r₂)) / r₁ = 1 / √r₁ := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h.symm)
  have h4 := congrArg (· ^ 2) h3
  simp only [div_pow, sq_sqrt h0, sq_sqrt h1.le, one_pow] at h4
  field_simp at h4
  linarith

/-- The cost is differentiable along any curve of angles and durations. -/
theorem hasDerivAt_transferCost {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂) {P D : ℝ → ℝ} {θ P' D' : ℝ}
    (hP : HasDerivAt P P' θ) (hD : HasDerivAt D D' θ) (hφ : P θ ∈ Icc 0 (2 * π)) (hd : 0 < D θ) :
    HasDerivAt (fun z => transferCost r₁ r₂ (P z) (D z))
      (P' * rateAngle r₁ r₂ (P θ) (D θ) + D' * rateDuration r₁ r₂ (P θ) (D θ)) θ := by
  have hl := (hasDerivAt_param h1 h2 hne (P θ)).comp θ hP
  have hγ := (hasDerivAt_scale h1 h2 hne (P θ)).comp θ hP
  have hρ := (hasDerivAt_skew h1 h2 hne (P θ)).comp θ hP
  have hκ := (hasDerivAt_slope h1 h2 hne (P θ)).comp θ hP
  have hT := ((hasDerivAt_time h1 h2 hne (P θ)).comp θ hP).fun_mul hD
  have hx := Tof.hasDerivAt_root (X := fun z => unknown r₁ r₂ (P z) (D z)) hl hT (param_mem h1 h2 hne _) (by
    filter_upwards [hD.continuousAt.eventually (lt_mem_nhds hd)] with z hz
    exact unknown_spec h1 h2 hne (P z) hz)
  have hx' : HasDerivAt (fun z => unknown r₁ r₂ (P z) (D z))
      (P' * unknownAngle r₁ r₂ (P θ) (D θ) + D' * unknownDuration r₁ r₂ (P θ) (D θ)) θ := by
    refine hx.congr_deriv ?_
    simp only [Function.comp, unknownAngle, unknownDuration, time]
    ring
  have hB := hohmann_le_burns (d := D θ) h1 h2 hne hφ
  have hm := Tof.sq_lt_of_mem (param_mem h1 h2 hne (P θ))
  have hB1 := ((hohmann_burn_ne h1 h2 hne).trans_le hB.1).ne'
  have hB2 : (arrival r₁ r₂ (P θ) (D θ)).burnSq (1 / √r₂) ≠ 0 := by
    have := hohmann_burn_ne h2 h1 hne.symm
    rw [mul_right_comm, add_comm r₂ r₁] at this
    exact (this.trans_le hB.2).ne'
  rw [arrival, arrive_burnSq] at hB2
  have b1 := hasDerivAt_burn hγ hl hρ hκ hx' hm r₁ (1 / √r₁) hB1
  have b2 := hasDerivAt_burn hγ hl hρ.fun_neg hκ hx' hm r₂ (1 / √r₂) hB2
  have e : (fun z => transferCost r₁ r₂ (P z) (D z)) = _ := funext fun z => transferCost_eq r₁ r₂ (P z) (D z)
  rw [e]
  refine (b1.fun_add b2).congr_deriv ?_
  simp only [Function.comp]
  rw [burnRate_linear, ← neg_mul, burnRate_linear, rateAngle, rateDuration]
  ring

/-- The cost between two points of a box changes by the two rates at some point between them, times the distances. -/
theorem exists_rates {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂) {φ₀ φ₁ d₀ d₁ : ℝ} (h0 : 0 ≤ φ₀)
    (hπ : φ₁ ≤ 2 * π) (hd : 0 < d₀) {p q : ℝ × ℝ} (hp : p ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁) (hq : q ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁) :
    ∃ a ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁, transferCost r₁ r₂ q.1 q.2 - transferCost r₁ r₂ p.1 p.2 =
      (q.1 - p.1) * rateAngle r₁ r₂ a.1 a.2 + (q.2 - p.2) * rateDuration r₁ r₂ a.1 a.2 := by
  have mem : ∀ z ∈ Icc (0 : ℝ) 1, (p.1 + z * (q.1 - p.1), p.2 + z * (q.2 - p.2)) ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁ := fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hq
    have hz' : 0 ≤ 1 - z := by linarith [hz.2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only
    · linarith [mul_le_mul_of_nonneg_left a1 hz', mul_le_mul_of_nonneg_left b1 hz.1]
    · linarith [mul_le_mul_of_nonneg_left a2 hz', mul_le_mul_of_nonneg_left b2 hz.1]
    · linarith [mul_le_mul_of_nonneg_left a3 hz', mul_le_mul_of_nonneg_left b3 hz.1]
    · linarith [mul_le_mul_of_nonneg_left a4 hz', mul_le_mul_of_nonneg_left b4 hz.1]
  have line : ∀ u v z : ℝ, HasDerivAt (fun z => u + z * (v - u)) (v - u) z := fun u v z => by
    simpa using ((hasDerivAt_id z).mul_const (v - u)).const_add u
  have D : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun z => transferCost r₁ r₂ (p.1 + z * (q.1 - p.1)) (p.2 + z * (q.2 - p.2))) _ z := fun z hz =>
    hasDerivAt_transferCost h1 h2 hne (line p.1 q.1 z) (line p.2 q.2 z)
      ⟨h0.trans (mem z hz).1.1, (mem z hz).1.2.trans hπ⟩ (hd.trans_le (mem z hz).2.1)
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun z hz => (D z hz).continuousAt.continuousWithinAt) fun z hz => D z (Ioo_subset_Icc_self hz)
  refine ⟨_, mem z (Ioo_subset_Icc_self hz), ?_⟩
  rw [e]
  simp

/-- Bounds on the two rates over a box give the hypothesis of `sampled_bound`. -/
theorem slowOn_transferCost {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂) {φ₀ φ₁ d₀ d₁ M₁ M₂ : ℝ}
    (h0 : 0 ≤ φ₀) (hπ : φ₁ ≤ 2 * π) (hd : 0 < d₀)
    (hA : ∀ φ ∈ Icc φ₀ φ₁, ∀ d ∈ Icc d₀ d₁, |rateAngle r₁ r₂ φ d| ≤ M₁)
    (hB : ∀ φ ∈ Icc φ₀ φ₁, ∀ d ∈ Icc d₀ d₁, |rateDuration r₁ r₂ φ d| ≤ M₂) :
    SlowOn (Icc φ₀ φ₁ ×ˢ Icc d₀ d₁) (fun p => transferCost r₁ r₂ p.1 p.2) M₁ M₂ := by
  intro q hq p hp
  obtain ⟨a, ha, e⟩ := exists_rates h1 h2 hne h0 hπ hd hp hq
  dsimp only
  rw [e]
  have := (le_abs_self _).trans (abs_mul (q.1 - p.1) (rateAngle r₁ r₂ a.1 a.2)).le
  have := (le_abs_self _).trans (abs_mul (q.2 - p.2) (rateDuration r₁ r₂ a.1 a.2)).le
  linarith [mul_le_mul_of_nonneg_left (hA a.1 ha.1 a.2 ha.2) (abs_nonneg (q.1 - p.1)),
    mul_le_mul_of_nonneg_left (hB a.1 ha.1 a.2 ha.2) (abs_nonneg (q.2 - p.2))]

/-- Proposition "Sampled box bound" for the transfer cost, floor included. -/
theorem le_transferCost {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂)
    {φ₀ φ₁ d₀ d₁ M₁ M₂ hφ hd ε L : ℝ} {v : ℝ × ℝ → ℝ} {S : Finset (ℝ × ℝ)} (h0 : 0 ≤ φ₀) (hπ : φ₁ ≤ 2 * π) (hd0 : 0 < d₀)
    (hA : ∀ φ ∈ Icc φ₀ φ₁, ∀ d ∈ Icc d₀ d₁, |rateAngle r₁ r₂ φ d| ≤ M₁)
    (hB : ∀ φ ∈ Icc φ₀ φ₁, ∀ d ∈ Icc d₀ d₁, |rateDuration r₁ r₂ φ d| ≤ M₂)
    (hS : ∀ a ∈ S, a ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁)
    (near : ∀ b ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁, ∃ a ∈ S, |a.1 - b.1| ≤ hφ / 2 ∧ |a.2 - b.2| ≤ hd / 2)
    (hv : ∀ a ∈ S, v a - transferCost r₁ r₂ a.1 a.2 ≤ ε) (hL : ∀ a ∈ S, L ≤ v a - ε - (M₁ * hφ + M₂ * hd) / 2) :
    ∀ b ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁, max L (hohmannCost r₁ r₂) ≤ transferCost r₁ r₂ b.1 b.2 := fun b hb =>
  max_le (sampled_bound (slowOn_transferCost h1 h2 hne h0 hπ hd0 hA hB)
      ((abs_nonneg _).trans (hA b.1 hb.1 b.2 hb.2)) ((abs_nonneg _).trans (hB b.1 hb.1 b.2 hb.2)) hS near hv hL b hb)
    (hohmann_le_transferCost h1 h2 hne ⟨h0.trans hb.1.1, hb.1.2.trans hπ⟩)

/-- Change of units: radii times `k ^ 2`, durations times `k ^ 3`, cost divided by `k`. -/
theorem transferCost_scale {r₁ r₂ k : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hk : 0 < k) (φ d : ℝ) :
    transferCost (k ^ 2 * r₁) (k ^ 2 * r₂) φ (k ^ 3 * d) = transferCost r₁ r₂ φ d / k := by
  have hc : chord (k ^ 2 * r₁) (k ^ 2 * r₂) φ = k ^ 2 * chord r₁ r₂ φ := by
    rw [chord, chord, show (k ^ 2 * r₁) ^ 2 + (k ^ 2 * r₂) ^ 2 - 2 * (k ^ 2 * r₁) * (k ^ 2 * r₂) * cos φ =
      (k ^ 2) ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * cos φ) by ring, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have hs : halfPerimeter (k ^ 2 * r₁) (k ^ 2 * r₂) φ = k ^ 2 * halfPerimeter r₁ r₂ φ := by
    rw [halfPerimeter, halfPerimeter, hc]; ring
  have hs0 : 0 < halfPerimeter r₁ r₂ φ := by
    have : 0 ≤ chord r₁ r₂ φ := sqrt_nonneg _
    unfold halfPerimeter; linarith
  have hm : √(k ^ 2 * r₁ * (k ^ 2 * r₂)) = k ^ 2 * √(r₁ * r₂) := by
    rw [show k ^ 2 * r₁ * (k ^ 2 * r₂) = (k ^ 2) ^ 2 * (r₁ * r₂) by ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
  have hk2 : k ^ 2 ≠ 0 := by positivity
  have hl : angleParameter (k ^ 2 * r₁) (k ^ 2 * r₂) φ = angleParameter r₁ r₂ φ := by
    rw [angleParameter, angleParameter, hs, hm, mul_assoc, mul_div_mul_left _ _ hk2]
  have ht : √(2 / (k ^ 2 * halfPerimeter r₁ r₂ φ) ^ 3) * (k ^ 3 * d) = √(2 / halfPerimeter r₁ r₂ φ ^ 3) * d := by
    rw [show 2 / (k ^ 2 * halfPerimeter r₁ r₂ φ) ^ 3 = 2 / halfPerimeter r₁ r₂ φ ^ 3 / (k ^ 3) ^ 2 by field_simp,
      sqrt_div (by positivity), sqrt_sq (by positivity)]
    field_simp
  have hx : unknown (k ^ 2 * r₁) (k ^ 2 * r₂) φ (k ^ 3 * d) = unknown r₁ r₂ φ d := by
    rw [unknown, unknown, hl, hs, ht]
  have hg : √(k ^ 2 * halfPerimeter r₁ r₂ φ / 2) = k * √(halfPerimeter r₁ r₂ φ / 2) := by
    rw [mul_div_assoc, sqrt_mul (by positivity), sqrt_sq hk.le]
  have hv : ∀ r, 0 < r → 1 / √(k ^ 2 * r) = 1 / √r / k := fun r _ => by
    rw [sqrt_mul (by positivity), sqrt_sq hk.le, div_div, mul_comm]
  have hρ : (k ^ 2 * r₁ - k ^ 2 * r₂) / (k ^ 2 * chord r₁ r₂ φ) = (r₁ - r₂) / chord r₁ r₂ φ := by
    rw [← mul_sub, mul_div_mul_left _ _ hk2]
  have hκ : 2 * (k ^ 2 * √(r₁ * r₂)) * sin (φ / 2) / (k ^ 2 * chord r₁ r₂ φ) =
      2 * √(r₁ * r₂) * sin (φ / 2) / chord r₁ r₂ φ := by
    rw [show 2 * (k ^ 2 * √(r₁ * r₂)) * sin (φ / 2) = k ^ 2 * (2 * √(r₁ * r₂) * sin (φ / 2)) by ring,
      mul_div_mul_left _ _ hk2]
  have b1 : (departure (k ^ 2 * r₁) (k ^ 2 * r₂) φ (k ^ 3 * d)).burnSq (1 / √(k ^ 2 * r₁)) =
      (departure r₁ r₂ φ d).burnSq (1 / √r₁) / k ^ 2 := by
    simp only [departure, hx, hl, hc, hs, hm, hg, hρ, hκ, hv r₁ h1, depart, State.burnSq]
    field_simp
    ring
  have b2 : (arrival (k ^ 2 * r₁) (k ^ 2 * r₂) φ (k ^ 3 * d)).burnSq (1 / √(k ^ 2 * r₂)) =
      (arrival r₁ r₂ φ d).burnSq (1 / √r₂) / k ^ 2 := by
    simp only [arrival, hx, hl, hc, hs, hm, hg, hρ, hκ, hv r₂ h2, arrive, State.burnSq]
    field_simp
    ring
  rw [transferCost, b1, b2, sqrt_div' _ (by positivity), sqrt_div' _ (by positivity), sqrt_sq hk.le, transferCost,
    add_div]

/-- The angle parameter decreases over a turn. -/
theorem param_antitone {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂) :
    AntitoneOn (angleParameter r₁ r₂) (Icc 0 (2 * π)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun φ _ => (hasDerivAt_param h1 h2 hne φ).continuousAt.continuousWithinAt)
    (fun φ _ => (hasDerivAt_param h1 h2 hne φ).differentiableAt.differentiableWithinAt) fun φ hφ => ?_
  rw [interior_Icc] at hφ
  rw [(hasDerivAt_param h1 h2 hne φ).deriv]
  have h := isChord_abs h1 h2 hne φ
  have hc := h.chord_pos
  have hs := half_perimeter_pos h
  have hk : 0 ≤ slope r₁ r₂ φ := div_nonneg (mul_nonneg (by positivity)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2]))) hc.le
  have : 0 ≤ slope r₁ r₂ φ * chord r₁ r₂ φ / (4 * halfPerimeter r₁ r₂ φ) := by positivity
  have : 0 ≤ angleParameter r₁ r₂ φ ^ 2 * slope r₁ r₂ φ / 2 := by positivity
  linarith

/-- Two evaluations enclose the unknown over a box of angles and durations; `s₀` and `s₁` bound the half perimeter. -/
theorem unknown_mem {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hne : r₁ ≠ r₂) {φ₀ φ₁ d₀ d₁ s₀ s₁ a b φ d : ℝ}
    (h0 : 0 ≤ φ₀) (hπ : φ₁ ≤ 2 * π) (hφ : φ ∈ Icc φ₀ φ₁) (hd0 : 0 < d₀) (hd : d ∈ Icc d₀ d₁) (hs0 : 0 < s₀)
    (hs : halfPerimeter r₁ r₂ φ ∈ Icc s₀ s₁) (ha : -1 < a) (hb : -1 < b)
    (hta : √(2 / s₀ ^ 3) * d₁ < Tof.TF a (angleParameter r₁ r₂ φ₀))
    (htb : Tof.TF b (angleParameter r₁ r₂ φ₁) < √(2 / s₁ ^ 3) * d₀) : unknown r₁ r₂ φ d ∈ Ioo a b := by
  have hd' := hd0.trans_le hd.1
  have hsp := hs0.trans_le hs.1
  have m : φ ∈ Icc 0 (2 * π) := ⟨h0.trans hφ.1, hφ.2.trans hπ⟩
  have hu := unknown_spec h1 h2 hne φ hd'
  have anti := param_antitone h1 h2 hne
  refine Tof.root_mem_box (l₀ := angleParameter r₁ r₂ φ₁) (l₁ := angleParameter r₁ r₂ φ₀)
    (param_mem h1 h2 hne φ₁).1.le (param_mem h1 h2 hne φ₀).2.le
    ⟨anti m ⟨m.1.trans hφ.2, hπ⟩ hφ.2, anti ⟨h0, hφ.1.trans m.2⟩ m hφ.1⟩ (param_mem h1 h2 hne φ).2 ⟨?_, ?_⟩ ha hb hu.1
    hu.2 hta htb
  · exact mul_le_mul (sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two (by positivity)
      (pow_le_pow_left₀ hsp.le hs.2 3))) hd.1 hd0.le (sqrt_nonneg _)
  · exact mul_le_mul (sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two (by positivity)
      (pow_le_pow_left₀ hs0.le hs.1 3))) hd.2 hd'.le (sqrt_nonneg _)

end VRP.Lambert
