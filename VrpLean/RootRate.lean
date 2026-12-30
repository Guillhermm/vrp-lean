import VrpLean.TimeOfFlight
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The rate of change of the root of the time equation

The time of flight has a strictly negative derivative in the unknown (`hasDerivAt_TF_x`, `TFx_neg`), also at the
parabola, where the formula of the other two branches has no meaning (`near_one`). So the root is differentiable in any
parameter that moves the angle parameter and the duration (`hasDerivAt_root`).
-/

open Real Set Filter Topology

namespace VRP.Tof

variable {x l : ℝ}

/-- The derivative of `TF` in `x`: the identity of the paper off `x = 1`, and its limit at `x = 1`. -/
noncomputable def TFx (x l : ℝ) : ℝ :=
  if x = 1 then -(2 / 5 * (1 - l ^ 5)) else (3 * x * TF x l - 2 + 2 * l ^ 3 * x / Y x l) / (1 - x ^ 2)

theorem hasDerivAt_Y_x (hl : l ^ 2 < 1) : HasDerivAt (fun x => Y x l) (l ^ 2 * x / Y x l) x := by
  have h : 1 - l ^ 2 * (1 - x ^ 2) ≠ 0 := by rw [← Y_sq hl.le]; exact (pow_pos (Y_pos hl) 2).ne'
  have h1 : HasDerivAt (fun x : ℝ => 1 - l ^ 2 * (1 - x ^ 2)) (2 * l ^ 2 * x) x := by
    refine ((((hasDerivAt_pow 2 x).const_sub 1).const_mul (l ^ 2)).const_sub 1).congr_deriv ?_
    norm_num; ring
  refine HasDerivAt.congr_deriv (f := fun x => Y x l) (h1.sqrt h) ?_
  change _ / (2 * Y x l) = _
  have := (Y_pos (x := x) hl).ne'
  field_simp

theorem eta_pos (hl : l ^ 2 < 1) : 0 < Y x l - l * x := sub_pos.2 ((le_abs_self _).trans_lt (abs_lt_Y hl))

theorem hasDerivAt_u : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
  refine ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv ?_
  norm_num

theorem hasDerivAt_C_x (hl : l ^ 2 < 1) :
    HasDerivAt (fun x => x * Y x l + l * (1 - x ^ 2)) ((Y x l - l * x) ^ 2 / Y x l) x := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_id x).mul (hasDerivAt_Y_x (x := x) hl)).add
    ((hasDerivAt_u (x := x)).const_mul l)) ?_
  have := (Y_pos (x := x) hl).ne'
  simp only [id]
  field_simp
  ring

theorem assemble_x {f : ℝ → ℝ} (hl : l ^ 2 < 1) (hu : 1 - x ^ 2 ≠ 0)
    (hf : HasDerivAt f (-(Y x l - l * x) / (Y x l * (1 - x ^ 2)) + x * f x / (1 - x ^ 2)) x) :
    HasDerivAt (fun x => (f x - x + l * Y x l) / (1 - x ^ 2))
      ((3 * x * ((f x - x + l * Y x l) / (1 - x ^ 2)) - 2 + 2 * l ^ 3 * x / Y x l) / (1 - x ^ 2)) x := by
  refine ((((hf.sub (hasDerivAt_id x)).add ((hasDerivAt_Y_x (x := x) hl).const_mul l)).div
      (hasDerivAt_u (x := x)) hu)).congr_deriv ?_
  have hy := (Y_pos (x := x) hl).ne'
  have hy2 := Y_sq (x := x) hl.le
  simp only [Pi.add_apply, Pi.sub_apply, id]
  generalize Y x l = y at *
  generalize f x = F
  field_simp
  linear_combination (-(l * x)) * hy2

theorem hasDerivAt_TF_off (hx : -1 < x) (h1 : x ≠ 1) (hl : l ^ 2 < 1) : HasDerivAt (fun x => TF x l) (TFx x l) x := by
  have hy := Y_pos (x := x) hl
  have he := eta_pos (x := x) hl
  have hc := circle (x := x) hl.le
  rw [TFx, ite_eq_right h1]
  rcases lt_or_gt_of_ne h1 with h | h
  · have hu : 0 < 1 - x ^ 2 := by nlinarith
    have hk := sqrt_pos.2 hu
    have h2 := sq_sqrt hu.le
    have hpos : 0 < 1 - (x * Y x l + l * (1 - x ^ 2)) ^ 2 := by rw [hc]; positivity
    have hT : (fun x => TF x l) =ᶠ[𝓝 x] fun x =>
        (arccos (x * Y x l + l * (1 - x ^ 2)) / √(1 - x ^ 2) - x + l * Y x l) / (1 - x ^ 2) := by
      filter_upwards [Iio_mem_nhds h] with z hz
      simp [TF, mem_Iio.1 hz]
    have ha : HasDerivAt (fun x => arccos (x * Y x l + l * (1 - x ^ 2)))
        (-((Y x l - l * x) / (√(1 - x ^ 2) * Y x l))) x := by
      refine ((hasDerivAt_arccos (x := x * Y x l + l * (1 - x ^ 2)) (by intro h0; rw [h0] at hpos; norm_num at hpos)
        (by intro h0; rw [h0] at hpos; norm_num at hpos)).comp x (hasDerivAt_C_x hl)).congr_deriv ?_
      rw [hc, sqrt_mul hu.le, sqrt_sq he.le]
      field_simp
    have hs : HasDerivAt (fun x : ℝ => √(1 - x ^ 2)) (-(2 * x) / (2 * √(1 - x ^ 2))) x := hasDerivAt_u.sqrt hu.ne'
    have hf : HasDerivAt (fun x => arccos (x * Y x l + l * (1 - x ^ 2)) / √(1 - x ^ 2))
        (-(Y x l - l * x) / (Y x l * (1 - x ^ 2)) + x * (arccos (x * Y x l + l * (1 - x ^ 2)) / √(1 - x ^ 2)) /
          (1 - x ^ 2)) x := by
      refine (ha.div hs hk.ne').congr_deriv ?_
      generalize arccos (x * Y x l + l * (1 - x ^ 2)) = P
      generalize √(1 - x ^ 2) = k at *
      rw [← h2]
      field_simp
      ring
    have e : TF x l = _ := hT.eq_of_nhds
    rw [e]
    exact (assemble_x (f := fun x => arccos (x * Y x l + l * (1 - x ^ 2)) / √(1 - x ^ 2)) hl hu.ne'
      hf).congr_of_eventuallyEq hT
  · have hu : 0 < x ^ 2 - 1 := by nlinarith
    have hk := sqrt_pos.2 hu
    have h2 := sq_sqrt hu.le
    have hT : (fun x => TF x l) =ᶠ[𝓝 x] fun x => (log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x)) /
        √(x ^ 2 - 1) - x + l * Y x l) / (1 - x ^ 2) := by
      filter_upwards [Ioi_mem_nhds h] with z hz
      simp [TF, (mem_Ioi.1 hz).not_gt, (mem_Ioi.1 hz).ne']
    have hC : 0 < x * Y x l + l * (1 - x ^ 2) := by
      rw [← (cosh_branch h hl).2]; exact cosh_pos _
    have hw : 0 < x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x) := by positivity
    have hs : HasDerivAt (fun x : ℝ => √(x ^ 2 - 1)) (x / √(x ^ 2 - 1)) x := by
      refine (((hasDerivAt_pow 2 x).sub_const 1).sqrt hu.ne').congr_deriv ?_
      norm_num
      field_simp
    have h0 : HasDerivAt (fun x => x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x))
        ((x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x)) *
          ((Y x l - l * x) / (Y x l * √(x ^ 2 - 1)))) x := by
      refine HasDerivAt.congr_deriv ((hasDerivAt_C_x (x := x) hl).add
        (hs.mul ((hasDerivAt_Y_x (x := x) hl).sub ((hasDerivAt_id x).const_mul l)))) ?_
      generalize Y x l = y at *
      generalize √(x ^ 2 - 1) = k at *
      field_simp
      linear_combination (-(l * (y - l * x))) * h2
    have hf : HasDerivAt (fun x => log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x)) / √(x ^ 2 - 1))
        (-(Y x l - l * x) / (Y x l * (1 - x ^ 2)) + x * (log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) *
          (Y x l - l * x)) / √(x ^ 2 - 1)) / (1 - x ^ 2)) x := by
      refine ((h0.log hw.ne').div hs hk.ne').congr_deriv ?_
      rw [mul_div_cancel_left₀ _ hw.ne']
      generalize log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x)) = P
      generalize √(x ^ 2 - 1) = k at *
      have hu' : 1 - x ^ 2 = -k ^ 2 := by linarith
      rw [hu']
      field_simp
      ring
    have e : TF x l = _ := hT.eq_of_nhds
    rw [e]
    exact (assemble_x (f := fun x => log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x)) /
      √(x ^ 2 - 1)) hl (by linarith) hf).congr_of_eventuallyEq hT

/-- Near the parabola the time of flight is linear in `x` up to a quadratic error. -/
theorem near_one (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) (hl : l ∈ Ioo (-1 : ℝ) 1) :
    |TF x l - TF 1 l + 2 / 5 * (1 - l ^ 5) * (x - 1)| ≤ 28 * (x - 1) ^ 2 := by
  have D : ∀ t ∈ Ico l 1, HasDerivAt (fun l => TF x l - TF 1 l + 2 / 5 * (1 - l ^ 5) * (x - 1))
      (2 * t ^ 2 * (1 / Y 1 t - 1 / Y x t) - 2 * t ^ 4 * (x - 1)) t := fun t ht => by
    refine ((hasDerivAt_diff (by linarith) (by norm_num) (sq_lt_of_mem ⟨hl.1.trans_le ht.1, ht.2⟩)).add
      ((((hasDerivAt_pow 5 t).const_sub 1).const_mul (2 / 5 : ℝ)).mul_const (x - 1))).congr_deriv ?_
    norm_num; ring
  have hsub : Icc l 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left hl.1.le
  have cont : ContinuousOn (fun l => TF x l - TF 1 l + 2 / 5 * (1 - l ^ 5) * (x - 1)) (Icc l 1) :=
    (((continuousOn_TF (by linarith)).mono hsub).sub ((continuousOn_TF (by norm_num)).mono hsub)).add (by fun_prop)
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment (C := 14 * (x - 1) ^ 2) cont
    (fun t ht => (D t ht).hasDerivWithinAt) (fun t ht => ?_) 1 ⟨hl.2.le, le_rfl⟩
  · simp only [TF_one (by linarith : 0 ≤ x), TF_one zero_le_one, norm_eq_abs] at key
    rw [show (0 : ℝ) - 0 + 2 / 5 * (1 - 1 ^ 5) * (x - 1) - (TF x l - TF 1 l + 2 / 5 * (1 - l ^ 5) * (x - 1)) =
      -(TF x l - TF 1 l + 2 / 5 * (1 - l ^ 5) * (x - 1)) by ring, abs_neg] at key
    refine key.trans ?_
    nlinarith [sq_nonneg (x - 1), hl.1, hl.2]
  · have ht' : t ^ 2 < 1 := sq_lt_of_mem ⟨hl.1.trans_le ht.1, ht.2⟩
    have hy := Y_pos (x := x) ht'
    have hy2 := Y_sq (x := x) ht'.le
    have h11 : Y 1 t = 1 := by simp [Y]
    have low : 1 / 2 ≤ Y x t := by
      apply le_sqrt_of_sq_le
      nlinarith [mul_nonneg (sq_nonneg t) (by nlinarith : 0 ≤ x ^ 2 - 1 / 4)]
    have hyx : |Y x t - 1| ≤ |x - 1| := by
      have p1 : |Y x t - 1| * (Y x t + 1) = t ^ 2 * |x - 1| * (x + 1) := by
        rw [← abs_of_pos (by linarith : 0 < Y x t + 1), ← abs_mul, show (Y x t - 1) * (Y x t + 1) =
          t ^ 2 * ((x - 1) * (x + 1)) by linear_combination hy2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
          abs_of_pos (by linarith : 0 < x + 1)]
        ring
      have p2 : t ^ 2 * (x + 1) ≤ Y x t + 1 := by
        have : |t * x| ≤ Y x t := abs_le_Y ht'.le
        have : t ^ 2 * x ≤ |t * x| := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < x), ← sq_abs t]
          have : |t| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
          exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg t]) (by linarith)
        linarith
      have p3 := mul_le_mul_of_nonneg_right p2 (abs_nonneg (x - 1))
      by_contra hcon
      nlinarith [mul_lt_mul_of_pos_right (not_le.1 hcon) (by linarith : 0 < Y x t + 1)]
    have e : 2 * t ^ 2 * (1 / Y 1 t - 1 / Y x t) - 2 * t ^ 4 * (x - 1) =
        2 * t ^ 4 * (x - 1) * ((x - 1) - (Y x t - 1) * (Y x t + 2)) / (Y x t * (1 + Y x t)) := by
      rw [h11]
      field_simp
      linear_combination t ^ 2 * hy2
    rw [e, norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < Y x t * (1 + Y x t)), div_le_iff₀ (by positivity),
      abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t ^ 4)]
    have hY2 : Y x t ≤ 2 := by
      have := (abs_le.1 hyx).2
      rcases abs_cases (x - 1) with h | h <;> linarith
    have b1 : |(x - 1) - (Y x t - 1) * (Y x t + 2)| ≤ 5 * |x - 1| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by linarith : 0 < Y x t + 2)]
      nlinarith [abs_nonneg (x - 1), abs_nonneg (Y x t - 1)]
    have b2 : 2 * t ^ 4 ≤ 2 := by nlinarith [sq_nonneg t]
    have b3 : 3 / 4 ≤ Y x t * (1 + Y x t) := by nlinarith
    have b4 : 2 * t ^ 4 * |x - 1| ≤ 2 * |x - 1| := mul_le_mul_of_nonneg_right b2 (abs_nonneg _)
    have b5 := mul_le_mul b4 b1 (abs_nonneg _) (by positivity)
    have b6 : |x - 1| * |x - 1| = (x - 1) ^ 2 := by rw [← sq, sq_abs]
    nlinarith [sq_nonneg (x - 1)]

theorem hasDerivAt_TF_x (hx : -1 < x) (hl : l ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (fun x => TF x l) (TFx x l) x := by
  by_cases h : x = 1
  · subst h
    rw [TFx, ite_eq_left rfl, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have n1 : Ioo (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have n2 : Metric.ball (1 : ℝ) (c / 28) ∈ 𝓝 (1 : ℝ) := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [n1, n2] with z hz hz'
    rw [Metric.mem_ball, Real.dist_eq] at hz'
    have := near_one hz.1.le hz.2.le hl
    rw [norm_eq_abs, norm_eq_abs, smul_eq_mul,
      show TF z l - TF 1 l - (z - 1) * -(2 / 5 * (1 - l ^ 5)) = TF z l - TF 1 l + 2 / 5 * (1 - l ^ 5) * (z - 1) by ring]
    refine this.trans ?_
    rw [← sq_abs]
    nlinarith [abs_nonneg (z - 1)]
  · exact hasDerivAt_TF_off hx h (sq_lt_of_mem hl)

theorem TF_nonneg (hx : -1 < x) (hl : l ∈ Ioo (-1 : ℝ) 1) : 0 ≤ TF x l := by
  have h0 : ∀ z, 0 ≤ z → 0 ≤ TF z l := fun z hz => by
    have := antitone_l (x := z) (by linarith) ⟨hl.1.le, hl.2.le⟩ ⟨by norm_num, le_rfl⟩ hl.2.le
    rwa [TF_one hz] at this
  rcases le_total 0 x with h | h
  · exact h0 x h
  · exact (h0 0 le_rfl).trans ((strictAntiOn_TF hl.1.le hl.2).antitoneOn hx (by norm_num) h)

/-- Quantified strict decrease on the positive axis. -/
theorem gap {a b : ℝ} (ha : 0 < a) (hab : a < b) (hl : l ∈ Ioo (-1 : ℝ) 1) :
    (1 - l ^ 5) / (5 * (b + 1) ^ 3) * (b ^ 2 - a ^ 2) ≤ TF a l - TF b l := by
  set K := (b ^ 2 - a ^ 2) / (5 * (b + 1) ^ 3)
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  have D : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun l => TF a l - TF b l + K * l ^ 5)
      (2 * t ^ 2 * (1 / Y b t - 1 / Y a t) + K * (5 * t ^ 4)) t := fun t ht => by
    refine ((hasDerivAt_diff (by linarith) (by linarith) (sq_lt_of_mem ht)).add ((hasDerivAt_pow 5 t).const_mul K)).congr_deriv ?_
    norm_num
  have anti : AntitoneOn (fun l => TF a l - TF b l + K * l ^ 5) (Icc (-1) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (((continuousOn_TF (by linarith)).sub
      (continuousOn_TF (by linarith))).add (by fun_prop)) ?_ ?_ <;> rw [interior_Icc] <;> intro t ht
    · exact (D t ht).differentiableAt.differentiableWithinAt
    · rw [(D t ht).deriv]
      have ht' := sq_lt_of_mem ht
      have pa := Y_pos (x := a) ht'
      have pb := Y_pos (x := b) ht'
      have ub : ∀ z, 0 < z → z ≤ b → Y z t ≤ b + 1 := fun z h0 hz => by
        apply sqrt_le_iff.2 ⟨by linarith, ?_⟩
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t ^ 2) (sq_nonneg z), sq_nonneg t]
      have ya := ub a ha hab.le
      have yb := ub b (by linarith) le_rfl
      have e : 2 * t ^ 2 * (1 / Y b t - 1 / Y a t) =
          -(2 * t ^ 4 * (b ^ 2 - a ^ 2) / (Y a t * Y b t * (Y a t + Y b t))) := by
        field_simp
        linear_combination t ^ 2 * (Y_sq (x := a) ht'.le - Y_sq (x := b) ht'.le)
      have den : Y a t * Y b t * (Y a t + Y b t) ≤ 2 * (b + 1) ^ 3 := by
        have := mul_le_mul ya yb pb.le (by linarith)
        have := mul_le_mul this (add_le_add ya yb) (by positivity) (by nlinarith)
        linarith
      have key := div_le_div_of_nonneg_left (a := 2 * t ^ 4 * (b ^ 2 - a ^ 2)) (mul_nonneg (by positivity) (by linarith))
        (by positivity) den
      have : 2 * t ^ 4 * (b ^ 2 - a ^ 2) / (2 * (b + 1) ^ 3) = K * (5 * t ^ 4) := by
        simp only [K]; field_simp
      rw [e]; linarith
  have := anti ⟨hl.1.le, hl.2.le⟩ ⟨by norm_num, le_rfl⟩ hl.2.le
  simp only [TF_one ha.le, TF_one (ha.trans hab).le] at this
  have e : (1 - l ^ 5) / (5 * (b + 1) ^ 3) * (b ^ 2 - a ^ 2) = K * (1 - l ^ 5) := by simp only [K]; ring
  rw [e]; linarith

theorem pow_five_lt (hl : l ∈ Ioo (-1 : ℝ) 1) : l ^ 5 < 1 := by
  have h1 := sq_lt_of_mem hl
  have : l ^ 4 < 1 := by nlinarith [sq_nonneg l]
  rcases le_total l 0 with h | h
  · nlinarith [pow_nonneg (neg_nonneg.2 h) 5, show (-l) ^ 5 = -l ^ 5 by ring]
  · nlinarith [hl.2, pow_nonneg h 4]

/-- The time of flight has a strictly negative derivative in `x`. -/
theorem TFx_neg (hx : -1 < x) (hl : l ∈ Ioo (-1 : ℝ) 1) : TFx x l < 0 := by
  have hl2 := sq_lt_of_mem hl
  rcases le_or_gt x 0 with h | h
  · have hy := Y_pos (x := x) hl2
    have hu : 0 < 1 - x ^ 2 := by nlinarith
    rw [TFx, ite_eq_right (by linarith)]
    apply div_neg_of_neg_of_pos _ hu
    have h1 := mul_nonneg (neg_nonneg.2 h) (TF_nonneg hx hl)
    have h2 : 2 * l ^ 3 * x / Y x l < 2 := by
      rw [div_lt_iff₀ hy]
      have h3 := (le_abs_self _).trans_lt (abs_lt_Y (x := x) hl2)
      have h4 : l ^ 3 * x = l ^ 2 * (l * x) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h3.le (sq_nonneg l)]
    linarith
  · have hK : 0 < (1 - l ^ 5) / (5 * (x + 2) ^ 3) := div_pos (by linarith [pow_five_lt hl]) (by positivity)
    have hd := ((hasDerivAt_TF_x hx hl).tendsto_slope).mono_left (nhdsGT_le_nhdsNE x)
    refine lt_of_le_of_lt (le_of_tendsto hd (b := -((1 - l ^ 5) / (5 * (x + 2) ^ 3) * x)) ?_) (by
      have := mul_pos hK h; linarith)
    filter_upwards [Ioo_mem_nhdsGT (show x < x + 1 by linarith)] with b hb
    have g := gap h hb.1 hl
    have hbx : 0 < b - x := sub_pos.2 hb.1
    rw [slope_def_field, div_le_iff₀ hbx]
    have c1 : (1 - l ^ 5) / (5 * (x + 2) ^ 3) ≤ (1 - l ^ 5) / (5 * (b + 1) ^ 3) := by
      apply div_le_div_of_nonneg_left (by linarith [pow_five_lt hl]) (by have := h.trans hb.1; positivity)
      have := pow_le_pow_left₀ (by linarith [hb.1] : 0 ≤ b + 1) (by linarith [hb.2] : b + 1 ≤ x + 2) 3
      linarith
    have c2 : x * (b - x) ≤ b ^ 2 - x ^ 2 := by nlinarith [hb.1]
    have c3 := mul_le_mul c1 c2 (mul_nonneg h.le hbx.le) (hK.le.trans c1)
    linarith

/-- The root depends continuously on the data. -/
theorem continuousAt_root {L T X : ℝ → ℝ} {θ : ℝ} (hL : ContinuousAt L θ) (hT : ContinuousAt T θ)
    (hl : L θ ∈ Ioo (-1 : ℝ) 1) (hX : ∀ᶠ z in 𝓝 θ, -1 < X z ∧ TF (X z) (L z) = T z) : ContinuousAt X θ := by
  have h0 := hX.self_of_nhds
  have s := strictAntiOn_TF hl.1.le hl.2
  have hLm : ∀ᶠ z in 𝓝 θ, L z ∈ Ioo (-1 : ℝ) 1 := hL.eventually (Ioo_mem_nhds hl.1 hl.2)
  have cont : ∀ a, -1 < a → ContinuousAt (fun z => TF a (L z)) θ := fun a ha =>
    ContinuousAt.comp (g := TF a) (hasDerivAt_TF ha (sq_lt_of_mem hl)).continuousAt hL
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', haa, h1, h2⟩ : ∃ a', a ≤ a' ∧ -1 < a' ∧ a' < X θ :=
      ⟨max a ((X θ - 1) / 2), le_max_left _ _, lt_max_of_lt_right (by linarith [h0.1]), max_lt ha (by linarith [h0.1])⟩
    have h3 : T θ < TF a' (L θ) := by rw [← h0.2]; exact s h1 h0.1 h2
    filter_upwards [hX, hLm, hT.eventually_lt (cont a' h1) h3] with z hz hz1 hz2
    refine haa.trans_lt (((strictAntiOn_TF hz1.1.le hz1.2).lt_iff_gt hz.1 h1).1 ?_)
    change TF _ _ < TF _ _
    rw [hz.2]
    exact hz2
  · have h1 : -1 < b := h0.1.trans hb
    have h3 : TF b (L θ) < T θ := by rw [← h0.2]; exact s h0.1 h1 hb
    filter_upwards [hX, hLm, (cont b h1).eventually_lt hT h3] with z hz hz1 hz2
    refine ((strictAntiOn_TF hz1.1.le hz1.2).lt_iff_gt h1 hz.1).1 ?_
    change TF _ _ < TF _ _
    rw [hz.2]
    exact hz2

theorem continuous_Y : Continuous fun p : ℝ × ℝ => Y p.1 p.2 := by
  unfold Y
  fun_prop

theorem near_deriv {x₀ l₀ : ℝ} (hl : l₀ ∈ Ioo (-1 : ℝ) 1) {c : ℝ} (hc : 0 < c) : ∃ δ > 0, ∀ x t, |x - x₀| < δ →
    |t - l₀| < δ → |-(2 * t ^ 2) / Y x t - -(2 * l₀ ^ 2) / Y x₀ l₀| ≤ c := by
  have hn : Continuous fun p : ℝ × ℝ => -(2 * p.2 ^ 2) := by fun_prop
  have hm := (hn.continuousAt (x := (x₀, l₀))).div continuous_Y.continuousAt (Y_pos (sq_lt_of_mem hl)).ne'
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hm c hc
  refine ⟨δ, hδ, fun x t hx ht => ?_⟩
  have := hball (x := (x, t)) (by rw [Prod.dist_eq]; exact max_lt hx ht)
  exact this.le

/-- `TF` is differentiable in `l`, uniformly for `x` near `x₀`. -/
theorem cross {x₀ l₀ : ℝ} (hl : l₀ ∈ Ioo (-1 : ℝ) 1) {c : ℝ} (hc : 0 < c) : ∃ δ > 0, ∀ x l, -1 < x →
    |x - x₀| < δ → l ∈ Ioo (-1 : ℝ) 1 → |l - l₀| < δ →
      |TF x l - TF x l₀ - -(2 * l₀ ^ 2) / Y x₀ l₀ * (l - l₀)| ≤ c * |l - l₀| := by
  obtain ⟨δ, hδ, h⟩ := near_deriv (x₀ := x₀) hl hc
  refine ⟨δ, hδ, fun x l hx hx0 hl1 hl0 => ?_⟩
  generalize -(2 * l₀ ^ 2) / Y x₀ l₀ = m at *
  have hseg : ∀ t ∈ uIcc l₀ l, t ∈ Ioo (-1 : ℝ) 1 ∧ |t - l₀| < δ := fun t ht =>
    ⟨⟨(lt_min hl.1 hl1.1).trans_le ht.1, ht.2.trans_lt (max_lt hl.2 hl1.2)⟩,
      (abs_sub_left_of_mem_uIcc ht).trans_lt hl0⟩
  have D : ∀ t ∈ uIcc l₀ l, HasDerivWithinAt (fun t => TF x t - m * t) (-(2 * t ^ 2) / Y x t - m) (uIcc l₀ l) t :=
    fun t ht => by
      have h1 : HasDerivAt (fun t => m * t) m t := by simpa using (hasDerivAt_id t).const_mul m
      exact ((hasDerivAt_TF hx (sq_lt_of_mem (hseg t ht).1)).sub h1).hasDerivWithinAt
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le D (fun t ht => h x t hx0 (hseg t ht).2)
    (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  rw [norm_eq_abs, norm_eq_abs] at this
  rwa [show TF x l - TF x l₀ - m * (l - l₀) = TF x l - m * l - (TF x l₀ - m * l₀) by ring]

theorem hasDerivAt_cross {L X : ℝ → ℝ} {θ L' : ℝ} (hL : HasDerivAt L L' θ) (hl : L θ ∈ Ioo (-1 : ℝ) 1)
    (cX : ContinuousAt X θ) (hX : ∀ᶠ z in 𝓝 θ, -1 < X z) :
    HasDerivAt (fun z => TF (X z) (L z) - TF (X z) (L θ)) (-(2 * L θ ^ 2) / Y (X θ) (L θ) * L') θ := by
  have hLm : ∀ᶠ z in 𝓝 θ, L z ∈ Ioo (-1 : ℝ) 1 := hL.continuousAt.eventually (Ioo_mem_nhds hl.1 hl.2)
  have hc := fun c hc => cross (x₀ := X θ) hl (c := c) hc
  generalize -(2 * L θ ^ 2) / Y (X θ) (L θ) = m at *
  have small : (fun z => TF (X z) (L z) - TF (X z) (L θ) - m * (L z - L θ)) =o[𝓝 θ] fun z => L z - L θ := by
    rw [Asymptotics.isLittleO_iff]
    intro c h
    obtain ⟨δ, hδ, hb⟩ := hc c h
    filter_upwards [cX.eventually (Metric.ball_mem_nhds _ hδ), hL.continuousAt.eventually (Metric.ball_mem_nhds _ hδ),
      hX, hLm] with z h1 h2 h3 h4
    exact hb _ _ h3 h1 h4 h2
  have h2 : (fun z => m * (L z - L θ - (z - θ) • L')) =o[𝓝 θ] fun z => z - θ :=
    (hasDerivAt_iff_isLittleO.1 hL).const_mul_left m
  rw [hasDerivAt_iff_isLittleO]
  refine ((small.trans_isBigO hL.isBigO_sub).add h2).congr_left fun z => ?_
  simp only [smul_eq_mul]
  ring

/-- The root is differentiable in any parameter that moves the angle parameter `L` and the duration `T`. -/
theorem hasDerivAt_root {L T X : ℝ → ℝ} {θ L' T' : ℝ} (hL : HasDerivAt L L' θ) (hT : HasDerivAt T T' θ)
    (hl : L θ ∈ Ioo (-1 : ℝ) 1) (hX : ∀ᶠ z in 𝓝 θ, -1 < X z ∧ TF (X z) (L z) = T z) :
    HasDerivAt X ((T' + 2 * L θ ^ 2 / Y (X θ) (L θ) * L') / TFx (X θ) (L θ)) θ := by
  have h0 := hX.self_of_nhds
  have cX := continuousAt_root hL.continuousAt hT.continuousAt hl hX
  have hg := hT.sub (hasDerivAt_cross hL hl cX (hX.mono fun z h => h.1))
  have key : (fun x => TF x (L θ)) ∘ X =ᶠ[𝓝 θ] (T - fun z => TF (X z) (L z) - TF (X z) (L θ)) := by
    filter_upwards [hX] with z hz
    change TF (X z) (L θ) = T z - (TF (X z) (L z) - TF (X z) (L θ))
    rw [hz.2]
    ring
  refine (HasDerivAt.of_comp_left cX (hasDerivAt_TF_x h0.1 hl) hg (TFx_neg h0.1 hl).ne key).congr_deriv ?_
  ring

end VRP.Tof
