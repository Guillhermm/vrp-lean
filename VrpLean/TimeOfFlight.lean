import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The time of flight of the Lambert problem

`TF x l` is the normalized duration of the arc with unknown `x` between two positions described by `l`, in the
Lancaster-Blanchard form: elliptic for `x < 1`, parabolic at `x = 1`, hyperbolic for `x > 1`. It strictly decreases in
`x` (`strictAntiOn_TF`), so every positive duration has exactly one `x` (`existsUnique_root`), and two evaluations
enclose the roots of a whole box (`root_mem_box`).

The proof compares two values of `x` along `l`, where the derivative is `-2 l² / y` on the three branches. That `TF` is
the duration of the actual arc is not proved here.
-/

open Real Set

namespace VRP.Tof

/-- The auxiliary variable `y` of the form. -/
noncomputable def Y (x l : ℝ) : ℝ := √(1 - l ^ 2 * (1 - x ^ 2))

/-- The normalized time of flight. For `x > 1` the logarithm is the positive `ψ` with `cosh ψ = x y + l u`
(`cosh_branch`). -/
noncomputable def TF (x l : ℝ) : ℝ :=
  if x < 1 then (arccos (x * Y x l + l * (1 - x ^ 2)) / √(1 - x ^ 2) - x + l * Y x l) / (1 - x ^ 2)
  else if x = 1 then 2 / 3 * (1 - l ^ 3)
  else (log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x)) / √(x ^ 2 - 1) - x + l * Y x l) /
    (1 - x ^ 2)

variable {x l : ℝ}

theorem rad (x l : ℝ) : 1 - l ^ 2 * (1 - x ^ 2) = (1 - l ^ 2) + (l * x) ^ 2 := by ring

theorem Y_sq (hl : l ^ 2 ≤ 1) : Y x l ^ 2 = 1 - l ^ 2 * (1 - x ^ 2) :=
  sq_sqrt (by rw [rad]; nlinarith [sq_nonneg (l * x)])

theorem Y_nonneg : 0 ≤ Y x l := sqrt_nonneg _

theorem abs_lt_Y (hl : l ^ 2 < 1) : |l * x| < Y x l := by
  apply lt_sqrt_of_sq_lt
  rw [sq_abs, rad]; linarith

theorem abs_le_Y (hl : l ^ 2 ≤ 1) : |l * x| ≤ Y x l := by
  apply le_sqrt_of_sq_le
  rw [sq_abs, rad]; linarith

theorem Y_pos (hl : l ^ 2 < 1) : 0 < Y x l := (abs_nonneg _).trans_lt (abs_lt_Y hl)

theorem circle (hl : l ^ 2 ≤ 1) :
    1 - (x * Y x l + l * (1 - x ^ 2)) ^ 2 = (1 - x ^ 2) * (Y x l - l * x) ^ 2 := by
  linear_combination (-(x ^ 2) - (1 - x ^ 2)) * Y_sq (x := x) hl

theorem hasDerivAt_Y (hl : l ^ 2 < 1) : HasDerivAt (Y x) (-(l * (1 - x ^ 2)) / Y x l) l := by
  have h : 1 - l ^ 2 * (1 - x ^ 2) ≠ 0 := by rw [← Y_sq hl.le]; exact (pow_pos (Y_pos hl) 2).ne'
  have h1 : HasDerivAt (fun l : ℝ => 1 - l ^ 2 * (1 - x ^ 2)) (-(2 * l * (1 - x ^ 2))) l := by
    simpa using ((hasDerivAt_pow 2 l).mul_const (1 - x ^ 2)).const_sub 1
  refine HasDerivAt.congr_deriv (f := Y x) (h1.sqrt h) ?_
  change _ / (2 * Y x l) = _
  have := (Y_pos (x := x) hl).ne'
  field_simp

theorem hasDerivAt_C (hl : l ^ 2 < 1) :
    HasDerivAt (fun l => x * Y x l + l * (1 - x ^ 2)) ((1 - x ^ 2) * (Y x l - l * x) / Y x l) l := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_Y (x := x) hl).const_mul x).add
    ((hasDerivAt_id l).mul_const (1 - x ^ 2))) ?_
  have := (Y_pos (x := x) hl).ne'
  field_simp
  ring

/-- If `ψ / k` has derivative `-1 / y`, the time of flight has derivative `-2 l² / y`. -/
theorem assemble {f : ℝ → ℝ} (hl : l ^ 2 < 1) (hu : 1 - x ^ 2 ≠ 0) (hf : HasDerivAt f (-1 / Y x l) l) :
    HasDerivAt (fun l => (f l - x + l * Y x l) / (1 - x ^ 2)) (-(2 * l ^ 2) / Y x l) l := by
  refine HasDerivAt.congr_deriv (((hf.sub_const x).add ((hasDerivAt_id l).mul (hasDerivAt_Y (x := x) hl))).div_const
    (1 - x ^ 2)) ?_
  have := (Y_pos (x := x) hl).ne'
  simp only [id]
  field_simp
  linear_combination Y_sq (x := x) hl.le

theorem hasDerivAt_TF (hx : -1 < x) (hl : l ^ 2 < 1) : HasDerivAt (TF x) (-(2 * l ^ 2) / Y x l) l := by
  have hy := Y_pos (x := x) hl
  have he : 0 < Y x l - l * x := sub_pos.2 ((le_abs_self _).trans_lt (abs_lt_Y hl))
  have hc := circle (x := x) hl.le
  rcases lt_trichotomy x 1 with h | rfl | h
  · have hu : 0 < 1 - x ^ 2 := by nlinarith
    have hk := sqrt_pos.2 hu
    have hpos : 0 < 1 - (x * Y x l + l * (1 - x ^ 2)) ^ 2 := by rw [hc]; positivity
    have hT : TF x = fun l => (arccos (x * Y x l + l * (1 - x ^ 2)) / √(1 - x ^ 2) - x + l * Y x l) / (1 - x ^ 2) := by
      funext l; simp [TF, h]
    rw [hT]
    refine assemble hl hu.ne' ?_
    have h1 := ((hasDerivAt_arccos (x := x * Y x l + l * (1 - x ^ 2)) (by intro h0; rw [h0] at hpos; norm_num at hpos)
      (by intro h0; rw [h0] at hpos; norm_num at hpos)).comp l (hasDerivAt_C hl)).div_const √(1 - x ^ 2)
    refine h1.congr_deriv ?_
    rw [hc, sqrt_mul hu.le, sqrt_sq he.le]
    have h2 := sq_sqrt hu.le
    generalize Y x l - l * x = e at he ⊢
    field_simp
    linarith
  · have hT : TF 1 = fun l => 2 / 3 * (1 - l ^ 3) := by funext l; simp [TF]
    have hY : Y 1 l = 1 := by simp [Y]
    rw [hT, hY]
    convert ((hasDerivAt_pow 3 l).const_sub 1).const_mul (2 / 3 : ℝ) using 1
    norm_num; ring
  · have hu : 0 < x ^ 2 - 1 := by nlinarith
    have hk := sqrt_pos.2 hu
    have h2 := sq_sqrt hu.le
    have hT : TF x = fun l => (log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x)) / √(x ^ 2 - 1) - x
        + l * Y x l) / (1 - x ^ 2) := by
      funext l; simp [TF, h.not_gt, h.ne']
    rw [hT]
    refine assemble hl (by linarith) ?_
    have hC : 0 < x * Y x l + l * (1 - x ^ 2) := by
      have := (le_abs_self (l * x)).trans_lt (abs_lt_Y (x := x) hl)
      rcases le_total 0 l with h0 | h0
      · nlinarith [Y_sq (x := x) hl.le]
      · nlinarith
    have hw : 0 < x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x) := by positivity
    have h0 : HasDerivAt (fun l => x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x))
        (-(√(x ^ 2 - 1) * (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x))) / Y x l) l := by
      refine HasDerivAt.congr_deriv ((hasDerivAt_C (x := x) hl).add
        (((hasDerivAt_Y (x := x) hl).sub ((hasDerivAt_id l).mul_const x)).const_mul √(x ^ 2 - 1))) ?_
      field_simp
      linear_combination (Y x l - l * x) * h2
    refine ((h0.log hw.ne').div_const √(x ^ 2 - 1)).congr_deriv ?_
    generalize x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x) = w at hw ⊢
    field_simp

theorem continuousOn_TF (hx : -1 < x) : ContinuousOn (TF x) (Icc (-1) 1) := by
  have hY : Continuous (Y x) := by unfold Y; fun_prop
  rcases lt_trichotomy x 1 with h | rfl | h
  · have hT : TF x = fun l => (arccos (x * Y x l + l * (1 - x ^ 2)) / √(1 - x ^ 2) - x + l * Y x l) / (1 - x ^ 2) := by
      funext l; simp [TF, h]
    rw [hT]
    have := continuous_arccos
    fun_prop
  · have hT : TF 1 = fun l => 2 / 3 * (1 - l ^ 3) := by funext l; simp [TF]
    rw [hT]; fun_prop
  · have hT : TF x = fun l => (log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x)) / √(x ^ 2 - 1) - x
        + l * Y x l) / (1 - x ^ 2) := by
      funext l; simp [TF, h.not_gt, h.ne']
    rw [hT]
    refine ContinuousOn.div_const (ContinuousOn.add (ContinuousOn.sub (ContinuousOn.div_const (ContinuousOn.log
      (by fun_prop) ?_) _) continuousOn_const) (by fun_prop)) _
    intro l hl
    have hl2 : l ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
    have h1 := le_abs_self (l * x) |>.trans (abs_le_Y (x := x) hl2)
    have h2 := circle (x := x) hl2
    have h3 : 0 ≤ x * Y x l + l * (1 - x ^ 2) := by
      rcases le_total 0 l with h0 | h0
      · nlinarith
      · nlinarith [Y_nonneg (x := x) (l := l), mul_nonneg (neg_nonneg.2 h0) (by nlinarith : 0 ≤ x ^ 2 - 1)]
    have h4 : 0 ≤ √(x ^ 2 - 1) * (Y x l - l * x) := mul_nonneg (sqrt_nonneg _) (by linarith)
    have h5 : 0 < x * Y x l + l * (1 - x ^ 2) := by
      refine lt_of_le_of_ne h3 fun h0 => ?_
      rw [← h0] at h2
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ x ^ 2 - 1) (sq_nonneg (Y x l - l * x))]
    linarith

theorem TF_one (hx : 0 ≤ x) : TF x 1 = 0 := by
  have hY : Y x 1 = x := by simp [Y, sqrt_sq hx]
  unfold TF
  rw [hY]
  have : x * x + 1 * (1 - x ^ 2) = 1 := by ring
  rw [this]
  split_ifs with h1 h2 <;> simp

theorem TF_neg_one (h0 : x ≤ 0) : TF x (-1) = π / (√(1 - x ^ 2) * (1 - x ^ 2)) := by
  have hY : Y x (-1) = -x := by
    have : (1 : ℝ) - (-1) ^ 2 * (1 - x ^ 2) = (-x) ^ 2 := by ring
    rw [Y, this, sqrt_sq (by linarith)]
  unfold TF
  rw [hY, ite_eq_left (by linarith), show x * -x + -1 * (1 - x ^ 2) = -1 by ring, arccos_neg_one]
  rw [show π / √(1 - x ^ 2) - x + -1 * -x = π / √(1 - x ^ 2) by ring, div_div]

/-- Comparison of two rows: the difference of the derivatives in `l`. -/
theorem hasDerivAt_diff {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (hl : l ^ 2 < 1) :
    HasDerivAt (fun l => TF a l - TF b l) (2 * l ^ 2 * (1 / Y b l - 1 / Y a l)) l := by
  convert (hasDerivAt_TF ha hl).sub (hasDerivAt_TF hb hl) using 1
  ring

theorem Y_le {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : Y a l ≤ Y b l := by
  apply sqrt_le_sqrt; nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg l)]

theorem Y_lt {a b : ℝ} (h : a ^ 2 < b ^ 2) (hl : l ^ 2 < 1) (h0 : l ≠ 0) : Y a l < Y b l := by
  apply sqrt_lt_sqrt
  · rw [rad]; nlinarith [sq_nonneg (l * a)]
  · have := mul_lt_mul_of_pos_left h (by positivity : 0 < l ^ 2); linarith

theorem sq_lt_of_mem (h : l ∈ Ioo (-1 : ℝ) 1) : l ^ 2 < 1 := by nlinarith [h.1, h.2]

theorem lt_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h1 : -1 ≤ l) (h2 : l < 1) : TF b l < TF a l := by
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  have hc := (continuousOn_TF (x := a) (by linarith)).sub (continuousOn_TF (x := b) (by linarith))
  have anti : AntitoneOn (fun l => TF a l - TF b l) (Icc (-1) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc ?_ ?_ <;> rw [interior_Icc] <;> intro t ht <;>
      have ht' := sq_lt_of_mem ht
    · exact (hasDerivAt_diff (by linarith) (by linarith) ht').differentiableAt.differentiableWithinAt
    · rw [(hasDerivAt_diff (by linarith) (by linarith) ht').deriv]
      have := one_div_le_one_div_of_le (Y_pos (x := a) ht') (Y_le (l := t) hsq.le)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have strict : StrictAntiOn (fun l => TF a l - TF b l) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left (by norm_num))) ?_
    rw [interior_Icc]; intro t ht
    have ht' : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    rw [(hasDerivAt_diff (by linarith) (by linarith) ht').deriv]
    have := one_div_lt_one_div_of_lt (Y_pos (x := a) ht') (Y_lt hsq ht' ht.1.ne')
    have h3 : 0 < 2 * t ^ 2 := by have := ht.1; positivity
    exact mul_neg_of_pos_of_neg h3 (by linarith)
  have hm : max l 0 < 1 := max_lt h2 one_pos
  have s1 := anti ⟨h1, h2.le⟩ ⟨h1.trans (le_max_left _ _), hm.le⟩ (le_max_left l 0)
  have s2 := strict ⟨le_max_right _ _, hm.le⟩ ⟨zero_le_one, le_rfl⟩ hm
  simp only [TF_one ha, TF_one (ha.trans hab.le), sub_self] at s2
  linarith [s1]

theorem lt_of_nonpos {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b ≤ 0) (h1 : -1 ≤ l) (h2 : l ≤ 1) :
    TF b l < TF a l := by
  have hsq : b ^ 2 < a ^ 2 := by nlinarith
  have hc := (continuousOn_TF (x := a) ha).sub (continuousOn_TF (x := b) (by linarith))
  have mono : MonotoneOn (fun l => TF a l - TF b l) (Icc (-1) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_ <;> rw [interior_Icc] <;> intro t ht <;>
      have ht' := sq_lt_of_mem ht
    · exact (hasDerivAt_diff ha (by linarith) ht').differentiableAt.differentiableWithinAt
    · rw [(hasDerivAt_diff ha (by linarith) ht').deriv]
      have := one_div_le_one_div_of_le (Y_pos (x := b) ht') (Y_le (l := t) hsq.le)
      exact mul_nonneg (by positivity) (by linarith)
  have s1 := mono ⟨le_rfl, by norm_num⟩ ⟨h1, h2⟩ h1
  have hu : 0 < 1 - a ^ 2 := by nlinarith
  have s2 : TF b (-1) < TF a (-1) := by
    rw [TF_neg_one (x := a) (by linarith), TF_neg_one hb]
    have hs : √(1 - a ^ 2) < √(1 - b ^ 2) := sqrt_lt_sqrt hu.le (by linarith)
    have hs0 := sqrt_pos.2 hu
    exact div_lt_div_of_pos_left pi_pos (by positivity) (mul_lt_mul hs (by linarith) hu (sqrt_nonneg _))
  simp only at s1
  linarith

/-- The time of flight strictly decreases in `x`, across `x = 1` included. -/
theorem strictAntiOn_TF (h1 : -1 ≤ l) (h2 : l < 1) : StrictAntiOn (fun x => TF x l) (Ioi (-1)) := by
  intro a ha b hb hab
  rcases le_total 0 a with h | h
  · exact lt_of_nonneg h hab h1 h2
  rcases le_total b 0 with h' | h'
  · exact lt_of_nonpos ha hab h' h1 h2.le
  rcases h.lt_or_eq with h3 | rfl
  · rcases h'.lt_or_eq with h4 | rfl
    · exact (lt_of_nonneg le_rfl h4 h1 h2).trans (lt_of_nonpos ha h3 le_rfl h1 h2.le)
    · exact lt_of_nonpos ha h3 le_rfl h1 h2.le
  · exact lt_of_nonneg le_rfl hab h1 h2

theorem antitone_l (hx : -1 < x) : AntitoneOn (TF x) (Icc (-1) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (continuousOn_TF hx) ?_ ?_ <;> rw [interior_Icc] <;>
    intro t ht <;> have ht' := sq_lt_of_mem ht
  · exact (hasDerivAt_TF hx ht').differentiableAt.differentiableWithinAt
  · rw [(hasDerivAt_TF hx ht').deriv]
    have := Y_pos (x := x) ht'
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) this.le

/-- A sign change encloses every root. -/
theorem root_mem {a b t : ℝ} (h1 : -1 ≤ l) (h2 : l < 1) (ha : -1 < a) (hb : -1 < b) (hx : -1 < x)
    (h : TF x l = t) (hta : t < TF a l) (htb : TF b l < t) : x ∈ Ioo a b := by
  have s := strictAntiOn_TF h1 h2
  exact ⟨(s.lt_iff_gt hx ha).1 (by simpa [h] using hta), (s.lt_iff_gt hb hx).1 (by simpa [h] using htb)⟩

/-- Two evaluations, at opposite corners, enclose the roots of a whole box of angle parameters and durations. -/
theorem root_mem_box {a b l₀ l₁ t₀ t₁ t : ℝ} (h0 : -1 ≤ l₀) (h1 : l₁ ≤ 1) (hl : l ∈ Icc l₀ l₁) (hl1 : l < 1)
    (ht : t ∈ Icc t₀ t₁) (ha : -1 < a) (hb : -1 < b) (hx : -1 < x) (h : TF x l = t) (hta : t₁ < TF a l₁)
    (htb : TF b l₀ < t₀) : x ∈ Ioo a b := by
  have m : l ∈ Icc (-1 : ℝ) 1 := ⟨h0.trans hl.1, hl.2.trans h1⟩
  refine root_mem m.1 hl1 ha hb hx h ?_ ?_
  · exact ht.2.trans_lt (hta.trans_le (antitone_l ha m ⟨m.1.trans hl.2, h1⟩ hl.2))
  · exact (antitone_l hb ⟨h0, hl.1.trans m.2⟩ m hl.1).trans_lt (htb.trans_le ht.1)

/-- The root decreases when the angle parameter or the duration grows. -/
theorem root_anti {l' x' t t' : ℝ} (h1 : -1 ≤ l) (h2 : l < 1) (hl : l ≤ l') (h3 : l' ≤ 1) (ht : t ≤ t')
    (hx : -1 < x) (hx' : -1 < x') (h : TF x l = t) (h' : TF x' l' = t') : x' ≤ x := by
  refine ((strictAntiOn_TF h1 h2).le_iff_ge hx hx').1 ?_
  simp only [h]
  linarith [antitone_l hx' ⟨h1, h2.le⟩ ⟨h1.trans hl, h3⟩ hl]

/-- `TF` is locally Lipschitz in `x` on the positive axis, so it is continuous at `x = 1`. -/
theorem lipschitz {d a b : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ha : d ≤ a) (hab : a ≤ b) (h1 : -1 ≤ l) (h2 : l ≤ 1) :
    TF a l - TF b l ≤ 2 * (b ^ 2 - a ^ 2) / d ^ 3 := by
  set K := (b ^ 2 - a ^ 2) / d ^ 3
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hK : 0 ≤ K := div_nonneg (by linarith) (by positivity)
  have hc := (continuousOn_TF (x := a) (by linarith)).sub (continuousOn_TF (x := b) (by linarith))
  have mono : MonotoneOn (fun l => TF a l - TF b l + K * l) (Icc (-1) 1) := by
    have D : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun l => TF a l - TF b l + K * l)
        (2 * t ^ 2 * (1 / Y b t - 1 / Y a t) + K * 1) t := fun t ht =>
      (hasDerivAt_diff (by linarith) (by linarith) (sq_lt_of_mem ht)).add ((hasDerivAt_id t).const_mul K)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.add (by fun_prop)) ?_ ?_ <;> rw [interior_Icc] <;>
      intro t ht <;> have ht' := sq_lt_of_mem ht
    · exact (D t ht).differentiableAt.differentiableWithinAt
    · rw [(D t ht).deriv]
      have low : ∀ z, d ≤ z → d ≤ Y z t := fun z hz => by
        apply le_sqrt_of_sq_le
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hz 2) (sq_nonneg t),
          mul_nonneg (by linarith : 0 ≤ 1 - t ^ 2) (by nlinarith : 0 ≤ 1 - d ^ 2)]
      have ya := low a ha
      have yb := low b (ha.trans hab)
      have pa := hd.trans_le ya
      have pb := hd.trans_le yb
      have e : 2 * t ^ 2 * (1 / Y b t - 1 / Y a t) =
          -(2 * t ^ 4 * (b ^ 2 - a ^ 2) / (Y a t * Y b t * (Y a t + Y b t))) := by
        field_simp
        linear_combination t ^ 2 * (Y_sq (x := a) ht'.le - Y_sq (x := b) ht'.le)
      have den : 2 * d ^ 3 ≤ Y a t * Y b t * (Y a t + Y b t) := by
        have := mul_le_mul ya yb hd.le pa.le
        have := mul_le_mul this (add_le_add ya yb) (by positivity) (by positivity)
        linarith
      have num : 2 * t ^ 4 * (b ^ 2 - a ^ 2) ≤ 2 * (b ^ 2 - a ^ 2) := by
        have : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
        nlinarith
      have key := div_le_div₀ (by linarith : 0 ≤ 2 * (b ^ 2 - a ^ 2)) num (by positivity) den
      have : 2 * (b ^ 2 - a ^ 2) / (2 * d ^ 3) = K := by rw [mul_div_mul_left _ _ two_ne_zero]
      rw [e]; linarith
  have := mono ⟨h1, h2⟩ ⟨by norm_num, le_rfl⟩ h2
  simp only [TF_one (hd.le.trans ha), TF_one ((hd.le.trans ha).trans hab)] at this
  rw [show 2 * (b ^ 2 - a ^ 2) / d ^ 3 = 2 * K by ring]
  nlinarith

/-- The hyperbolic branch is the paper's: the logarithm is the positive `ψ` with `cosh ψ = x y + l u`. -/
theorem cosh_branch (h : 1 < x) (hl : l ^ 2 < 1) :
    0 < log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x)) ∧
      cosh (log (x * Y x l + l * (1 - x ^ 2) + √(x ^ 2 - 1) * (Y x l - l * x))) = x * Y x l + l * (1 - x ^ 2) := by
  have hu : 0 < x ^ 2 - 1 := by nlinarith
  have he : 0 < Y x l - l * x := sub_pos.2 ((le_abs_self _).trans_lt (abs_lt_Y hl))
  have hS := mul_pos (sqrt_pos.2 hu) he
  have hc := circle (x := x) hl.le
  have hS2 : (√(x ^ 2 - 1) * (Y x l - l * x)) ^ 2 = (x * Y x l + l * (1 - x ^ 2)) ^ 2 - 1 := by
    rw [mul_pow, sq_sqrt hu.le]; linarith
  have hC : 0 < x * Y x l + l * (1 - x ^ 2) := by
    rcases le_total 0 l with h0 | h0
    · nlinarith [Y_sq (x := x) hl.le]
    · nlinarith [Y_pos (x := x) hl]
  generalize x * Y x l + l * (1 - x ^ 2) = C at *
  generalize √(x ^ 2 - 1) * (Y x l - l * x) = S at *
  have h1 : 1 ≤ C := by nlinarith
  refine ⟨log_pos (by linarith), ?_⟩
  rw [cosh_log (by linarith)]
  have : C + S ≠ 0 := by linarith
  field_simp
  linear_combination hS2

/-- A bound `c` on the slope in `l` bounds the change of `TF` between two values of `l`. -/
theorem slope {c m : ℝ} (hx : -1 < x) (hc : ∀ t ∈ Ioo (-1 : ℝ) 1, 2 * t ^ 2 ≤ c * Y x t) (h1 : -1 ≤ l) (hlm : l ≤ m)
    (h2 : m ≤ 1) : TF x l - TF x m ≤ c * (m - l) := by
  have D : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun l => TF x l + c * l) (-(2 * t ^ 2) / Y x t + c * 1) t := fun t ht =>
    (hasDerivAt_TF hx (sq_lt_of_mem ht)).add ((hasDerivAt_id t).const_mul c)
  have mono : MonotoneOn (fun l => TF x l + c * l) (Icc (-1) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((continuousOn_TF hx).add (by fun_prop)) ?_ ?_ <;>
      rw [interior_Icc] <;> intro t ht
    · exact (D t ht).differentiableAt.differentiableWithinAt
    · rw [(D t ht).deriv, neg_div]
      have := (div_le_iff₀ (Y_pos (x := x) (sq_lt_of_mem ht))).2 (hc t ht)
      linarith
  have := mono ⟨h1, hlm.trans h2⟩ ⟨h1.trans hlm, h2⟩ hlm
  simp only at this
  linarith

theorem continuousAt_TF (h1 : -1 ≤ l) (h2 : l ≤ 1) (hx : -1 < x) : ContinuousAt (fun x => TF x l) x := by
  rcases lt_or_ge x 1 with h | h
  · have hu : 0 < 1 - x ^ 2 := by nlinarith
    have hf : ContinuousAt (fun x => (arccos (x * Y x l + l * (1 - x ^ 2)) / √(1 - x ^ 2) - x + l * Y x l) /
        (1 - x ^ 2)) x := by
      have hY : Continuous fun x => Y x l := by unfold Y; fun_prop
      have := continuous_arccos
      have := (sqrt_pos.2 hu).ne'
      have := hu.ne'
      fun_prop (disch := assumption)
    refine hf.congr ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    simp [TF, mem_Iio.1 hz]
  · have key : ∀ z, 1 / 2 ≤ z → |TF z l - TF x l| ≤ 16 * |z ^ 2 - x ^ 2| := by
      intro z hz
      have mono := lipschitz (d := 1 / 2) (l := l) (by norm_num) (by norm_num) (a := z) (b := x) hz
      have mono' := lipschitz (d := 1 / 2) (l := l) (by norm_num) (by norm_num) (a := x) (b := z) (by linarith)
      have le : ∀ p q : ℝ, 0 ≤ p → p ≤ q → TF q l ≤ TF p l := by
        intro p q hp hpq
        rcases hpq.eq_or_lt with rfl | hpq
        · exact le_rfl
        rcases h2.lt_or_eq with h2 | rfl
        · exact (lt_of_nonneg hp hpq h1 h2).le
        · rw [TF_one hp, TF_one (hp.trans hpq.le)]
      rcases le_total z x with hzx | hzx
      · rw [abs_of_nonneg (by linarith [le z x (by linarith) hzx]), abs_of_nonpos (by nlinarith)]
        have := mono hzx h1 h2
        norm_num at this; linarith
      · rw [abs_of_nonpos (by linarith [le x z (by linarith) hzx]), abs_of_nonneg (by nlinarith)]
        have := mono' hzx h1 h2
        norm_num at this; linarith
    have lim : Filter.Tendsto (fun z => 16 * |z ^ 2 - x ^ 2|) (nhds x) (nhds 0) := by
      have : Continuous fun z : ℝ => 16 * |z ^ 2 - x ^ 2| := by fun_prop
      simpa using this.tendsto x
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [Ici_mem_nhds (show 1 / 2 < x by linarith)] with z hz
    exact key z hz

/-- Every positive duration has exactly one `x`. -/
theorem existsUnique_root {t : ℝ} (h1 : -1 < l) (h2 : l < 1) (ht : 0 < t) : ∃! x, -1 < x ∧ TF x l = t := by
  set u := 1 / (t + 8)
  have hu : 0 < u := by positivity
  have hu8 : u ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set a := -√(1 - u)
  have ha2 : a ^ 2 = 1 - u := by rw [neg_sq, sq_sqrt (by linarith)]
  have ha0 : a ≤ 0 := neg_nonpos.2 (sqrt_nonneg _)
  have ha : -1 < a := by nlinarith
  have low : t ≤ TF a l := by
    have s := slope (x := a) (c := 4) (l := -1) (m := l) ha (fun s hs => by
      have : 1 / 2 ≤ Y a s := by
        apply le_sqrt_of_sq_le
        rw [ha2]; nlinarith [sq_lt_of_mem hs, sq_nonneg s]
      nlinarith [sq_lt_of_mem hs]) le_rfl h1.le h2.le
    rw [TF_neg_one ha0, ha2, sub_sub_cancel] at s
    have r1 : √u ≤ 1 := sqrt_le_one.2 (by linarith)
    have r0 := sqrt_pos.2 hu
    have : π / u ≤ π / (√u * u) := div_le_div_of_nonneg_left pi_pos.le (by positivity) (by nlinarith)
    have e : π / u = π * (t + 8) := by simp [u]
    rw [e] at this
    nlinarith [two_le_pi]
  set b := max 1 (4 / t)
  have hb : 1 ≤ b := le_max_left _ _
  have high : TF b l ≤ t := by
    have s := slope (x := b) (c := 2 / b) (l := l) (m := 1) (by linarith) (fun s hs => by
      have hs' := sq_lt_of_mem hs
      have h3 := abs_le_Y (x := b) hs'.le
      rw [abs_mul, abs_of_pos (by linarith : 0 < b)] at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have h4 : s ^ 2 ≤ |s| := by
        rw [← sq_abs]; nlinarith [abs_nonneg s, abs_lt.2 hs]
      nlinarith) h1.le h2.le le_rfl
    rw [TF_one (by linarith), sub_zero] at s
    have : 4 / b ≤ t := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ ht).1 (le_max_right 1 (4 / t))
      linarith
    have e : 2 / b * (1 - l) ≤ 2 / b * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e' : 2 / b * 2 = 4 / b := by ring
    linarith
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc' (by linarith : a ≤ b)
    (fun z hz => (continuousAt_TF h1.le h2.le (ha.trans_le hz.1)).continuousWithinAt) ⟨high, low⟩
  exact ⟨x, ⟨ha.trans_le hx.1, hxt⟩, fun z hz =>
    (strictAntiOn_TF h1.le h2).injOn hz.1 (ha.trans_le hx.1) (hz.2.trans hxt.symm)⟩

end VRP.Tof
