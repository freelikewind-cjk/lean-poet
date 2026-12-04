import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The population smoothing bias at the center of a logarithmic cusp.
The factor two in the normalized integral accounts for both halves of the
symmetric triangular kernel. -/

open Filter MeasureTheory Set
open scoped Topology Interval

namespace PoetFormal.EndogenousSpotCuspKernel

noncomputable section

/-- The positive half of the triangle multiplied by the power profile. -/
def trianglePower (δ u : ℝ) : ℝ := (1 - u) * u ^ δ

/-- Normalized symmetric triangular-kernel average of x^δ log(C/x) at zero. -/
def triangularBias (δ C h : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, (1 - u) * (h * u) ^ δ * Real.log (C / (h * u))

/-- The finite, bandwidth-independent term after factoring out h^δ. -/
def logMoment (δ : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, trianglePower δ u * Real.log u

private theorem trianglePower_continuous {δ : ℝ} (hδ : 0 ≤ δ) :
    Continuous (trianglePower δ) :=
  (continuous_const.sub continuous_id).mul (Real.continuous_rpow_const hδ)

/-- The coefficient of the logarithmic term, as an actual integral. -/
theorem triangle_power_integral {δ : ℝ} (hδ : 0 < δ) :
    2 * (∫ u in (0 : ℝ)..1, trianglePower δ u) = 2 / ((δ + 1) * (δ + 2)) := by
  have h1 : δ + 1 ≠ 0 := by linarith
  have h2 : δ + 1 + 1 ≠ 0 := by linarith
  have hi : (∫ u in (0 : ℝ)..1, trianglePower δ u) =
      ∫ u in (0 : ℝ)..1, (u ^ δ - u ^ (δ + 1)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro u hu
    dsimp only
    rw [trianglePower, Real.rpow_add_one hu.1.ne' δ]
    ring
  rw [hi, intervalIntegral.integral_sub
    ((Real.continuous_rpow_const hδ.le).intervalIntegrable _ _)
    ((Real.continuous_rpow_const (show 0 ≤ δ + 1 by linarith)).intervalIntegrable _ _),
    integral_rpow (Or.inl (show -1 < δ by linarith)),
    integral_rpow (Or.inl (show -1 < δ + 1 by linarith))]
  simp only [Real.one_rpow, Real.zero_rpow h1, Real.zero_rpow h2, sub_zero]
  field_simp
  all_goals nlinarith

/-- Exact separation of bandwidth and the two kernel moments. -/
theorem triangularBias_eq {δ C h : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hh : 0 < h) :
    triangularBias δ C h = h ^ δ *
      ((2 / ((δ + 1) * (δ + 2))) * Real.log (C / h) - logMoment δ) := by
  have hw := trianglePower_continuous hδ.le
  have hi : (∫ u in (0 : ℝ)..1,
        (1 - u) * (h * u) ^ δ * Real.log (C / (h * u))) =
      ∫ u in (0 : ℝ)..1, h ^ δ *
        (trianglePower δ u * Real.log (C / h) - trianglePower δ u * Real.log u) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro u hu
    dsimp only
    rw [Real.mul_rpow hh.le hu.1.le, Real.log_div hC.ne' (mul_ne_zero hh.ne' hu.1.ne'),
      Real.log_mul hh.ne' hu.1.ne', Real.log_div hC.ne' hh.ne', trianglePower]
    ring
  have hlog : IntervalIntegrable (fun u ↦ trianglePower δ u * Real.log u) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul hw.continuousOn
  have hconst : IntervalIntegrable (fun u ↦ trianglePower δ u * Real.log (C / h)) volume 0 1 :=
    (hw.intervalIntegrable _ _).mul_const _
  rw [triangularBias, hi, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    hconst hlog, intervalIntegral.integral_mul_const,
    ← triangle_power_integral hδ, logMoment]
  ring

theorem triangle_power_integral_one_third :
    2 * (∫ u in (0 : ℝ)..1, trianglePower (1 / 3) u) = 9 / 14 := by
  rw [triangle_power_integral (by norm_num : (0 : ℝ) < 1 / 3)]
  norm_num

/-- Dividing the population error by the claimed fixed-exponent power is unbounded. -/
theorem normalized_triangularBias_tendsto_atTop {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    Tendsto (fun h : ℝ ↦ triangularBias δ C h / h ^ δ) (𝓝[>] 0) atTop := by
  have hc : 0 < 2 / ((δ + 1) * (δ + 2)) := by positivity
  have hlog : Tendsto (fun h : ℝ ↦ Real.log C + -Real.log h) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hlim := tendsto_atTop_add_const_right _ (-logMoment δ) (hlog.const_mul_atTop hc)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  rw [triangularBias_eq hδ hC hp, Real.log_div hC.ne' hp.ne']
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hp δ)]
  ring

/-- The same bias in calendar-time coordinates, with bandwidth-normalized
triangular weight on the full interval from -h to h. -/
def calendarBias (δ C h : ℝ) : ℝ :=
  (∫ x in (-h)..h, (1 - |x| / h) * |x| ^ δ * Real.log (C / |x|)) / h

/-- Changing variables and reflecting the negative half gives the normalized integral. -/
theorem calendarBias_eq_triangularBias {δ C h : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hh : 0 < h) :
    calendarBias δ C h = triangularBias δ C h := by
  let f (x : ℝ) := (1 - |x| / h) * |x| ^ δ * Real.log (C / |x|)
  let g (u : ℝ) := (1 - |u|) * (h * |u|) ^ δ * Real.log (C / (h * |u|))
  have hfg (u : ℝ) : f (h * u) = g u := by
    simp [f, g, abs_mul, abs_of_pos hh, hh.ne']
  have hg (a b : ℝ) : IntervalIntegrable g volume a b := by
    have hw : Continuous (fun u : ℝ ↦ trianglePower δ |u|) :=
      (trianglePower_continuous hδ.le).comp continuous_abs
    have hz : IntervalIntegrable (fun u : ℝ ↦ trianglePower δ |u| * Real.log u) volume a b :=
      intervalIntegral.intervalIntegrable_log'.continuousOn_mul hw.continuousOn
    have hc : IntervalIntegrable (fun u : ℝ ↦ trianglePower δ |u| * Real.log (C / h))
        volume a b := (hw.intervalIntegrable _ _).mul_const _
    have heq : g = fun u : ℝ ↦ h ^ δ *
        (trianglePower δ |u| * Real.log (C / h) - trianglePower δ |u| * Real.log u) := by
      funext u
      by_cases hu : u = 0
      · simp [hu, g, trianglePower, Real.zero_rpow hδ.ne']
      · dsimp only [g]
        rw [Real.mul_rpow hh.le (abs_nonneg u),
          Real.log_div hC.ne' (mul_ne_zero hh.ne' (abs_ne_zero.mpr hu)),
          Real.log_mul hh.ne' (abs_ne_zero.mpr hu), Real.log_abs, Real.log_div hC.ne' hh.ne',
          trianglePower]
        ring
    rw [heq]
    exact (hc.sub hz).const_mul _
  have hchange := intervalIntegral.mul_integral_comp_mul_left
      (a := (-1 : ℝ)) (b := 1) (f := f) h
  simp only [mul_neg, mul_one, hfg] at hchange
  have hreflect : (∫ u in (-1 : ℝ)..0, g u) = ∫ u in (0 : ℝ)..1, g u := by
    simpa [g] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  have hpositive : (∫ u in (0 : ℝ)..1, g u) =
      ∫ u in (0 : ℝ)..1, (1 - u) * (h * u) ^ δ * Real.log (C / (h * u)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro u hu
    simp [g, abs_of_nonneg hu.1.le]
  change (∫ x in (-h)..h, f x) / h = _
  rw [← hchange, mul_div_cancel_left₀ _ hh.ne',
    ← intervalIntegral.integral_add_adjacent_intervals (hg (-1) 0) (hg 0 1),
    hreflect, hpositive, triangularBias, two_mul]

/-- The divergence is for the original two-sided normalized calendar-time convolution. -/
theorem normalized_calendarBias_tendsto_atTop {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    Tendsto (fun h : ℝ ↦ calendarBias δ C h / h ^ δ) (𝓝[>] 0) atTop := by
  apply (normalized_triangularBias_tendsto_atTop hδ hC).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [calendarBias_eq_triangularBias hδ hC hh]

/-- The leading coefficient in the actual calendar-time bias for exponent one third. -/
theorem calendarBias_one_third_eq {C h : ℝ} (hC : 0 < C) (hh : 0 < h) :
    calendarBias (1 / 3) C h =
      h ^ (1 / 3 : ℝ) * ((9 / 14) * Real.log (C / h) - logMoment (1 / 3)) := by
  rw [calendarBias_eq_triangularBias (by norm_num) hC hh,
    triangularBias_eq (by norm_num) hC hh]
  norm_num

/-- The ratio to the logarithmically corrected power converges to the positive kernel moment. -/
theorem calendarBias_div_logPower_tendsto {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    Tendsto (fun h : ℝ ↦ calendarBias δ C h / (h ^ δ * Real.log (1 / h)))
      (𝓝[>] 0) (𝓝 (2 / ((δ + 1) * (δ + 2)))) := by
  let c : ℝ := 2 / ((δ + 1) * (δ + 2))
  have hlog : Tendsto (fun h : ℝ ↦ Real.log (1 / h)) (𝓝[>] 0) atTop := by
    simpa [one_div, Function.comp_def] using
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hinv : Tendsto (fun h : ℝ ↦ (Real.log (1 / h))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hlim : Tendsto (fun h : ℝ ↦ c + (c * Real.log C - logMoment δ) * (Real.log (1 / h))⁻¹)
      (𝓝[>] 0) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := c * Real.log C - logMoment δ)).mul hinv)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, hlog.eventually_gt_atTop 0] with h hh hlogpos
  have hp : 0 < h := hh
  have heq : Real.log (C / h) = Real.log C + Real.log (1 / h) := by
    rw [Real.log_div hC.ne' hp.ne', one_div, Real.log_inv]
    ring
  rw [calendarBias_eq_triangularBias hδ hC hp, triangularBias_eq hδ hC hp, heq]
  change c + (c * Real.log C - logMoment δ) * (Real.log (1 / h))⁻¹ =
    h ^ δ * (c * (Real.log C + Real.log (1 / h)) - logMoment δ) /
      (h ^ δ * Real.log (1 / h))
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hp δ), hlogpos.ne']
  ring

end

end PoetFormal.EndogenousSpotCuspKernel
