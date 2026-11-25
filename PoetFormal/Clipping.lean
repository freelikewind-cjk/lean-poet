import PoetFormal.LaplaceBounds

/-! # Actual symmetric clipping and centering

Clipping is the map max(-M,min(x,M)); centering subtracts its own expectation.
The expectation is not assumed unchanged by clipping.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def realClip (M x : ℝ) : ℝ := max (-M) (min x M)

theorem realClip_abs_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |realClip M x| ≤ M := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem realClip_eq_self {M x : ℝ} (hx : |x| ≤ M) : realClip M x = x := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  simp only [realClip, min_eq_left hr, max_eq_right hl]

theorem realClip_abs_le_self {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |realClip M x| ≤ |x| := by
  rw [abs_le]
  constructor
  · exact le_max_of_le_right (le_min (neg_abs_le x) (by linarith [abs_nonneg x]))
  · exact max_le (by linarith [abs_nonneg x]) ((min_le_left _ _).trans (le_abs_self _))

theorem realClip_measurable (M : ℝ) : Measurable (realClip M) :=
  measurable_const.max (measurable_id.min measurable_const)

theorem realClip_difference_tail {M N : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (x : ℝ) :
    |realClip M x - realClip N x| ≤ if N < |x| then 2 * |x| else 0 := by
  split_ifs with h
  · have ha := realClip_abs_le_self (hN.trans hNM) x
    have hb := realClip_abs_le_self hN x
    have ht := abs_sub_le (realClip M x) 0 (realClip N x)
    simp only [sub_zero, zero_sub, abs_neg] at ht
    linarith
  · have hx := le_of_not_gt h
    rw [realClip_eq_self (hx.trans hNM), realClip_eq_self hx]
    simp

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def centeredClip (M : ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  realClip M (X ω) - ∫ v, realClip M (X v) ∂μ

theorem clip_integrable {X : Ω → ℝ} (hX : Measurable X) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun ω => realClip M (X ω)) μ :=
  (bounded_memLp μ ((realClip_measurable M).comp hX)
    (.of_forall fun ω => realClip_abs_le hM (X ω)) 1).integrable le_rfl

omit [IsProbabilityMeasure μ] in
theorem centeredClip_measurable {X : Ω → ℝ} (hX : Measurable X) (M : ℝ) :
    Measurable (centeredClip μ M X) := ((realClip_measurable M).comp hX).sub_const _

theorem centeredClip_abs_le {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (ω : Ω) :
    |centeredClip μ M X ω| ≤ 2 * M := by
  have hm : |∫ v, realClip M (X v) ∂μ| ≤ M := by
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (.of_forall fun v => (show ‖realClip M (X v)‖ ≤ M by
        simpa only [Real.norm_eq_abs] using realClip_abs_le hM (X v)))
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  have h := abs_sub_le (realClip M (X ω)) 0 (∫ v, realClip M (X v) ∂μ)
  simp only [sub_zero, zero_sub, abs_neg] at h
  unfold centeredClip
  linarith [realClip_abs_le hM (X ω)]

theorem centeredClip_integral_zero {X : Ω → ℝ} (hX : Measurable X) {M : ℝ} (hM : 0 ≤ M) :
    (∫ ω, centeredClip μ M X ω ∂μ) = 0 := by
  unfold centeredClip
  rw [integral_sub (clip_integrable μ hX hM) (integrable_const _)]
  simp

theorem centered_change_L1 {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) :
    (∫ ω, |(X ω - ∫ v, X v ∂μ) - (Y ω - ∫ v, Y v ∂μ)| ∂μ) ≤
      2 * ∫ ω, |X ω - Y ω| ∂μ := by
  have hi := ((hX.sub (integrable_const (∫ v, X v ∂μ))).sub
    (hY.sub (integrable_const (∫ v, Y v ∂μ)))).abs
  have hd := (hX.sub hY).abs
  change Integrable (fun ω => |X ω - Y ω|) μ at hd
  change Integrable (fun ω => |(X ω - ∫ v, X v ∂μ) - (Y ω - ∫ v, Y v ∂μ)|) μ at hi
  have hb : |(∫ v, X v ∂μ) - ∫ v, Y v ∂μ| ≤ ∫ v, |X v - Y v| ∂μ := by
    rw [← integral_sub hX hY]
    exact abs_integral_le_integral_abs
  have h := integral_mono_ae hi (hd.add (integrable_const (∫ v, |X v - Y v| ∂μ))) ?_
  · change _ ≤ ∫ ω, |X ω - Y ω| + (∫ v, |X v - Y v| ∂μ) ∂μ at h
    rw [integral_add hd (integrable_const _)] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    linarith
  · filter_upwards with ω
    change |(X ω - ∫ v, X v ∂μ) - (Y ω - ∫ v, Y v ∂μ)| ≤
      |X ω - Y ω| + ∫ v, |X v - Y v| ∂μ
    have he : (X ω - ∫ v, X v ∂μ) - (Y ω - ∫ v, Y v ∂μ) =
        (X ω - Y ω) - ((∫ v, X v ∂μ) - ∫ v, Y v ∂μ) := by ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (le_refl _) hb)

end
end PoetFormal
