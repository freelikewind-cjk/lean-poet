import PoetFormal.Clipping
import PoetFormal.TailMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Exponentially small L1 loss from changing clipping levels

The clipping error is derived from the original marginal tail, rather than
assumed as a bound on an estimator. No symmetry or independence is required.
-/

open MeasureTheory
open scoped ENNReal
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_abs_indicator_le_sqrt {X : Ω → ℝ} (h2 : MemLp X 2 μ)
    {S : Set Ω} (hS : MeasurableSet S) :
    (∫ ω, S.indicator (fun v => |X v|) ω ∂μ) ≤
      Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * Real.sqrt (μ.real S) := by
  have hx : MemLp (fun ω => |X ω|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using h2.norm
  have hg : MemLp (S.indicator (fun _ : Ω => (1 : ℝ))) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat] using (memLp_const (1 : ℝ) (p := 2) (μ := μ)).indicator hS.nullMeasurableSet
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun ω => abs_nonneg (X ω))
    (.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) hx hg
  have hleft : (fun ω => |X ω| * S.indicator (fun _ : Ω => (1 : ℝ)) ω) =
      S.indicator (fun ω => |X ω|) := by
    funext ω
    by_cases hω : ω ∈ S <;> simp [Set.indicator, hω]
  have hright : (∫ ω, (S.indicator (fun _ : Ω => (1 : ℝ)) ω) ^ (2 : ℝ) ∂μ) = μ.real S := by
    have he : (fun ω => (S.indicator (fun _ : Ω => (1 : ℝ)) ω) ^ (2 : ℝ)) =
        S.indicator (fun _ : Ω => (1 : ℝ)) := by
      funext ω
      by_cases hω : ω ∈ S <;> simp [Set.indicator, hω]
    rw [he]
    change (∫ ω, S.indicator (1 : Ω → ℝ) ω ∂μ) = μ.real S
    exact integral_indicator_one hS
  rw [hleft, hright] at h
  simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h

theorem sqrt_second_moment_le_L4 {X : Ω → ℝ} (h4 : MemLp X 4 μ) :
    Real.sqrt (∫ ω, X ω ^ 2 ∂μ) ≤ (eLpNorm X 4 μ).toReal := by
  have hn : (eLpNorm X 2 μ).toReal = Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      h4.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_eq_rpow]
  rw [← hn]
  exact ENNReal.toReal_mono h4.eLpNorm_lt_top.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem tail_abs_integral_of_exp_tail {X : Ω → ℝ} (hX : Measurable X)
    {c r N : ℝ} (hc : 0 < c) (hr : 0 < r) (hN : 0 < N)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (Real.exp (-c * s ^ r))) :
    (∫ ω, {v | N < |X v|}.indicator (fun v => |X v|) ω ∂μ) ≤
      tailL4Budget c r * Real.exp (-c * N ^ r / 2) := by
  have h4 := memLp_four_of_exp_tail hX hc hr htail
  have hXa : Measurable (fun ω => |X ω|) := by simpa only [Real.norm_eq_abs] using hX.norm
  have hS : MeasurableSet {ω | N < |X ω|} := measurableSet_lt measurable_const hXa
  have h := integral_abs_indicator_le_sqrt (h4.1.mono_exponent (by norm_num)) hS
  have hm : μ.real {ω | N < |X ω|} ≤ Real.exp (-c * N ^ r) := by
    have he := ENNReal.toReal_mono (by finiteness) (htail N hN)
    simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using he
  have hs : Real.sqrt (μ.real {ω | N < |X ω|}) ≤ Real.exp (-c * N ^ r / 2) := by
    have he : Real.sqrt (Real.exp (-c * N ^ r)) = Real.exp (-c * N ^ r / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1
      ring
    exact (Real.sqrt_le_sqrt hm).trans_eq he
  exact h.trans (mul_le_mul ((sqrt_second_moment_le_L4 h4.1).trans h4.2) hs
    (Real.sqrt_nonneg _) (tailL4Budget_nonneg c r))

theorem clip_change_L1_of_exp_tail {X : Ω → ℝ} (hX : Measurable X)
    {c r M N : ℝ} (hc : 0 < c) (hr : 0 < r) (hN : 0 < N) (hNM : N ≤ M)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (Real.exp (-c * s ^ r))) :
    (∫ ω, |realClip M (X ω) - realClip N (X ω)| ∂μ) ≤
      2 * tailL4Budget c r * Real.exp (-c * N ^ r / 2) := by
  have h4 := (memLp_four_of_exp_tail hX hc hr htail).1
  have hXa : Measurable (fun ω => |X ω|) := by simpa only [Real.norm_eq_abs] using hX.norm
  have hS : MeasurableSet {ω | N < |X ω|} := measurableSet_lt measurable_const hXa
  have hi := ((clip_integrable μ hX (hN.le.trans hNM)).sub (clip_integrable μ hX hN.le)).abs
  have hj := ((h4.integrable (by norm_num)).abs.indicator hS).const_mul 2
  have hb := integral_mono_ae hi hj (.of_forall fun ω => ?_)
  · change _ ≤ ∫ ω, 2 * {v | N < |X v|}.indicator (fun v => |X v|) ω ∂μ at hb
    rw [integral_const_mul] at hb
    have h := mul_le_mul_of_nonneg_left (tail_abs_integral_of_exp_tail hX hc hr hN htail) (by norm_num : (0 : ℝ) ≤ 2)
    exact hb.trans (by nlinarith only [h])
  · change |realClip M (X ω) - realClip N (X ω)| ≤ _
    have h := realClip_difference_tail hN.le hNM (X ω)
    simpa only [Set.indicator, Set.mem_ofPred_eq, mul_ite, mul_zero] using h

theorem centeredClip_change_L1_of_exp_tail {X : Ω → ℝ} (hX : Measurable X)
    {c r M N : ℝ} (hc : 0 < c) (hr : 0 < r) (hN : 0 < N) (hNM : N ≤ M)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (Real.exp (-c * s ^ r))) :
    (∫ ω, |centeredClip μ M X ω - centeredClip μ N X ω| ∂μ) ≤
      4 * tailL4Budget c r * Real.exp (-c * N ^ r / 2) := by
  have h := centered_change_L1 μ (clip_integrable μ hX (hN.le.trans hNM)) (clip_integrable μ hX hN.le)
  have hb := mul_le_mul_of_nonneg_left (clip_change_L1_of_exp_tail hX hc hr hN hNM htail)
    (by norm_num : (0 : ℝ) ≤ 2)
  exact h.trans (by nlinarith only [hb])

end
end PoetFormal
