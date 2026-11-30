import PoetFormal.DCCSampleEstimator
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! One-step covariance forecasting in the stationary DCC sign submodel.
The predictor and its parameter estimate both use the same finite sample. -/

open MeasureTheory
open scoped MeasureTheory BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

theorem truncatedResponse_opNorm_le {N : ℕ} (history : ℕ → Fin N → ℝ) (T : ℕ)
    (hs : ∀ k i, history k i ^ 2 = 1) :
    ‖truncatedResponse history T‖ ≤ (4/3 : ℝ) * ((N : ℝ) + 1) := by
  have h0 : (0 : ℝ) ≤ 1/4 := by norm_num
  have hg : Summable (fun k : ℕ => (1/4 : ℝ)^k) :=
    summable_geometric_of_lt_one h0 (by norm_num)
  unfold truncatedResponse
  calc
    _ ≤ ∑ k ∈ Finset.range T, ‖(1/4 : ℝ)^k • lagMatrix (history k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range T, (1/4 : ℝ)^k * ((N : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
      exact mul_le_mul_of_nonneg_left (lagMatrix_opNorm_le _ (hs k)) (pow_nonneg h0 k)
    _ ≤ ∑' k : ℕ, (1/4 : ℝ)^k * ((N : ℝ) + 1) :=
      (hg.mul_right _).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one h0 (by norm_num)]
      norm_num

/-- Predict time n+2, using the n+1 observed sign vectors from time 1. -/
def sampleCopyForecast {N : ℕ} (i j : Fin N) (n : ℕ) (ω : SeedPath N) :
    Matrix (Fin N) (Fin N) ℝ :=
  truncatedForecast (sampleCopyEstimate i j n ω) (copyHistory ((n : ℤ)+2) ω) (n+1)

theorem sampleCopyForecast_depends_on_sample {N : ℕ} (i j : Fin N) (n : ℕ)
    {ω ξ : SeedPath N} (h : ∀ t : ℤ, 1 ≤ t → t ≤ (n : ℤ)+1 → copyPath t ω = copyPath t ξ) :
    sampleCopyForecast i j n ω = sampleCopyForecast i j n ξ := by
  unfold sampleCopyForecast truncatedForecast
  rw [sampleCopyEstimate_depends_on_sample i j n h]
  congr 2
  unfold truncatedResponse
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have he := h ((n : ℤ)+2-(k+1 : ℕ)) (by omega) (by omega)
  have hh : copyHistory ((n : ℤ)+2) ω k = copyHistory ((n : ℤ)+2) ξ k := by
    funext u
    simp only [copyHistory, copyCoordinate, he]
  rw [hh]

theorem sampleCopyForecast_measurable {N : ℕ} (i j : Fin N) (n : ℕ) :
    Measurable (sampleCopyForecast i j n) := by
  classical
  refine measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun v => ?_
  simp only [sampleCopyForecast, truncatedForecast, truncatedResponse, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, lagMatrix, Matrix.sub_apply, Matrix.vecMulVec_apply]
  refine measurable_const.add ((sampleCopyEstimate_measurable i j n).mul ?_)
  apply Finset.measurable_fun_sum
  intro k _
  exact measurable_const.mul
    (((copyCoordinate_measurable _ u).mul (copyCoordinate_measurable _ v)).sub measurable_const)

theorem stationaryCopyForecast_measurable {N : ℕ} (a : CopyParameter) (t : ℤ) :
    Measurable (stationaryCopyForecast (N := N) a t) := by
  refine measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun v => ?_
  simp_rw [stationaryCopyForecast_apply]
  exact (copyMomentEntry_measurable a t u v).mono
    ((copyPast_le_seedPast N t).trans (seedPast_le N t)) le_rfl

/-- Pointwise separation of parameter error and finite-history error. -/
theorem sampleCopyForecast_error_le {N : ℕ} (a : CopyParameter) (i j : Fin N)
    (n : ℕ) (ω : SeedPath N) :
    ‖sampleCopyForecast i j n ω - stationaryCopyForecast a ((n : ℤ)+2) ω‖ ≤
      ((4/3 : ℝ) * ((N : ℝ) + 1)) * |sampleCopyEstimate i j n ω - (a : ℝ)| +
        ((N : ℝ) + 1) * (1/4)^(n+1) / 3 := by
  let history := copyHistory ((n : ℤ)+2) ω
  let est := sampleCopyEstimate i j n ω
  let A := truncatedForecast est history (n+1)
  let B := truncatedForecast (a : ℝ) history (n+1)
  let C := fullHistoryForecast (a : ℝ) history
  have hs (k : ℕ) (k' : Fin N) : (history k k')^2 = 1 := signVector_sq _ _
  have hAB : A - B = (est - (a : ℝ)) • truncatedResponse history (n+1) := by
    simp only [A, B, truncatedForecast, add_sub_add_left_eq_sub, sub_smul]
  have ha0 : 0 ≤ (a : ℝ) := le_trans (by norm_num) a.property.1
  have ha1 : (a : ℝ) ≤ 1/4 := a.property.2
  have hscale : 0 ≤ ((N : ℝ) + 1) * (1/4 : ℝ)^(n+1) / (1-1/4) := by positivity
  change ‖A - C‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub A B C).trans
  apply add_le_add
  · rw [hAB, norm_smul, Real.norm_eq_abs, mul_comm |est - (a : ℝ)|]
    exact mul_le_mul_of_nonneg_right (truncatedResponse_opNorm_le history _ hs) (abs_nonneg _)
  · calc
      ‖B - C‖ ≤ |(a : ℝ)| * ((N : ℝ) + 1) * (1/4)^(n+1) / (1-1/4) :=
        forecast_truncation_error _ history _ hs
      _ ≤ (1/4 : ℝ) * (((N : ℝ) + 1) * (1/4)^(n+1) / (1-1/4)) := by
        rw [abs_of_nonneg ha0, mul_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right ha1 hscale
      _ = _ := by ring

private theorem quarterPower_le_inv_sqrt {n : ℕ} (hn : 0 < n) :
    (1/4 : ℝ)^(n+1) ≤ 1 / Real.sqrt n := by
  have hpow (m : ℕ) : (1/4 : ℝ)^m * ((m : ℝ)+1) ≤ 1 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ, mul_assoc]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  have hn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)
  have hs : Real.sqrt n ≤ ((n : ℝ)+1) := by
    have h := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith [sq_nonneg (Real.sqrt n - 1/2)]
  have hs' : Real.sqrt n ≤ ((n+1 : ℕ) : ℝ)+1 := by push_cast; linarith
  apply (le_div_iff₀ hn0).2
  exact (mul_le_mul_of_nonneg_left hs' (by positivity)).trans (hpow (n+1))

theorem sampleCopyForecast_expected_opNorm_error_le {N : ℕ} (a : CopyParameter) {i j : Fin N}
    (hij : i ≠ j) {n : ℕ} (hn : 0 < n) :
    (∫ ω, ‖sampleCopyForecast i j n ω - stationaryCopyForecast a ((n : ℤ)+2) ω‖
        ∂stationaryCopyLaw N a) ≤ 7 * ((N : ℝ) + 1) / Real.sqrt n := by
  let scale := (4/3 : ℝ) * ((N : ℝ)+1)
  let tail := ((N : ℝ)+1) * (1/4)^(n+1) / 3
  let err := fun ω => |sampleCopyEstimate i j n ω - (a : ℝ)|
  let loss := fun ω => ‖sampleCopyForecast i j n ω - stationaryCopyForecast a ((n : ℤ)+2) ω‖
  have herr : Integrable err (stationaryCopyLaw N a) :=
    sampleCopyEstimate_abs_error_integrable a i j n
  have hmeas : Measurable loss := by
    simpa only [loss, Pi.sub_apply] using
      ((sampleCopyForecast_measurable i j n).sub (stationaryCopyForecast_measurable a _)).norm
  have hbound : Integrable (fun ω => scale * err ω + tail) (stationaryCopyLaw N a) :=
    (herr.const_mul scale).add (integrable_const tail)
  have hloss : Integrable loss (stationaryCopyLaw N a) := hbound.mono' hmeas.aestronglyMeasurable
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact sampleCopyForecast_error_le a i j n ω)
  change (∫ ω, loss ω ∂stationaryCopyLaw N a) ≤ _
  calc
    _ ≤ ∫ ω, (scale * err ω + tail) ∂stationaryCopyLaw N a :=
      integral_mono hloss hbound (sampleCopyForecast_error_le a i j n)
    _ = scale * (∫ ω, err ω ∂stationaryCopyLaw N a) + tail := by
      rw [integral_add (herr.const_mul scale) (integrable_const tail), integral_const_mul]
      simp
    _ ≤ scale * (5 / Real.sqrt n) + (((N : ℝ) + 1) * (1 / Real.sqrt n)) / 3 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (sampleCopyEstimate_meanAbs_error_le a hij hn)
          (by dsimp [scale]; positivity)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (quarterPower_le_inv_sqrt hn) (by positivity)) (by norm_num)
    _ = _ := by dsimp [scale]; ring

/-- The risk bound against the actual matrix of conditional second moments.
The conditional mean vanishes by `stationaryCopy_condMean`. -/
theorem sampleCopyForecast_expected_condCovariance_error_le {N : ℕ} (a : CopyParameter)
    {i j : Fin N} (hij : i ≠ j) {n : ℕ} (hn : 0 < n) :
    let μ := stationaryCopyLaw N a
    let t := (n : ℤ)+2
    (∫ ω, ‖sampleCopyForecast i j n ω - Matrix.of (fun u v =>
      μ[(fun ξ => copyCoordinate t u ξ * copyCoordinate t v ξ) | copyPast N t] ω)‖ ∂μ) ≤
      7 * ((N : ℝ)+1) / Real.sqrt n := by
  dsimp only
  let μ := stationaryCopyLaw N a
  let t := (n : ℤ)+2
  have h : ∀ᵐ ω ∂μ, ∀ u v : Fin N,
      μ[(fun ξ => copyCoordinate t u ξ * copyCoordinate t v ξ) | copyPast N t] ω =
        stationaryCopyForecast a t ω u v :=
    ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => stationaryCopy_condCovariance a t u v
  refine le_trans ?_ (sampleCopyForecast_expected_opNorm_error_le a hij hn)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  have he : Matrix.of (fun u v =>
      μ[(fun ξ => copyCoordinate t u ξ * copyCoordinate t v ξ) | copyPast N t] ω) =
        stationaryCopyForecast a t ω := Matrix.ext hω
  rw [he]

end

end PoetFormal.DCC
