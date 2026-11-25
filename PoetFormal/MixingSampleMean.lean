import PoetFormal.MixingProcess
import Mathlib.MeasureTheory.Measure.Real

/-! # Mean-square sampling error under stationary mixing

Unlike a maximum-entry exponential inequality, this controls one mean's
second moment. Summing these bounds over matrix entries will control the
Frobenius error normalized by the dimension, as needed for POET C.4.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
namespace PoetFormal.Mixing
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem IsStrictlyStationary.integral_shift {X : ℤ → Ω → ℝ}
    (hs : IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s)) (s k : ℤ) :
    (∫ ω, X (s + k) ω ∂μ) = ∫ ω, X s ω ∂μ := by
  have hl := hs 1 (fun _ => s) k
  have hm : StronglyMeasurable (fun x : Fin 1 → ℝ => x 0) :=
    (measurable_pi_apply 0).stronglyMeasurable
  have hleft := integral_map_of_stronglyMeasurable (μ := μ)
    (Measurable.of_eval fun _i : Fin 1 => hX (s + k)) hm
  have hright := integral_map_of_stronglyMeasurable (μ := μ)
    (Measurable.of_eval fun _i : Fin 1 => hX s) hm
  rw [hl] at hleft
  exact hleft.symm.trans hright

theorem IsStrictlyStationary.covariance_shift [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hs : IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    (h2 : ∀ s, MemLp (X s) 2 μ) (s t k : ℤ) :
    cov[X (s + k), X (t + k); μ] = cov[X s, X t; μ] := by
  rw [covariance_eq_sub (h2 (s + k)) (h2 (t + k)), covariance_eq_sub (h2 s) (h2 t)]
  change (∫ ω, X (s + k) ω * X (t + k) ω ∂μ) -
    (∫ ω, X (s + k) ω ∂μ) * (∫ ω, X (t + k) ω ∂μ) = _
  rw [hs.integral_mul_shift hX s t k, hs.integral_shift hX s k, hs.integral_shift hX t k]
  rfl

/-- Nonzero-mean observables, including products of coordinates, have the
same covariance envelope. No fourth moment of a centered variable is assumed. -/
theorem stationary_covariance_le_ordered [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hs : IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    (h4 : ∀ s, MemLp (X s) 4 μ) {D c r : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ s, (eLpNorm (X s) 4 μ).toReal ≤ D)
    (hmix : ∀ n : ℕ, alphaMixCoeff μ (pastSigma X 0) (futureSigma X n) ≤
      Real.exp (-c * (n : ℝ) ^ r)) (s t : ℤ) (hst : s ≤ t) :
    |cov[X s, X t; μ]| ≤ covarianceEnvelope D c r (t - s) := by
  let n := (t - s).toNat
  have hn : (n : ℤ) = t - s := Int.toNat_of_nonneg (sub_nonneg.mpr hst)
  have he : cov[X s, X t; μ] = cov[X 0, X n; μ] := by
    simpa only [zero_add, hn, sub_add_cancel] using
      hs.covariance_shift hX (fun j => (h4 j).mono_exponent (by norm_num)) 0 n s
  have h := abs_covariance_le_exp (pastSigma_le hX 0) (futureSigma_le hX n)
    (measurable_past X 0) (measurable_future X n) (h4 0) (h4 n)
    hD n (hbound 0) (hbound n) (hmix n)
  have hnabs : (t - s).natAbs = n := by omega
  simpa only [he, covarianceEnvelope, hnabs] using h

theorem stationary_covariance_le [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hs : IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    (h4 : ∀ s, MemLp (X s) 4 μ) {D c r : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ s, (eLpNorm (X s) 4 μ).toReal ≤ D)
    (hmix : ∀ n : ℕ, alphaMixCoeff μ (pastSigma X 0) (futureSigma X n) ≤
      Real.exp (-c * (n : ℝ) ^ r)) (s t : ℤ) :
    |cov[X s, X t; μ]| ≤ covarianceEnvelope D c r (s - t) := by
  rcases le_total s t with hst | hts
  · have h := stationary_covariance_le_ordered hs hX h4 hD hbound hmix s t hst
    simpa only [covarianceEnvelope, show t - s = -(s - t) by omega, Int.natAbs_neg] using h
  · have h := stationary_covariance_le_ordered hs hX h4 hD hbound hmix t s hts
    simpa only [covariance_comm (X t) (X s)] using h

end
end PoetFormal.Mixing

namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}

def centeredAverage (μ : Measure Ω) (X : Fin T → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ t, (X t ω - ∫ v, X t v ∂μ)) / (T : ℝ)

private theorem average_square (w : Fin T → ℝ) :
    ((∑ t, w t) / (T : ℝ)) ^ 2 = (∑ t, ∑ s, w s * w t) / (T : ℝ) ^ 2 := by
  rw [div_pow, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum, mul_comm]

theorem centeredAverage_square_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin T → Ω → ℝ) (h2 : ∀ t, MemLp (X t) 2 μ) :
    Integrable (fun ω => centeredAverage μ X ω ^ 2) μ := by
  have hi s t : Integrable (fun ω =>
      (X s ω - ∫ v, X s v ∂μ) * (X t ω - ∫ v, X t v ∂μ)) μ :=
    ((h2 s).sub (memLp_const _)).integrable_mul ((h2 t).sub (memLp_const _))
  have hsum := (integrable_finsetSum Finset.univ (fun t _ =>
    integrable_finsetSum Finset.univ (fun s _ => hi s t))).div_const ((T : ℝ) ^ 2)
  exact hsum.congr (.of_forall fun ω => (average_square (fun t => X t ω - ∫ v, X t v ∂μ)).symm)

theorem centeredAverage_square_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin T → Ω → ℝ) (h2 : ∀ t, MemLp (X t) 2 μ) :
    (∫ ω, centeredAverage μ X ω ^ 2 ∂μ) =
      (∑ t, ∑ s, cov[X s, X t; μ]) / (T : ℝ) ^ 2 := by
  have hi s t : Integrable (fun ω =>
      (X s ω - ∫ v, X s v ∂μ) * (X t ω - ∫ v, X t v ∂μ)) μ :=
    ((h2 s).sub (memLp_const _)).integrable_mul ((h2 t).sub (memLp_const _))
  simp_rw [centeredAverage, average_square]
  rw [integral_div, integral_finsetSum _ (fun t _ =>
    integrable_finsetSum Finset.univ (fun s _ => hi s t))]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [integral_finsetSum _ (fun s _ => hi s t)]
  rfl

theorem centeredAverage_mean_square_of_mixing (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℤ → Ω → ℝ) (hT : 0 < T)
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    (h4 : ∀ s, MemLp (X s) 4 μ) {D c r : ℝ} (hD : 0 ≤ D) (hc : 0 < c) (hr : 0 < r)
    (hbound : ∀ s, (eLpNorm (X s) 4 μ).toReal ≤ D)
    (hmix : ∀ n : ℕ, Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X n) ≤
      Real.exp (-c * (n : ℝ) ^ r)) :
    (∫ ω, centeredAverage μ (fun t : Fin T => X (t : ℤ)) ω ^ 2 ∂μ) ≤
      (∑' k : ℤ, Mixing.covarianceEnvelope D c r k) / (T : ℝ) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  rw [centeredAverage_square_integral μ _ (fun t => (h4 t).mono_exponent (by norm_num))]
  have hsum : (∑ t : Fin T, ∑ s : Fin T, cov[X (s : ℤ), X (t : ℤ); μ]) ≤
      (T : ℝ) * ∑' k : ℤ, Mixing.covarianceEnvelope D c r k := by
    calc
      _ ≤ ∑ t : Fin T, ∑ s : Fin T, Mixing.covarianceEnvelope D c r ((s : ℤ) - (t : ℤ)) := by
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro s _
        exact (le_abs_self _).trans (Mixing.stationary_covariance_le hs hX h4 hD hbound hmix s t)
      _ ≤ ∑ _t : Fin T, ∑' k : ℤ, Mixing.covarianceEnvelope D c r k :=
        Finset.sum_le_sum fun t _ => Mixing.sum_covarianceEnvelope_le_tsum D hc hr t
      _ = _ := by simp
  calc
    _ ≤ ((T : ℝ) * ∑' k : ℤ, Mixing.covarianceEnvelope D c r k) / (T : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = _ := by field_simp

end
end PoetFormal
