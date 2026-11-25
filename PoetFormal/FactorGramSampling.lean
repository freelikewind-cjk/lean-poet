import PoetFormal.AlignmentDefect
import PoetFormal.FactorRecoveryAsymptotic

/-! # Sampling of the true factor Gram matrix

K is fixed, so the product second-moment bound suffices for its Frobenius
sampling rate. This does not replace the p-dimensional C.3 exponential bound.
-/

open MeasureTheory Filter
open scoped BigOperators Matrix Topology
namespace PoetFormal
noncomputable section

theorem square_moment_abs_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) {M a : ℝ} (ha : 0 < a)
    (hi : Integrable (fun ω => X ω ^ 2) μ) (hm : (∫ ω, X ω ^ 2 ∂μ) ≤ M) :
    μ.real {ω | a < |X ω|} ≤ M / a ^ 2 := by
  have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sq_nonneg (X ω)) hi (a ^ 2)
  have ht : μ.real {ω | a ^ 2 ≤ X ω ^ 2} ≤ M / a ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    nlinarith [hmark.trans hm]
  apply le_trans (measureReal_mono (μ := μ) (s₂ := {ω | a ^ 2 ≤ X ω ^ 2}) ?_) ht
  intro ω hω
  change a < |X ω| at hω
  change a ^ 2 ≤ X ω ^ 2
  nlinarith [abs_nonneg (X ω), sq_abs (X ω)]

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

def factorGramError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : ℝ :=
  matrixFrobenius (factorSampleGram (G.factors ω) - 1)

omit [IsProbabilityMeasure μ] in
theorem factorGramError_nonneg (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) :
    0 ≤ G.factorGramError ω := matrixFrobenius_nonneg _

theorem factor_gram_product_error_eq (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) :
    sampleProductError μ G.Z G.f G.f T ω = factorSampleGram (G.factors ω) - 1 := by
  have h := sampleProductError_eq_matrix_difference μ G.Z G.f G.stationary G.measurable_Z G.measurable_f G.hT ω
  have hw : processWindow (fun i s ω => G.f i (G.Z s ω)) T ω = (G.factors ω)ᵀ := by
    ext i t
    rfl
  have hp : processPopulationSecondMoment μ G.Z G.f = 1 := by
    ext i j
    simpa only [processPopulationSecondMoment, Matrix.of_apply, Matrix.one_apply] using G.factor_moment i j
  rw [hw, hp] at h
  simpa only [spatialSampleSecondMoment, Matrix.transpose_transpose, factorSampleGram] using h

theorem factor_gram_error_moment (G : FixedFactorSource Ω E μ p T K S) :
    Integrable (fun ω => G.factorGramError ω ^ 2) μ ∧
      (∫ ω, G.factorGramError ω ^ 2 ∂μ) ≤
        (K : ℝ) ^ 2 * productSamplingConstant S.bf S.rf S.bf S.rf S.c S.r / (T : ℝ) := by
  have hm := sampleProductError_moments_of_source μ G.Z G.f G.f G.stationary G.measurable_Z
    G.measurable_f G.measurable_f S.hbf S.hrf S.hbf S.hrf S.hc S.hr
    G.factor_tail G.factor_tail G.mixing G.hT
  have h := matrix_entry_square_integral_le μ (sampleProductError μ G.Z G.f G.f T)
    (fun i j => (hm i j).1) (fun i j => (hm i j).2)
  have he : (fun ω => G.factorGramError ω ^ 2) =
      (fun ω => matrixEntrySquareSum (sampleProductError μ G.Z G.f G.f T ω)) := by
    funext ω
    rw [G.factor_gram_product_error_eq]
    exact matrixFrobenius_sq _
  rw [he]
  refine ⟨h.1, ?_⟩
  simpa only [pow_two, mul_assoc] using h.2

theorem factor_gram_error_tail (G : FixedFactorSource Ω E μ p T K S) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a < |G.factorGramError ω|} ≤
      (K : ℝ) ^ 2 * productSamplingConstant S.bf S.rf S.bf S.rf S.c S.r / ((T : ℝ) * a ^ 2) := by
  have h := square_moment_abs_tail μ G.factorGramError ha G.factor_gram_error_moment.1 G.factor_gram_error_moment.2
  convert h using 1
  ring

end FixedFactorSource

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem factor_gram_error_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S) :
    IsBigOInProbability μ (fun n => (G n).factorGramError) (fun n => 1 / Real.sqrt (T n : ℝ)) := by
  intro δ hδ
  obtain ⟨A, hA, hbudget⟩ := inverse_square_budget_exists
    ((K : ℝ) ^ 2 * productSamplingConstant S.bf S.rf S.bf S.rf S.c S.r) δ hδ
  refine ⟨A, hA, Eventually.of_forall fun n => ?_⟩
  have ht : (0 : ℝ) < T n := by exact_mod_cast (G n).hT
  have hs : 0 < Real.sqrt (T n : ℝ) := Real.sqrt_pos.mpr ht
  have h := (G n).factor_gram_error_tail (div_pos hA hs)
  have he : (T n : ℝ) * (A / Real.sqrt (T n : ℝ)) ^ 2 = A ^ 2 := by
    rw [div_pow, Real.sq_sqrt ht.le]
    field_simp
  rw [he] at h
  simpa only [mul_one_div] using h.trans hbudget

end FixedFactorSource
end
end PoetFormal
