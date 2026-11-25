import PoetFormal.POETTheorem32
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory Filter PoetFormal
open scoped Topology Matrix Matrix.Norms.L2Operator

#print axioms FactorSourceParameters.precisionRadius_nonneg
#print axioms FactorSourceParameters.precisionRadius_mono
#print axioms FactorSourceParameters.precisionRadius_scale
#print axioms FixedFactorSource.population_loading_row_bound
#print axioms FixedFactorSource.population_loading_opNorm_bound
#print axioms FixedFactorSource.population_noise_opNorm_bound
#print axioms FixedFactorSource.population_loading_gram_coercive
#print axioms FixedFactorSource.selected_thresholded_residual_isHermitian
#print axioms FixedFactorSource.selected_full_precision_on_events
#print axioms FixedFactorSource.selectedPOETCovariance_measurable
#print axioms FixedFactorSource.selectedPOETInverseError_measurable
#print axioms FixedFactorSource.selected_POET_singular_event_measurable
#print axioms FixedFactorSource.selected_full_precision_joint_tail
#print axioms joint_tail_rate_conclusions
#print axioms FixedFactorSource.selected_full_precision_transfer
#print axioms FixedFactorSource.selected_POET_precision_approximate_sparse
#print axioms FixedFactorSource.selected_POET_precision_exact_sparse
#print axioms FixedFactorSource.selected_POET_theorem_3_2_approximate_sparse
#print axioms FixedFactorSource.selected_POET_theorem_3_2_exact_sparse

namespace FullPrecisionExample
noncomputable section

-- A genuine triangular probability example for joint tails. This is not a
-- POET source model: its role is to test rare singularity without discarding
-- the actual inverse error on the singular branch.
def law (n : ℕ) : Measure (Fin (n + 1)) := Measure.uniformOfFinset Finset.univ

instance (n : ℕ) : IsProbabilityMeasure (law n) := ⟨by
  simp [law, Measure.uniformOfFinset_apply, ENNReal.div_self]⟩

def estimator (n : ℕ) (ω : Fin (n + 1)) : Matrix (Fin 1) (Fin 1) ℝ := if ω = 0 then 0 else 1
def error (n : ℕ) (ω : Fin (n + 1)) : ℝ := ‖(estimator n ω)⁻¹ - 1‖
def rate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem singular_iff (n : ℕ) (ω : Fin (n + 1)) : ¬ IsUnit (estimator n ω) ↔ ω = 0 := by
  by_cases h : ω = 0 <;> simp [estimator, h]

theorem actual_error (n : ℕ) (ω : Fin (n + 1)) : error n ω = if ω = 0 then 1 else 0 := by
  by_cases h : ω = 0 <;> simp [error, estimator, h]

theorem joint_probability (n : ℕ) :
    (law n).real {ω | ¬ IsUnit (estimator n ω) ∨ (1 : ℝ) * rate n < |error n ω|} = rate n := by
  have hr : 0 ≤ rate n := by unfold rate; positivity
  have he : {ω | ¬ IsUnit (estimator n ω) ∨ (1 : ℝ) * rate n < |error n ω|} = {0} := by
    ext ω
    by_cases h : ω = 0 <;> simp [singular_iff, actual_error, h, not_lt_of_ge hr]
  rw [he]
  simp [law, Measure.real, rate, ENNReal.toReal_inv, ENNReal.toReal_add]

theorem rate_tendsto_zero : Tendsto rate atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn

theorem rare_singular_inverse_conclusions :
    Tendsto (fun n => (law n).real {ω | ¬ IsUnit (estimator n ω)}) atTop (𝓝 0) ∧
      IsBigOInProbability law error rate ∧ ConvergesToZeroInProbability law error := by
  apply joint_tail_rate_conclusions law _ error rate rate_tendsto_zero
  intro δ hδ
  refine ⟨1, zero_lt_one, ?_⟩
  simpa only [Set.mem_ofPred_eq, joint_probability] using rate_tendsto_zero.eventually_le_const hδ

theorem actual_hard_threshold_inverse_measurable
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
    {p T K M : ℕ} {S : FactorSourceParameters} (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) : Measurable (G.selectedPOETInverseError hM g C hardThreshold) :=
  G.selectedPOETInverseError_measurable hM g C hardThreshold hardThreshold_measurable

theorem actual_hard_threshold_singularity_measurable
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
    {p T K M : ℕ} {S : FactorSourceParameters} (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) : MeasurableSet {ω | ¬ IsUnit (G.selectedPOETCovariance hM g C hardThreshold ω)} :=
  G.selected_POET_singular_event_measurable hM g C hardThreshold hardThreshold_measurable

end
end FullPrecisionExample

#print axioms FullPrecisionExample.singular_iff
#print axioms FullPrecisionExample.actual_error
#print axioms FullPrecisionExample.joint_probability
#print axioms FullPrecisionExample.rate_tendsto_zero
#print axioms FullPrecisionExample.rare_singular_inverse_conclusions
#print axioms FullPrecisionExample.actual_hard_threshold_inverse_measurable
#print axioms FullPrecisionExample.actual_hard_threshold_singularity_measurable
