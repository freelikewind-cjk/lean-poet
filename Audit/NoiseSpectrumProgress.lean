import PoetFormal.NoiseLargeDimension
import PoetFormal.PositiveMatrixMoments
import PoetFormal.MixingProduct
import PoetFormal.MixingPolynomial
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory PoetFormal
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

#print axioms matrix_frobenius_fourth_le
#print axioms matrix_frobenius_fourth_tail
#print axioms noise_block_centered_entry
#print axioms residualGramFluctuation_raw_fourth
#print axioms noise_blocks_fluctuation_tail
#print axioms sum_embedded_nonneg_le
#print axioms noiseBlockMeanGram_symmetric
#print axioms noise_block_mean_norm_le
#print axioms noise_block_norm_le_mean_add_fluctuation
#print axioms FixedFactorSource.noise_blocks_norm_source_tail
#print axioms noise_block_failure_dimension_bound
#print axioms FixedFactorSource.fluctuation_budget_nonneg
#print axioms FixedFactorSource.noise_blocks_norm_max_dimension_tail
#print axioms logarithmic_block_fourth_gate
#print axioms FixedFactorSource.logarithmic_noise_blocks_tail_tendsto
#print axioms noiseBlock_id
#print axioms noiseSelectionScale_eq_raw
#print axioms FixedFactorSource.noise_scale_fourth_tail
#print axioms FixedFactorSource.noise_scale_large_dimension_tail
#print axioms FixedFactorSource.noise_original_IC_large_dimension_tendsto
#print axioms exp_le_secant
#print axioms positive_matrix_exp_le_secant
#print axioms positive_matrix_individual_mgf
#print axioms positive_matrix_trace_mgf
#print axioms scalar_pow_le_exponential
#print axioms positive_matrix_trace_pow_le_exp
#print axioms positive_matrix_trace_moment
#print axioms integral_abs_le_one
#print axioms product_abs_le_one
#print axioms mixing_product_integral_comparison
#print axioms word_product_eq_grouped
#print axioms grouped_word_abs_le_one
#print axioms mixing_polynomial_integral_comparison
#print axioms mixing_polynomial_independent_comparison

namespace NoiseSpectrumExample
noncomputable section

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
instance : IsProbabilityMeasure law := ⟨by norm_num [law, ← two_mul, ENNReal.mul_inv_cancel]⟩

theorem integrable_law (f : ℝ → ℝ) : Integrable f law := by
  apply Integrable.smul_measure
  · exact (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  · norm_num

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = (f 0 + f 1) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, smul_eq_mul]
  norm_num
  ring

def U (ω : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => ω

/-- Two identical blocks of the same perfectly dependent columns are allowed. -/
theorem duplicate_dependent_blocks_tail :
    law.real {ω | ∃ _k : Fin 2, (2 : ℝ) < matrixFrobenius
      ((noiseBlock (U ω) (fun j : Fin 2 => j))ᵀ * noiseBlock (U ω) (fun j => j) -
        noiseBlockMeanGram law U (fun j : Fin 2 => j))} ≤ 1 / 8 := by
  have hm (s t : Fin 2) :
      (∫ ω, (residualGramFluctuation law U s t ω / Real.sqrt (1 : ℝ)) ^ 4 ∂law) ≤ 1 / 16 := by
    simp only [residualGramFluctuation, U, Matrix.of_apply, Fin.sum_univ_one]
    rw [integral_law]
    norm_num [integral_law]
  have h := noise_blocks_fluctuation_tail law U (by decide)
    (fun _ : Fin 2 => (id : Fin 2 → Fin 2)) (fun _ _ => integrable_law _)
    (a := 2) (M := 1 / 16) (by norm_num) (fun s t => by simpa only [Nat.cast_one] using hm s t)
  norm_num at h ⊢
  exact h

/-- The dimension factor is sharp for constant-entry matrices. -/
theorem constant_entry_fourth_sharp :
    matrixFrobenius (!![1,1;1,1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 4 = 16 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, matrixFrobenius_sq]
  norm_num [matrixEntrySquareSum, Fin.sum_univ_two]

theorem empty_noise_scale : noiseSelectionScale (0 : Matrix (Fin 0) (Fin 3) ℝ) = 0 := by
  simp [noiseSelectionScale]

def A : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,1]
theorem A_positive : A.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (!![1,0;1,1] : Matrix (Fin 2) (Fin 2) ℝ)
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]

theorem off_diagonal_trace_square : Matrix.trace (A ^ 2) = 7 := by
  norm_num [A, pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem off_diagonal_exponential_bound :
    7 ≤ 2 * Matrix.trace (NormedSpace.exp A) := by
  simpa [off_diagonal_trace_square] using positive_matrix_trace_pow_le_exp A_positive
    (l := 1) (by norm_num) 2

def coin (ω : ℝ) : ℝ := if ω ≤ 0 then -1 else 1
theorem coin_measurable : Measurable coin :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
theorem coin_bound : ∀ᵐ ω ∂law, |coin ω| ≤ 1 :=
  .of_forall fun ω => by unfold coin; split <;> norm_num

/-- The dependence correction cannot be deleted: this product discrepancy is exactly one. -/
theorem dependent_product_error :
    |(∫ ω, ∏ _i ∈ Finset.range 2, coin ω ∂law) -
      ∏ _i ∈ Finset.range 2, ∫ ω, coin ω ∂law| = 1 := by
  norm_num [integral_law, coin, Finset.prod_range_succ]

theorem dependent_product_comparison :
    |(∫ ω, ∏ _i ∈ Finset.range 2, coin ω ∂law) -
      ∏ _i ∈ Finset.range 2, ∫ ω, coin ω ∂law| ≤ 8 := by
  have h := mixing_product_integral_comparison
    (μ := law) (fun _ => borel ℝ) (fun _ => borel ℝ)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => coin)
    (fun _ _ _ => coin_measurable) (fun _ => coin_measurable) (fun _ => coin_bound)
    (α := 1) (fun _ => Mixing.alphaMixCoeff_le_one) 2
  norm_num at h ⊢
  exact h

/-- Single-summand independence is automatic; all nonzero mean and PSD inputs are discharged. -/
theorem constant_positive_moment :
    (∫ _ω : ℝ, Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 3) ∂law) ≤
      12 * Real.exp (Real.exp 1 - 1) := by
  have hn : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  have hind : RMT.MatrixBernsteinIndependent (fun _ : Fin 1 => fun _ : ℝ =>
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) law := by
    unfold RMT.MatrixBernsteinIndependent
    exact iIndepFun.of_subsingleton
  have h := (positive_matrix_trace_moment (μ := law)
    (fun _ : Fin 1 => fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (R := 1) (l := 1) (v := 1) (by norm_num) (by norm_num) hind
    (fun _ => integrable_const _) (fun _ => .of_forall fun _ => Matrix.PosSemidef.one)
    (fun _ => .of_forall fun _ => hn) (by simp) 3).2
  norm_num [RMT.matrixBernsteinSum, Nat.factorial] at h ⊢
  exact h

theorem repeated_word_grouping :
    groupedWordFactor (![0,1,0] : Fin 3 → ℕ) (![2,3,5] : Fin 3 → ℝ) 0 = 10 ∧
    groupedWordFactor (![0,1,0] : Fin 3 → ℕ) (![2,3,5] : Fin 3 → ℝ) 1 = 3 := by
  norm_num [groupedWordFactor, Finset.prod_filter, Fin.prod_univ_three]

/-- Repeated occurrences of a block retain their joint moment, not products of means. -/
theorem repeated_coin_group_moment :
    (∫ ω, groupedWordFactor (fun _ : Fin 2 => 0) (fun _ => coin ω) 0 ∂law) = 1 ∧
    (∫ ω, coin ω ∂law) ^ 2 = 0 := by
  norm_num [integral_law, groupedWordFactor, Finset.prod_filter, Fin.prod_univ_two, coin]

def copiesLaw : Measure (Fin 2 → ℝ) := Measure.pi fun _ => law
instance : IsProbabilityMeasure copiesLaw := by unfold copiesLaw; infer_instance
def copyCoin (j : ℕ) (ω : Fin 2 → ℝ) : ℝ := coin (ω (if j = 0 then 0 else 1))

/-- Two dependent blocks compared with two genuinely independent coordinate copies. -/
theorem actual_independent_copy_comparison :
    |(∫ ω, ∑ _w : Fin 1, ∏ _i ∈ Finset.range 2, coin ω ∂law) -
      (∫ ω, ∑ _w : Fin 1, ∏ i ∈ Finset.range 2, copyCoin i ω ∂copiesLaw)| ≤ 8 := by
  have hY (i : ℕ) : Measurable (copyCoin i) := coin_measurable.comp (measurable_pi_apply _)
  have hb (i : ℕ) : ∀ᵐ ω ∂copiesLaw, |copyCoin i ω| ≤ 1 := by
    have hc (x : ℝ) : |coin x| ≤ 1 := by unfold coin; split <;> norm_num
    exact .of_forall fun ω => hc _
  have hind : iIndepFun (fun i : Fin 2 => copyCoin i) copiesLaw := by
    have he : (fun i : Fin 2 => copyCoin i) = fun i ω => coin (ω i) := by
      funext i ω
      fin_cases i <;> rfl
    rw [he]
    exact iIndepFun_pi (μ := fun _ : Fin 2 => law) (fun _ => coin_measurable.aemeasurable)
  have hm (i : ℕ) : (∫ ω, coin ω ∂law) = ∫ ω, copyCoin i ω ∂copiesLaw := by
    symm
    exact integral_comp_eval (μ := fun _ : Fin 2 => law) coin_measurable.aestronglyMeasurable
  have h := mixing_polynomial_independent_comparison
    (μ := law) (ν := copiesLaw) (fun _ => borel ℝ) (fun _ => borel ℝ)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ : Fin 1 => fun _ => coin)
    (fun _ : Fin 1 => copyCoin) (fun _ _ _ _ => coin_measurable)
    (fun _ _ => coin_measurable) (fun _ _ => coin_bound)
    (α := 1) (fun _ => Mixing.alphaMixCoeff_le_one) 2
    (fun _ => hY) (fun _ => hb) (fun _ => hind) (fun _ i _ => hm i)
  norm_num only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero] at h
  exact h

end
end NoiseSpectrumExample

#print axioms NoiseSpectrumExample.duplicate_dependent_blocks_tail
#print axioms NoiseSpectrumExample.constant_entry_fourth_sharp
#print axioms NoiseSpectrumExample.empty_noise_scale
#print axioms NoiseSpectrumExample.A_positive
#print axioms NoiseSpectrumExample.off_diagonal_trace_square
#print axioms NoiseSpectrumExample.off_diagonal_exponential_bound
#print axioms NoiseSpectrumExample.dependent_product_error
#print axioms NoiseSpectrumExample.dependent_product_comparison
#print axioms NoiseSpectrumExample.constant_positive_moment
#print axioms NoiseSpectrumExample.repeated_word_grouping
#print axioms NoiseSpectrumExample.repeated_coin_group_moment
#print axioms NoiseSpectrumExample.actual_independent_copy_comparison
