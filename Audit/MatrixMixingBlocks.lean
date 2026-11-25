import PoetFormal.SeparatedNoiseBlocks
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory PoetFormal
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

#print axioms matrixEntryWord_card
#print axioms matrix_power_entry_word_sum
#print axioms matrix_word_value_grouped
#print axioms matrix_trace_power_word_sum
#print axioms matrixTraceWord_card_le
#print axioms matrix_trace_power_closed_word_sum
#print axioms matrixWordBlockFactor_continuous
#print axioms matrixWordBlockFactor_abs_le_one
#print axioms matrix_trace_power_factor_sum
#print axioms matrix_trace_mixing_independent_comparison
#print axioms matrix_entry_abs_le_operator_norm
#print axioms bounded_matrix_trace_power_integrable
#print axioms positive_matrix_mixing_trace_moment
#print axioms real_matrix_posSemidef_pow
#print axioms positive_matrix_norm_le_trace
#print axioms positive_matrix_norm_pow_le_trace_pow
#print axioms positive_matrix_mixing_norm_tail
#print axioms positive_matrix_norm_mono
#print axioms normalizedMatrixCutoff_measurable
#print axioms normalizedMatrixCutoff_norm_le
#print axioms normalizedMatrixCutoff_posSemidef
#print axioms normalizedMatrixCutoff_le
#print axioms normalizedMatrixCutoff_mean_bound
#print axioms matrix_sum_tail_cutoff
#print axioms positive_matrix_mixing_tail_with_cutoff
#print axioms spatialNoiseBlock_posSemidef
#print axioms spatialNoiseBlock_norm_eq
#print axioms spatialNoiseBlock_measurable
#print axioms FixedFactorSource.residual_coordinate_product_integrable
#print axioms FixedFactorSource.spatial_noise_block_measurable
#print axioms FixedFactorSource.spatial_noise_block_integrable
#print axioms FixedFactorSource.spatial_noise_block_mean
#print axioms FixedFactorSource.spatial_noise_blocks_mean_norm
#print axioms FixedFactorSource.spatial_noise_blocks_cutoff_tail
#print axioms Mixing.IsStrictlyStationary.alphaMixCoeff_shift
#print axioms FixedFactorSource.spatial_noise_blocks_source_tail
#print axioms separatedNoiseTimes_injective
#print axioms separatedNoiseTimes_past
#print axioms separatedNoiseTimes_future
#print axioms FixedFactorSource.separated_noise_blocks_source_tail

namespace MatrixMixingExample
noncomputable section

local instance {p : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) := borel _
local instance {p : ℕ} : BorelSpace (Matrix (Fin p) (Fin p) ℝ) := ⟨rfl⟩

def A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,1]
def X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![A,B]

theorem noncommuting_blocks : A * B ≠ B * A := by
  intro h
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [A,B,Matrix.mul_apply,Fin.sum_univ_two] at hh

/-- The erroneous commuting-binomial expansion would give 49 instead of 47. -/
theorem noncommutative_fourth_trace : Matrix.trace ((∑ j, X j) ^ 4) = 47 := by
  norm_num [X,A,B,Fin.sum_univ_two,Matrix.trace,Matrix.diag,Matrix.mul_apply,pow_succ]

theorem exact_closed_word_trace :
    (∑ w : MatrixTraceWord 2 2 4, ∏ b, matrixWordBlockFactor (X b) b 4 w.val.1 w.val.2) = 47 := by
  rw [← matrix_trace_power_closed_word_sum]
  exact noncommutative_fourth_trace

theorem repeated_block_entries :
    matrixWordBlockFactor (!![2,3;5,7] : Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 2)
      3 0 (0,1,(1,0,(0,0,()))) = 6 ∧
    matrixWordBlockFactor (!![11,13;17,19] : Matrix (Fin 2) (Fin 2) ℝ) (1 : Fin 2)
      3 0 (0,1,(1,0,(0,0,()))) = 17 := by
  norm_num [matrixWordBlockFactor]

theorem empty_and_zero_degree :
    Fintype.card (MatrixEntryWord 2 0 0) = 1 ∧
    Fintype.card (MatrixEntryWord 2 0 3) = 0 ∧
    Fintype.card (MatrixTraceWord 0 2 3) = 0 := by
  constructor
  · norm_num [matrixEntryWord_card]
  constructor
  · norm_num [matrixEntryWord_card]
  · have h := matrixTraceWord_card_le 0 2 3
    omega

def D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2,0]

private theorem norm_D : ‖D‖ = 2 := by
  change ‖Matrix.diagonal (![2,0] : Fin 2 → ℝ)‖ = 2
  rw [Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
    intro i
    fin_cases i <;> norm_num
  · have h := norm_le_pi_norm (![2,0] : Fin 2 → ℝ) (0 : Fin 2)
    norm_num at h
    exact h

theorem cutoff_includes_boundary : normalizedMatrixCutoff 2 D = Matrix.diagonal ![1,0] := by
  have hn : ‖D‖ = 2 := norm_D
  simp only [normalizedMatrixCutoff,hn,le_refl,ite_true]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D,Matrix.diagonal]

theorem cutoff_removes_large_block : normalizedMatrixCutoff 1 D = 0 := by
  have hn : ‖D‖ = 2 := norm_D
  norm_num [normalizedMatrixCutoff,hn]

def U : Matrix (Fin 2) (Fin 3) ℝ := !![1,2,3;4,5,6]

theorem rectangular_spatial_gram : spatialNoiseBlock U id = !![14,32;32,77] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spatialNoiseBlock,noiseBlock,U,Matrix.mul_apply,Fin.sum_univ_three]

theorem rectangular_gram_norms :
    ‖spatialNoiseBlock U id‖ = ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Uᵀ * U)‖ := by
  have hb : noiseBlock U id = U := rfl
  simpa only [hb] using spatialNoiseBlock_norm_eq U id

theorem actual_even_odd_indices :
    (separatedNoiseTimes (b := 2) (N := 2) (T := 8) 0 (by norm_num) 1 1).val = 5 ∧
    (separatedNoiseTimes (b := 2) (N := 2) (T := 8) 2 (by norm_num) 1 1).val = 7 := by
  norm_num [separatedNoiseTimes]

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
instance : IsProbabilityMeasure law := ⟨by norm_num [law, ← two_mul, ENNReal.mul_inv_cancel]⟩

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = (f 0 + f 1) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, smul_eq_mul]
  norm_num
  ring

def dependentPSD (_b : Fin 2) (ω : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  if ω = 0 then 0 else 1

theorem dependent_psd_second_moment :
    (∫ ω, Matrix.trace ((∑ b, dependentPSD b ω) ^ 2) ∂law) = 2 := by
  norm_num [integral_law,dependentPSD,Fin.sum_univ_two,Matrix.trace,Matrix.diag,Matrix.mul_apply,pow_two]
  norm_num [Matrix.ofNat_apply]

theorem dependent_psd_mixing_moment :
    (∫ ω, Matrix.trace ((∑ b, dependentPSD b ω) ^ 2) ∂law) ≤
      2 * Real.exp (Real.exp 1 - 1) + 32 := by
  have hM b : Measurable (dependentPSD b) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hp b : ∀ᵐ ω ∂law, (dependentPSD b ω).PosSemidef := by
    apply Filter.Eventually.of_forall
    intro ω
    unfold dependentPSD
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact Matrix.PosSemidef.one
  have hn b : ∀ᵐ ω ∂law, ‖dependentPSD b ω‖ ≤ 1 := by
    apply Filter.Eventually.of_forall
    intro ω
    unfold dependentPSD
    split_ifs <;> simp
  have hi b : (∫ ω, dependentPSD b ω ∂law) = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [law, integral_smul_measure, integral_add_measure
      (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
    norm_num [dependentPSD]
  have hm : ‖∑ b, ∫ ω, dependentPSD b ω ∂law‖ ≤ 1 := by
    simp only [hi,Fin.sum_univ_two,← add_smul]
    norm_num
  have h := (positive_matrix_mixing_trace_moment (μ := law) dependentPSD
    (fun _ => borel ℝ) (fun _ => borel ℝ) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ b _ => hM b) hM hp hn hm (α := 1) (by norm_num)
    (fun _ => Mixing.alphaMixCoeff_le_one) (l := 1) (by norm_num) 2).2
  norm_num [Nat.factorial] at h ⊢
  exact h

theorem joint_state_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Z : ℤ → Ω → ℝ × ℝ)
    (hs : Mixing.IsStrictlyStationary Z μ) (hm : ∀ t, Measurable (Z t)) :
    Mixing.alphaMixCoeff μ (Mixing.pastSigma Z 7) (Mixing.futureSigma Z 10) =
      Mixing.alphaMixCoeff μ (Mixing.pastSigma Z 0) (Mixing.futureSigma Z 3) := by
  exact hs.alphaMixCoeff_shift hm 7 3

/-- Instantiates the whole cutoff-to-mixing endpoint, with a nonzero mean matrix. -/
theorem constant_cutoff_tail :
    law.real {_ω : ℝ | (2 : ℝ) ≤ ‖∑ _b : Fin 1, D‖} ≤
      law.real {_ω : ℝ | ∃ _b : Fin 1, (2 : ℝ) < ‖D‖} +
        4 * Real.exp (Real.exp 1 - 1) + 32 := by
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hn : ‖D‖ = 2 := norm_D
  have h := positive_matrix_mixing_tail_with_cutoff (μ := law)
    (fun _ : Fin 1 => fun _ : ℝ => D) (fun _ => borel ℝ) (fun _ => borel ℝ)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => measurable_const)
    (fun _ => measurable_const) (fun _ => integrable_const _)
    (fun _ => Filter.Eventually.of_forall fun _ => hD) (R := 2) (v := 2) (by norm_num)
    (by simp [hn]) (α := 1) (by norm_num) (fun _ => Mixing.alphaMixCoeff_le_one)
    (l := 1) (x := 1) (by norm_num) (by norm_num) (k := 2) (by norm_num)
  norm_num [Nat.factorial] at h ⊢
  simpa only [add_assoc] using h

end
end MatrixMixingExample

#print axioms MatrixMixingExample.noncommuting_blocks
#print axioms MatrixMixingExample.noncommutative_fourth_trace
#print axioms MatrixMixingExample.exact_closed_word_trace
#print axioms MatrixMixingExample.repeated_block_entries
#print axioms MatrixMixingExample.empty_and_zero_degree
#print axioms MatrixMixingExample.cutoff_includes_boundary
#print axioms MatrixMixingExample.cutoff_removes_large_block
#print axioms MatrixMixingExample.rectangular_spatial_gram
#print axioms MatrixMixingExample.rectangular_gram_norms
#print axioms MatrixMixingExample.actual_even_odd_indices
#print axioms MatrixMixingExample.integral_law
#print axioms MatrixMixingExample.dependent_psd_second_moment
#print axioms MatrixMixingExample.dependent_psd_mixing_moment
#print axioms MatrixMixingExample.joint_state_shift
#print axioms MatrixMixingExample.constant_cutoff_tail
