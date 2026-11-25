import PoetFormal.AlignmentAsymptotic

open MeasureTheory PoetFormal
open scoped BigOperators Matrix

#print axioms matrixFrobenius_eq_norm
#print axioms matrixFrobenius_mul_le
#print axioms trace_transpose_mul_eq_energy
#print axioms frobenius_inner_bound
#print axioms gram_difference_frobenius_le
#print axioms normalized_columns_energy
#print axioms factorSampleGram_congruence
#print axioms factorSampleGram_normalized
#print axioms factorSampleGram_energy_control
#print axioms alignment_energy_bound
#print axioms normalized_cross_energy
#print axioms rotated_sample_gram_error
#print axioms sandwich_frobenius_bound
#print axioms alignment_defect_bound
#print axioms gram_identity_defects_equal
#print axioms pca_error_matrix_energy
#print axioms pca_alignment_defect_bound
#print axioms square_moment_abs_tail
#print axioms FixedFactorSource.factor_gram_product_error_eq
#print axioms FixedFactorSource.factor_gram_error_moment
#print axioms FixedFactorSource.factor_gram_error_tail
#print axioms FixedFactorSource.factor_gram_error_isBigO
#print axioms alignment_radius_mono
#print axioms FixedFactorSource.alignment_error_tail
#print axioms alignmentRate_tendsto_zero
#print axioms factorMeanRate_tendsto_zero
#print axioms factorMeanRate_le_alignmentRate_sq
#print axioms alignment_radius_rate_bound
#print axioms FixedFactorSource.alignment_error_isBigO
#print axioms FixedFactorSource.alignment_both_gram_errors_isBigO

-- Frobenius energy of I₂ is two, unlike the squared operator norm.
example : matrixFrobenius (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 2 := by
  rw [matrixFrobenius_sq]
  norm_num [matrixEntrySquareSum, Fin.sum_univ_two, Matrix.one_apply]

-- The two defects need not be the same matrix; their energies still agree.
example : let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
    (Rᵀ * R - 1) 0 0 ≠ (R * Rᵀ - 1) 0 0 ∧
    matrixFrobenius (Rᵀ * R - 1) ^ 2 = 24 ∧
    matrixFrobenius (R * Rᵀ - 1) ^ 2 = 24 := by
  dsimp only
  simp only [matrixFrobenius_sq]
  norm_num [matrixEntrySquareSum, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

-- The deterministic bound allows a nonorthogonal alignment R=2 and is sharp here.
example : let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let e := matrixFrobenius (Q - F * R) ^ 2
    matrixFrobenius (factorSampleGram F - 1) = 0 ∧
    matrixFrobenius (Rᵀ * R - 1) = 3 ∧
    2 * Real.sqrt e + e = 3 := by
  have hs : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [matrixFrobenius, matrixEntrySquareSum, factorSampleGram,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one, hs]

example {T : ℕ} (F : Matrix (Fin T) (Fin 0) ℝ) :
    matrixFrobenius (factorSampleGram F - 1) = 0 := by
  simp [matrixFrobenius, matrixEntrySquareSum]

namespace AlignmentExample
noncomputable section

theorem scalar_eigenvalue (Y : Matrix (Fin 1) (Fin 1) ℝ) :
    pcaEigenvalues Y (K := 1) (by omega) 0 = Y 0 0 ^ 2 := by
  have hq := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_gram Y (K := 1) (by omega))
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_one, Matrix.one_apply] at hq
  have hqne : pcaFactors Y (K := 1) (by omega) 0 0 ≠ 0 := by
    intro hz
    rw [hz] at hq
    norm_num at hq
  have he := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_eigen_equation Y (K := 1) (by omega))
  norm_num [timeGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_one, Matrix.diagonal_apply] at he
  apply mul_right_cancel₀ hqne
  nlinarith only [he]

def B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
def F : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
def U : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
def Y : Matrix (Fin 1) (Fin 1) ℝ := B * Fᵀ + U

-- Actual PCA from Y=3, independent of the eigenvector sign. This is a
-- deterministic example, not a complete stochastic POET source instance.
theorem actual_alignment_defect : pcaAlignmentDefect B F U (by omega) = 80 / 81 := by
  have hv : pcaEigenvalues Y (K := 1) (by omega) 0 = 9 := by
    rw [scalar_eigenvalue]
    norm_num [Y, B, F, U, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
  have hq := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_gram Y (K := 1) (by omega))
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_one, Matrix.one_apply] at hq
  have hr : pcaAlignmentTranspose B F U (by omega) 0 0 =
      pcaFactors Y (K := 1) (by omega) 0 0 / 9 := by
    unfold pcaAlignmentTranspose
    change (((1 : ℕ) : ℝ)⁻¹ • (Bᵀ * B * Fᵀ * pcaFactors Y (K := 1) (by omega) *
      Matrix.diagonal (fun k => (pcaEigenvalues Y (K := 1) (by omega) k)⁻¹))) 0 0 = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_one, Matrix.diagonal_apply_eq, hv, B, F, Matrix.of_apply, Nat.cast_one]
    ring
  have hsq : (pcaAlignmentTranspose B F U (by omega) 0 0) ^ 2 = 1 / 81 := by
    rw [hr]
    nlinarith only [hq]
  unfold pcaAlignmentDefect matrixFrobenius matrixEntrySquareSum
  simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply_eq, ← pow_two, hsq]
  rw [Real.sqrt_sq_eq_abs]
  norm_num

#print axioms actual_alignment_defect

end
end AlignmentExample
