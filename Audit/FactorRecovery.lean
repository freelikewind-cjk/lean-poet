import PoetFormal.FactorRecoverySource

open MeasureTheory PoetFormal
open scoped BigOperators Matrix

#print axioms weighted_residual_pair
#print axioms weighted_eta_entry
#print axioms weighted_xi_entry
#print axioms pca_source_sum_entry
#print axioms pca_factor_error_four_terms
#print axioms norm_add_four_sq_le
#print axioms pca_factor_error_norm_sq_le
#print axioms pca_factor_error_components_bound
#print axioms pca_factor_mean_error_components
#print axioms four_contribution_outer_tail
#print axioms pca_factor_mean_error_outer_tail
#print axioms pca_factor_mean_error_moment_tail
#print axioms pca_factor_mean_error_of_source

namespace RecoveryExample
noncomputable section

-- A real selected PCA direction, not an arbitrarily supplied factor matrix.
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

theorem eigenvalue_nine : pcaEigenvalues Y (K := 1) (by omega) 0 = 9 := by
  rw [scalar_eigenvalue]
  norm_num [Y, B, F, U, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]

theorem error_coordinate : pcaFactorErrorRow B F U (by omega) 0 0 =
    (8 / 9 : ℝ) * pcaFactors Y (K := 1) (by omega) 0 0 := by
  change pcaFactors Y (K := 1) (by omega) 0 0 -
    (F * pcaAlignmentTranspose B F U (by omega)) 0 0 = _
  unfold pcaAlignmentTranspose
  change pcaFactors Y (K := 1) (by omega) 0 0 -
    (F * (((1 : ℕ) : ℝ)⁻¹ • (Bᵀ * B * Fᵀ * pcaFactors Y (K := 1) (by omega) *
      Matrix.diagonal (fun k => (pcaEigenvalues Y (K := 1) (by omega) k)⁻¹)))) 0 0 = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_one, Matrix.diagonal_apply_eq, eigenvalue_nine, B, F, Matrix.of_apply,
    Nat.cast_one]
  ring

-- The nonzero actual PCA error is checked without choosing the eigenvector sign.
-- This is a deterministic regression example, not a full POET probability model.
theorem nonzero_actual_error : pcaFactorMeanError B F U (by omega) = 64 / 81 := by
  have hq := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_gram Y (K := 1) (by omega))
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_one, Matrix.one_apply] at hq
  simp only [pcaFactorMeanError, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    Nat.cast_one, div_one, error_coordinate]
  nlinarith only [hq]

#print axioms nonzero_actual_error

-- A zero observation has no positive spectral event. The bad event cannot
-- be silently omitted from the assembled probability statement.
example : pcaEigenvalues (0 : Matrix (Fin 1) (Fin 1) ℝ) (K := 1) (by omega) 0 < 1 := by
  rw [scalar_eigenvalue]
  norm_num

end
end RecoveryExample

example {p T : ℕ} (B : Matrix (Fin p) (Fin 0) ℝ)
    (F : Matrix (Fin T) (Fin 0) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) :
    pcaFactorMeanError B F U (Nat.zero_le T) = 0 := by
  have hz t : pcaFactorErrorRow B F U (Nat.zero_le T) t = 0 := Subsingleton.elim _ _
  simp [pcaFactorMeanError, hz]
