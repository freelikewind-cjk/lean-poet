import PoetFormal.FactorPCA
import Mathlib.Tactic.NormNum

open PoetFormal
open scoped Matrix BigOperators

#print axioms timeEigenvalues_antitone
#print axioms pcaFactors_gram
#print axioms pcaFactors_normalized
#print axioms pcaFactors_eigen_equation
#print axioms pcaResidual_normal_equation
#print axioms pca_factor_error_decomposition
#print axioms pca_loading_error_decomposition
#print axioms pcaResidual_covariance
#print axioms pcaLoadings_gram
#print axioms pcaLoadings_eigen_equation
#print axioms pcaEigenvalues_nonneg

-- No factors: the actual estimator leaves the entire observation matrix in the residual.
example {p T : ℕ} (Y : Matrix (Fin p) (Fin T) ℝ) :
    pcaResidual (K := 0) Y (Nat.zero_le _) = Y := by
  ext i t
  simp [pcaResidual]

-- Zero observations: repeated zero eigenvalues are allowed in the estimator;
-- this does not pretend that inverse-alignment hypotheses hold.
example {p T K : ℕ} (hK : K ≤ T) :
    pcaResidual (0 : Matrix (Fin p) (Fin T) ℝ) hK = 0 := by
  simp [pcaResidual, pcaLoadings]

-- A nonzero residual: Y=(1,3), normalized factor column Q=(1,1), T=2.
-- Actual residual (-1,1) has variance 1; sample second moment 5 minus fit 4.
example :
    let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ t => if t = 0 then 1 else 3
    let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let L := (1 / 2 : ℝ) • (Y * Q)
    ((1 / 2 : ℝ) • ((Y - L * Qᵀ) * (Y - L * Qᵀ)ᵀ)) 0 0 = 1 := by
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num

-- Concrete dimensions and nonorthogonal alignment: H=3 does not satisfy HᵀH=1.
-- The loading identity must still hold (its proof never assumes orthogonality).
example :
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
    let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun t _ => if t = 0 then 1 else 2
    let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let U : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ t => if t = 0 then 1 else -1
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 3
    ((1 / 2 : ℝ) • ((B * Fᵀ + U) * Q) - B * R) 0 0 = -3 := by
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num
