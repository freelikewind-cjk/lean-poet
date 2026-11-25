import PoetFormal.AlignmentEnergy
import PoetFormal.FactorRecoveryBounds

/-! # Actual PCA alignment defects from recovery and true-factor sampling

R is the stored alignment transpose Hᵀ. The two square Gram defects have
the same Frobenius norm, so both sides of C.10 follow from one bound.
-/

open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section
variable {T K p : ℕ}

theorem sandwich_frobenius_bound (R D : Matrix (Fin K) (Fin K) ℝ) :
    matrixFrobenius (Rᵀ * D * R) ≤ matrixFrobenius D * matrixFrobenius R ^ 2 := by
  have h := (matrixFrobenius_mul_le (Rᵀ * D) R).trans
    (mul_le_mul_of_nonneg_right (matrixFrobenius_mul_le Rᵀ D) (matrixFrobenius_nonneg R))
  rw [matrixFrobenius_transpose] at h
  convert h using 1
  ring

/-- A deterministic C.10 inequality with no assumed alignment bound. -/
theorem alignment_defect_bound (F Q : Matrix (Fin T) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) (hT : 0 < T)
    (hQ : Qᵀ * Q = (T : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ))
    (hcov : matrixFrobenius (factorSampleGram F - 1) ≤ 1 / 2) :
    let e := matrixFrobenius (Q - F * R) ^ 2 / (T : ℝ)
    matrixFrobenius (Rᵀ * R - 1) ≤
      matrixFrobenius (factorSampleGram F - 1) * (4 * (K : ℝ) + 4 * e) +
        2 * Real.sqrt ((K : ℝ) * e) + e := by
  have hid : Rᵀ * R - 1 = (Rᵀ * factorSampleGram F * R - 1) -
      Rᵀ * (factorSampleGram F - 1) * R := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [hid]
  have hg := rotated_sample_gram_error F Q R hT hQ
  have hr := alignment_energy_bound F Q R hT hQ hcov
  have hs := (sandwich_frobenius_bound R (factorSampleGram F - 1)).trans
    (mul_le_mul_of_nonneg_left hr (matrixFrobenius_nonneg _))
  have h := (matrixFrobenius_sub_le (Rᵀ * factorSampleGram F * R - 1)
    (Rᵀ * (factorSampleGram F - 1) * R)).trans (add_le_add hg hs)
  dsimp only
  linarith

theorem gram_identity_defects_equal (R : Matrix (Fin K) (Fin K) ℝ) :
    matrixFrobenius (Rᵀ * R - 1) = matrixFrobenius (R * Rᵀ - 1) := by
  apply (sq_eq_sq₀ (matrixFrobenius_nonneg _) (matrixFrobenius_nonneg _)).mp
  rw [← trace_transpose_mul_eq_energy, ← trace_transpose_mul_eq_energy]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_sub]
  have ht : (Rᵀ * R).trace = (R * Rᵀ).trace := Matrix.trace_mul_comm _ _
  have hq : (Rᵀ * R * (Rᵀ * R)).trace = (R * Rᵀ * (R * Rᵀ)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Rᵀ (R * Rᵀ * R)
  rw [ht, hq]

theorem pca_error_matrix_energy (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    matrixFrobenius (pcaFactors (B * Fᵀ + U) hK - F * pcaAlignmentTranspose B F U hK) ^ 2 / (T : ℝ) =
      pcaFactorMeanError B F U hK := by
  rw [matrixFrobenius_sq]
  simp only [matrixEntrySquareSum, pcaFactorMeanError, EuclideanSpace.real_norm_sq_eq,
    pcaFactorErrorRow, Matrix.sub_apply]

def pcaAlignmentDefect (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) : ℝ :=
  let R := pcaAlignmentTranspose B F U hK
  matrixFrobenius (Rᵀ * R - 1)

theorem pca_alignment_defect_bound (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hT : 0 < T) (hK : K ≤ T)
    (hcov : matrixFrobenius (factorSampleGram F - 1) ≤ 1 / 2) :
    pcaAlignmentDefect B F U hK ≤
      matrixFrobenius (factorSampleGram F - 1) * (4 * (K : ℝ) + 4 * pcaFactorMeanError B F U hK) +
        2 * Real.sqrt ((K : ℝ) * pcaFactorMeanError B F U hK) + pcaFactorMeanError B F U hK := by
  have h := alignment_defect_bound F (pcaFactors (B * Fᵀ + U) hK)
    (pcaAlignmentTranspose B F U hK) hT (pcaFactors_gram _ _) hcov
  dsimp only at h
  simpa only [pca_error_matrix_energy, pcaAlignmentDefect] using h

end
end PoetFormal
