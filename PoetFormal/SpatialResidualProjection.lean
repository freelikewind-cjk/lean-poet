import PoetFormal.SelectedThresholdedCovariance

/-! # Spatial projection identity for actual PCA residual covariance

Projecting on both sides keeps the residual common component quadratic. This
identity is used to improve on the generic first-order residual perturbation.
-/
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section

def loadingProjection {p K : ℕ} (L : Matrix (Fin p) (Fin K) ℝ) (lam : Fin K → ℝ) :
    Matrix (Fin p) (Fin p) ℝ := L * Matrix.diagonal (fun k => (lam k)⁻¹) * Lᵀ

theorem loadingProjection_symmetric {p K : ℕ}
    (L : Matrix (Fin p) (Fin K) ℝ) (lam : Fin K → ℝ) :
    (loadingProjection L lam)ᵀ = loadingProjection L lam := by
  simp only [loadingProjection,Matrix.transpose_mul,Matrix.diagonal_transpose,
    Matrix.transpose_transpose,Matrix.mul_assoc]

theorem loadingProjection_entry {p K : ℕ}
    (L : Matrix (Fin p) (Fin K) ℝ) (lam : Fin K → ℝ) (i j : Fin p) :
    loadingProjection L lam i j = ∑ k, L i k * (lam k)⁻¹ * L j k := by
  unfold loadingProjection
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]

theorem loadingProjection_fix {p K : ℕ}
    (L : Matrix (Fin p) (Fin K) ℝ) (lam : Fin K → ℝ)
    (hg : Lᵀ * L = Matrix.diagonal lam) (hlam : ∀ k, lam k ≠ 0) :
    loadingProjection L lam * L = L := by
  have hd : Matrix.diagonal (fun k => (lam k)⁻¹) * Matrix.diagonal lam = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hlam _),Matrix.diagonal_one]
  simp only [loadingProjection,Matrix.mul_assoc,hg,hd,Matrix.mul_one]

theorem loadingProjection_mul_sample {p K : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin p) (Fin K) ℝ) (lam : Fin K → ℝ)
    (he : S * L = L * Matrix.diagonal lam) (hlam : ∀ k, lam k ≠ 0) :
    S * loadingProjection L lam = L * Lᵀ := by
  have hd : Matrix.diagonal lam * Matrix.diagonal (fun k => (lam k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hlam _),Matrix.diagonal_one]
  rw [loadingProjection,← Matrix.mul_assoc,← Matrix.mul_assoc,he]
  simp only [Matrix.mul_assoc,hd,Matrix.one_mul]

theorem loadingProjection_residual_sandwich {p K : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin p) (Fin K) ℝ) (lam : Fin K → ℝ)
    (hS : Sᵀ = S) (hg : Lᵀ * L = Matrix.diagonal lam)
    (he : S * L = L * Matrix.diagonal lam) (hlam : ∀ k, lam k ≠ 0) :
    (1 - loadingProjection L lam) * S * (1 - loadingProjection L lam)ᵀ = S - L * Lᵀ := by
  have hright := loadingProjection_mul_sample S L lam he hlam
  have hleft : loadingProjection L lam * S = L * Lᵀ := by
    have h := congrArg Matrix.transpose hright
    simpa only [Matrix.transpose_mul,loadingProjection_symmetric,hS,Matrix.transpose_transpose] using h
  have hboth : loadingProjection L lam * S * loadingProjection L lam = L * Lᵀ := by
    rw [Matrix.mul_assoc,hright,← Matrix.mul_assoc,loadingProjection_fix L lam hg hlam]
  simp only [Matrix.transpose_sub,Matrix.transpose_one,loadingProjection_symmetric,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  rw [hboth,hright,hleft]
  abel

def pcaSpatialProjection {p T K : ℕ} (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    Matrix (Fin p) (Fin p) ℝ := loadingProjection (pcaLoadings Y hK) (pcaEigenvalues Y hK)

theorem pca_residual_covariance_spatial_projection {p T K : ℕ}
    (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) (hT : 0 < T)
    (hlam : ∀ k, pcaEigenvalues Y hK k ≠ 0) :
    residualSampleCovariance (pcaResidual Y hK) =
      (1 - pcaSpatialProjection Y hK) * residualSampleCovariance Y * (1 - pcaSpatialProjection Y hK)ᵀ := by
  have hS : (residualSampleCovariance Y)ᵀ = residualSampleCovariance Y := by
    ext i j
    exact residualSampleCovariance_symmetric Y j i
  rw [pcaSpatialProjection,loadingProjection_residual_sandwich _ _ _ hS
    (pcaLoadings_gram Y hK hT) (pcaLoadings_eigen_equation Y hK) hlam]
  exact pcaResidual_covariance Y hK hT

theorem loadingProjection_entry_bound {p K : ℕ}
    (L : Matrix (Fin p) (Fin K) ℝ) (lam : Fin K → ℝ) {b a : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hL : ∀ i k, |L i k| ≤ b)
    (hlam : ∀ k, |(lam k)⁻¹| ≤ a) (i j : Fin p) :
    |loadingProjection L lam i j| ≤ (K : ℝ) * b ^ 2 * a := by
  rw [loadingProjection_entry]
  calc
    _ ≤ ∑ k, |L i k * (lam k)⁻¹ * L j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin K, b * a * b := by
      apply Finset.sum_le_sum
      intro k _
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (hL i k) (hlam k) (abs_nonneg _) hb) (hL j k)
        (abs_nonneg _) (mul_nonneg hb ha)
    _ = _ := by simp; ring

end
end PoetFormal
