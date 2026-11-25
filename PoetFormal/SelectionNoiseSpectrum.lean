import PoetFormal.FactorSelectionUnderfit

/-! # Noise spectral control for the first overfitted principal component

This deterministic reduction uses the pinned StatsMLlib Eckart--Young--Mirsky
theorem. The source probability bound for this noise norm remains to prove.
-/
open scoped Matrix
namespace PoetFormal
noncomputable section

theorem euclidean_matrix_mul {p k T : ℕ}
    (A : Matrix (Fin p) (Fin k) ℝ) (B : Matrix (Fin k) (Fin T) ℝ) :
    Matrix.toEuclideanLin (A * B) = (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
  exact Matrix.toLin_mul (EuclideanSpace.basisFun (Fin T) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis (EuclideanSpace.basisFun (Fin p) ℝ).toBasis A B

def normalizedObservationMap {p T : ℕ} (Y : Matrix (Fin p) (Fin T) ℝ) :
    EuclideanSpace ℝ (Fin T) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
  (Real.sqrt (T : ℝ))⁻¹ • Matrix.toEuclideanLin Y

theorem normalizedObservationMap_gram {p T : ℕ} (Y : Matrix (Fin p) (Fin T) ℝ) :
    (normalizedObservationMap Y).adjoint.comp (normalizedObservationMap Y) =
      Matrix.toEuclideanLin (timeGram Y) := by
  have hc : (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ = (T : ℝ)⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg T)]
  have ht : (Matrix.toEuclideanLin Y).adjoint = Matrix.toEuclideanLin Yᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint Y).symm
  simp only [normalizedObservationMap, map_smulₛₗ, starRingEnd_apply, star_trivial,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hc, ht,
    ← euclidean_matrix_mul, timeGram, RingHom.id_apply]

theorem normalizedObservationMap_norm_sq {p T : ℕ} (U : Matrix (Fin p) (Fin T) ℝ) :
    ‖(normalizedObservationMap U).toContinuousLinearMap‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram U)‖ := by
  have he : ((normalizedObservationMap U).toContinuousLinearMap.adjoint).comp
      (normalizedObservationMap U).toContinuousLinearMap =
        Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram U) := by
    apply ContinuousLinearMap.ext
    intro x
    change ((normalizedObservationMap U).adjoint.comp (normalizedObservationMap U)) x = _
    rw [normalizedObservationMap_gram]
    rfl
  rw [pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self, he]

/-- Rank K signal cannot create a (K+1)st singular value larger than the noise.
The bound has no factor of two and no assumed factor estimation accuracy. -/
theorem first_overfit_eigenvalue_le_noise {p T K : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hKT : K < T) :
    timeEigenvalues (B * Fᵀ + U) ⟨K, hKT⟩ ≤
      ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram U)‖ := by
  let A : EuclideanSpace ℝ (Fin T) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    normalizedObservationMap (B * Fᵀ + U)
  let L : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Real.sqrt (T : ℝ))⁻¹ • Matrix.toEuclideanLin B
  let Q : EuclideanSpace ℝ (Fin T) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    L.comp (Matrix.toEuclideanLin Fᵀ)
  have hQ : Module.finrank ℝ Q.range ≤ K := by
    have hi : Q.range ≤ L.range := LinearMap.range_comp_le_range (Matrix.toEuclideanLin Fᵀ) L
    have hm : Module.finrank ℝ Q.range ≤ Module.finrank ℝ L.range := Submodule.finrank_mono hi
    have hl : Module.finrank ℝ L.range ≤ K := by
      simpa only [finrank_euclideanSpace, Fintype.card_fin] using LinearMap.finrank_range_le L
    exact hm.trans hl
  have hd : A - Q = normalizedObservationMap U := by
    dsimp only [A, Q, L, normalizedObservationMap]
    rw [map_add, euclidean_matrix_mul, smul_add, LinearMap.smul_comp, add_sub_cancel_left]
  have hs := LinearMap.eckartYoungMirsky_opNorm_lower_bound A Q (by simp) hKT hQ
  rw [hd] at hs
  have hs2 := pow_le_pow_left₀ (A.singularValues_nonneg K) hs 2
  rw [A.sq_singularValues_of_lt (by simp) hKT, normalizedObservationMap_norm_sq] at hs2
  have he : A.isSymmetric_adjoint_comp_self.eigenvalues (by simp) ⟨K, hKT⟩ =
      timeEigenvalues (B * Fᵀ + U) ⟨K, hKT⟩ := by
    congr 1
    exact normalizedObservationMap_gram _
  rw [he] at hs2
  exact hs2

theorem trailing_eigenvalue_le_noise {p T K : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (i : Fin T) (hi : K ≤ i.val) :
    timeEigenvalues (B * Fᵀ + U) i ≤
      ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram U)‖ :=
  (timeEigenvalues_antitone _ (show (⟨K, hi.trans_lt i.isLt⟩ : Fin T) ≤ i from hi)).trans
    (first_overfit_eigenvalue_le_noise B F U (hi.trans_lt i.isLt))

theorem pcaResidualLoss_gap_le_of_trailing_bound {p T K j : ℕ}
    (Y : Matrix (Fin p) (Fin T) ℝ) (hT : 0 < T) (hKj : K ≤ j) (hj : j ≤ T)
    {b : ℝ} (hb : ∀ i : Fin T, K ≤ i.val → timeEigenvalues Y i ≤ b) :
    pcaResidualLoss Y (hKj.trans hj) - pcaResidualLoss Y hj ≤
      ((j : ℝ) - K) * (b / p) := by
  induction j, hKj using Nat.le_induction with
  | base => simp
  | succ j hKj ih =>
    have hprev : j ≤ T := (Nat.le_succ j).trans hj
    have h := ih hprev
    have hs := pcaResidualLoss_step Y hj hT
    have he := div_le_div_of_nonneg_right (hb ⟨j, hj⟩ hKj) (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    push_cast
    nlinarith

theorem pcaResidualLoss_overfit_gain_le_noise {p T K j : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hT : 0 < T) (hKj : K ≤ j) (hj : j ≤ T) :
    pcaResidualLoss (B * Fᵀ + U) (hKj.trans hj) - pcaResidualLoss (B * Fᵀ + U) hj ≤
      ((j : ℝ) - K) *
        (‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram U)‖ / p) :=
  pcaResidualLoss_gap_le_of_trailing_bound _ hT hKj hj (trailing_eigenvalue_le_noise B F U)

end
end PoetFormal
