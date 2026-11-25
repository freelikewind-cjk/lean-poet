import PoetFormal.LoadingAsymptotic

open PoetFormal MeasureTheory
open scoped BigOperators Matrix
namespace LoadingRecoveryExample
noncomputable section

theorem sign_sensitive_product :
    ((!![1, -2] : Matrix (Fin 1) (Fin 2) ℝ) * (!![3; 4] : Matrix (Fin 2) (Fin 1) ℝ)) 0 0 = -5 := by
  norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem scalar_eigenvalue (Y : Matrix (Fin 1) (Fin 1) ℝ) :
    pcaEigenvalues Y (K := 1) (by omega) 0 = Y 0 0 ^ 2 := by
  have hq := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_gram Y (K := 1) (by omega))
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_one, Matrix.one_apply] at hq
  have hn : pcaFactors Y (K := 1) (by omega) 0 0 ≠ 0 := by intro h; rw [h] at hq; norm_num at hq
  have he := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_eigen_equation Y (K := 1) (by omega))
  norm_num [timeGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_one, Matrix.diagonal_apply] at he
  apply mul_right_cancel₀ hn
  nlinarith only [he]

def B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
def F : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
def U : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
def Y : Matrix (Fin 1) (Fin 1) ℝ := B * Fᵀ + U
def Q : Matrix (Fin 1) (Fin 1) ℝ := pcaFactors Y (K := 1) (by omega)
def R : Matrix (Fin 1) (Fin 1) ℝ := pcaAlignmentTranspose B F U (by omega)

theorem actual_scalar_facts : Q 0 0 ^ 2 = 1 ∧ R 0 0 = Q 0 0 / 9 := by
  have hq := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_gram Y (K := 1) (by omega))
  have hq' : Q 0 0 ^ 2 = 1 := by
    simpa only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_one, Matrix.one_apply_eq, Nat.cast_one, one_mul, pow_two] using hq
  refine ⟨hq', ?_⟩
  have hv : pcaEigenvalues Y (K := 1) (by omega) 0 = 9 := by
    rw [scalar_eigenvalue]
    norm_num [Y,B,F,U,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one]
  unfold R pcaAlignmentTranspose
  change (((1 : ℕ) : ℝ)⁻¹ • (Bᵀ * B * Fᵀ * Q *
    Matrix.diagonal (fun k => (pcaEigenvalues Y (K := 1) (by omega) k)⁻¹))) 0 0 = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_one, Matrix.diagonal_apply_eq, hv,B,F,Matrix.of_apply,Nat.cast_one]
  ring

-- Actual PCA at Y=3; the eigenvector sign is left arbitrary.
theorem actual_nonzero_loading_error : |(pcaLoadings Y (K := 1) (by omega) - B * R) 0 0| = 26 / 9 := by
  have hq : |Q 0 0| = 1 := by nlinarith [actual_scalar_facts.1, sq_abs (Q 0 0), abs_nonneg (Q 0 0)]
  have he : (pcaLoadings Y (K := 1) (by omega) - B * R) 0 0 = (26 / 9) * Q 0 0 := by
    simp only [pcaLoadings, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]
    change Y 0 0 * Q 0 0 - B 0 0 * R 0 0 = _
    rw [actual_scalar_facts.2]
    norm_num [Y,B,F,U,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one]
    ring
  rw [he,abs_mul,hq]
  norm_num

theorem actual_mean_error : pcaFactorMeanError B F U (by omega) = 64 / 81 := by
  simp only [pcaFactorMeanError,Nat.cast_one,div_one,Fin.sum_univ_one,pcaFactorErrorRow,
    EuclideanSpace.real_norm_sq_eq]
  change (Q 0 0 - (F * R) 0 0) ^ 2 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_one, F, Matrix.of_apply, one_mul]
  rw [actual_scalar_facts.2]
  nlinarith only [actual_scalar_facts.1]

theorem actual_bound_is_sharp :
    |(pcaLoadings Y (K := 1) (by omega) - B * R) 0 0| ≤
      (1 : ℝ) * 2 * (1 / 9) + Real.sqrt (9 * (64 / 81)) + 1 ^ 2 * 1 * 0 * (1 / 9) := by
  have hq : |Q 0 0| = 1 := by nlinarith [actual_scalar_facts.1, sq_abs (Q 0 0), abs_nonneg (Q 0 0)]
  suffices h : |(pcaLoadings Y (K := 1) (by omega) - B * R) 0 0| ≤
      ((1 : ℕ) : ℝ) * 2 * (1 / 9) + Real.sqrt (9 * (64 / 81)) + ((1 : ℕ) : ℝ) ^ 2 * 1 * 0 * (1 / 9) by
    simpa only [Nat.cast_one] using h
  apply pca_loading_entry_bound B F U (by omega) (by omega)
    (C := 1) (D := 1 / 9) (z := 2) (g := 0) (V := 9) (e := 64 / 81)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro i j; have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j; norm_num [B]
  · intro i j; have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j
    change |R 0 0| ≤ _
    rw [actual_scalar_facts.2,abs_div,hq]; norm_num
  · intro i j; norm_num [U,F,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_one]
  · intro i j; have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j
    norm_num [factorSampleGram,F,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one,Matrix.one_apply]
  · intro i; norm_num [rowMeanEnergy,B,F,U,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one]
  · exact actual_mean_error.le

theorem scalar_observation_budget : rowMeanEnergy Y 0 = 9 ∧ loadingObservationBound 1 1 4 = 14 := by
  norm_num [rowMeanEnergy,Y,B,F,U,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one,loadingObservationBound]

theorem vector_norm_factor : ‖WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ))‖ = 2 := by
  have hs := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ)))
  norm_num at hs
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ)))]

theorem empty_factor_bound {p T : ℕ} (B : Matrix (Fin p) (Fin 0) ℝ)
    (F : Matrix (Fin T) (Fin 0) ℝ) (U : Matrix (Fin p) (Fin T) ℝ) :
    pcaLoadings (B * Fᵀ + U) (Nat.zero_le T) - B * pcaAlignmentTranspose B F U (Nat.zero_le T) = 0 :=
  Subsingleton.elim _ _

end
end LoadingRecoveryExample
#print axioms PoetFormal.matrix_product_entry_bound
#print axioms PoetFormal.rowMeanEnergy_nonneg
#print axioms PoetFormal.observation_row_energy_bound
#print axioms PoetFormal.normalized_error_product_bound
#print axioms PoetFormal.pca_loading_entry_bound
#print axioms PoetFormal.FixedFactorSource.observation_energy_of_source
#print axioms PoetFormal.FixedFactorSource.normalized_cross_matrix_eq
#print axioms PoetFormal.FixedFactorSource.loading_entry_bound_of_source
#print axioms PoetFormal.FixedFactorSource.loading_entry_tail
#print axioms PoetFormal.loadingRate_nonneg
#print axioms PoetFormal.alignmentRate_le_loadingRate
#print axioms PoetFormal.factorMeanRate_le_loadingRate_sq
#print axioms PoetFormal.poetDimensionExponent_le_one
#print axioms PoetFormal.poet_entry_rate_tendsto_zero
#print axioms PoetFormal.loadingRateConstant_pos
#print axioms PoetFormal.loading_radius_rate_bound
#print axioms PoetFormal.FixedFactorSource.loading_entries_isBigO
#print axioms PoetFormal.euclidean_row_norm_le_entry_bound
#print axioms PoetFormal.FixedFactorSource.loadingMaxError_nonneg
#print axioms PoetFormal.FixedFactorSource.loadingMaxError_bound
#print axioms PoetFormal.FixedFactorSource.loading_max_error_isBigO
#print axioms PoetFormal.FixedFactorSource.fixed_K_joint_recovery_original_rates
#print axioms LoadingRecoveryExample.sign_sensitive_product
#print axioms LoadingRecoveryExample.scalar_eigenvalue
#print axioms LoadingRecoveryExample.actual_scalar_facts
#print axioms LoadingRecoveryExample.actual_nonzero_loading_error
#print axioms LoadingRecoveryExample.actual_mean_error
#print axioms LoadingRecoveryExample.actual_bound_is_sharp
#print axioms LoadingRecoveryExample.scalar_observation_budget
#print axioms LoadingRecoveryExample.vector_norm_factor
#print axioms LoadingRecoveryExample.empty_factor_bound
