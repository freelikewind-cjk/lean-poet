import PoetFormal.TernaryFactorSource
import PoetFormal.POETPortfolio

/-! # Dense factor covariance with a neutral budget direction

Two equally sized groups have loadings of opposite signs. All off-diagonal
population covariances still have magnitude one. Equal weights cancel the
common factor, providing a nondegenerate population budget denominator.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace
namespace PoetFormal.TernaryFactorProcess
noncomputable section

def signedLoadings (a : ℕ) : Matrix (Fin (a + a)) (Fin 1) ℝ :=
  fun i _ => if i.val < a then 1 else -1

theorem signedLoadings_sq (a : ℕ) (i : Fin (a + a)) (k : Fin 1) :
    signedLoadings a i k ^ 2 = 1 := by
  unfold signedLoadings
  split_ifs <;> norm_num

theorem signedLoadings_abs (a : ℕ) (i : Fin (a + a)) (k : Fin 1) :
    |signedLoadings a i k| = 1 := by
  unfold signedLoadings
  split_ifs <;> norm_num

theorem signedLoadings_sum (a : ℕ) (k : Fin 1) :
    ∑ i, signedLoadings a i k = 0 := by
  rw [Fin.sum_univ_add]
  simp [signedLoadings, Fin.castAdd, Fin.natAdd]

theorem signedLoadingGram (a : ℕ) :
    (signedLoadings a)ᵀ * signedLoadings a =
      Matrix.diagonal (fun _ : Fin 1 => ((a + a : ℕ) : ℝ)) := by
  ext i j
  have h : j = i := Subsingleton.elim _ _
  subst j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, signedLoadings_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Matrix.diagonal_apply_eq]

theorem signedLoadingEigenvalue (a : ℕ) (k : Fin 1) :
    orderedMatrixEigenvalues ((signedLoadings a)ᵀ * signedLoadings a)
      (loadingGram_isHermitian _) k = (a + a : ℕ) := by
  have hpoly : (((signedLoadings a)ᵀ * signedLoadings a).charpoly.roots : Multiset ℝ) =
      {((a + a : ℕ) : ℝ)} := by
    rw [signedLoadingGram, Matrix.charpoly_diagonal]
    simp only [Fin.prod_univ_one]
    exact Polynomial.roots_X_sub_C _
  have hk : orderedMatrixEigenvalues ((signedLoadings a)ᵀ * signedLoadings a)
      (loadingGram_isHermitian _) k ∈
      (((signedLoadings a)ᵀ * signedLoadings a).charpoly.roots : Multiset ℝ) := by
    rw [orderedMatrixEigenvalues_roots _ (loadingGram_isHermitian _)]
    simpa using (List.mem_ofFn.mpr ⟨k, rfl⟩)
  simpa only [hpoly, Multiset.mem_singleton] using hk

theorem signed_coordinate_sum_fourth (a : ℕ) :
    (∫ x, (∑ i, signedLoadings a i 0 * TernaryVectorLaw.value i x) ^ 4
        ∂TernaryVectorLaw.law (a + a)) = 3 * ((a + a : ℕ) : ℝ) ^ 2 + (a + a : ℕ) := by
  let p := a + a
  let Y : Fin p → TernaryVectorLaw.Vector p → ℝ :=
    fun i x => signedLoadings a i 0 * TernaryVectorLaw.value i x
  have hI : iIndepFun Y (TernaryVectorLaw.law p) :=
    (TernaryVectorLaw.independent p).comp (fun i y => signedLoadings a i 0 * y) (by fun_prop)
  have h0 (i : Fin p) : (∫ x, Y i x ∂TernaryVectorLaw.law p) = 0 := by
    simp [Y, integral_const_mul, TernaryVectorLaw.mean_zero]
  have h2 (i : Fin p) : (∫ x, Y i x ^ 2 ∂TernaryVectorLaw.law p) = 1 := by
    simp [Y, mul_pow, signedLoadings_sq, TernaryVectorLaw.coordinate_second]
  have h4 (i : Fin p) : (∫ x, Y i x ^ 4 ∂TernaryVectorLaw.law p) = 4 := by
    have hs : signedLoadings a i 0 ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, signedLoadings_sq, one_pow]
    simp only [Y, mul_pow, hs, one_mul]
    change (∫ x, TernarySourceLaw.value (x i) ^ 4 ∂TernaryVectorLaw.law p) = 4
    rw [TernaryVectorLaw.integral_eval p i (fun x => TernarySourceLaw.value x ^ 4),
      TernarySourceLaw.fourth_moment]
  have h := (finite_independent_sum_moments hI h0 h2 h4 Finset.univ).2.2
  change (∫ x, (∑ i, Y i x) ^ 4 ∂TernaryVectorLaw.law p) = 3 * (p : ℝ) ^ 2 + p
  rw [h]
  simp only [Finset.card_univ, Fintype.card_fin, one_pow, mul_one]
  ring

theorem signed_loading_noise_fourth (a T : ℕ) (t : Fin T) (ω : Path (a + a)) :
    ‖normalizedLoadingNoise (signedLoadings a) (residuals (a + a) T) t ω‖ ^ 4 =
      ((∑ i, signedLoadings a i 0 * TernaryVectorLaw.value i (ω (t : ℤ)).2) /
        Real.sqrt (a + a : ℕ)) ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, EuclideanSpace.real_norm_sq_eq]
  simp [normalizedLoadingNoise, loadingNoise, residuals_apply, div_eq_mul_inv]
  ring

theorem signed_loading_integrable (a T : ℕ) (t : Fin T) :
    Integrable (fun ω => ‖normalizedLoadingNoise (signedLoadings a) (residuals (a + a) T) t ω‖ ^ 4)
      (law (a + a)) := by
  simp_rw [signed_loading_noise_fourth]
  exact (residual_row_preserving (a + a) t).integrable_comp_of_integrable
    (g := fun x => ((∑ i, signedLoadings a i 0 * TernaryVectorLaw.value i x) /
      Real.sqrt (a + a : ℕ)) ^ 4) Integrable.of_finite

theorem signed_loading_moment (a T : ℕ) (hp : 0 < a + a) (t : Fin T) :
    (∫ ω, ‖normalizedLoadingNoise (signedLoadings a) (residuals (a + a) T) t ω‖ ^ 4 ∂law (a + a)) ≤ 4 := by
  have hp1 : (1 : ℝ) ≤ (a + a : ℕ) := by exact_mod_cast hp
  have hp2 : 0 < (((a + a : ℕ) : ℝ)) ^ 2 := sq_pos_of_pos (by linarith)
  simp_rw [signed_loading_noise_fourth, div_pow]
  rw [integral_div, sqrt_fourth, integral_marginal (residual_row_preserving (a + a) t)
    (fun x => (∑ i, signedLoadings a i 0 * TernaryVectorLaw.value i x) ^ 4),
    signed_coordinate_sum_fourth]
  apply (div_le_iff₀ hp2).mpr
  nlinarith

def balancedSource (a T : ℕ) (hp : 0 < a + a) (hT : 0 < T) :
    FixedFactorSource (Path (a + a)) (State (a + a)) (law (a + a)) (a + a) T 1 parameters where
  __ := source (a + a) T hp hT
  B := signedLoadings a
  loading_bound := by intro i k; rw [signedLoadings_abs]; rfl
  strong_factor := by intro k; rw [signedLoadingEigenvalue]; norm_num [parameters]
  integrable_loading_noise := signed_loading_integrable a T
  loading_noise_moment := signed_loading_moment a T hp

theorem balanced_budget_lower (a T : ℕ) (hp : 0 < a + a) (hT : 0 < T) :
    1 ≤ budgetPrecision (balancedSource a T hp hT).portfolioPopulationCovariance
      (normalizedBudget (a + a)) := by
  let b := normalizedBudget (a + a)
  have hb : ‖b‖ = 1 := normalizedBudget_norm hp
  have hnorm : ⟪b, b⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have horth : (signedLoadings a)ᵀ *ᵥ b.ofLp = 0 := by
    funext i
    change (∑ j, signedLoadings a j i * (Real.sqrt (a + a : ℕ))⁻¹) = 0
    rw [← Finset.sum_mul, signedLoadings_sum, zero_mul]
  simpa only [inv_one] using
    (balancedSource a T hp hT).portfolio_budget_lower_of_neutral zero_lt_one
      (noise_coercive (a + a)) zero_lt_one b hnorm horth (by norm_num [parameters, hb])

end
end PoetFormal.TernaryFactorProcess
