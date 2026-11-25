import PoetFormal.TernaryFactorProcess
import PoetFormal.FixedFactorSource

/-! Original normalized fourth-moment hypotheses derived on the actual path
space, rather than inserted as assumptions of the source instance. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
namespace PoetFormal.TernaryFactorProcess
noncomputable section

def loadings (p : ℕ) : Matrix (Fin p) (Fin 1) ℝ := fun _ _ => 1
def residuals (p T : ℕ) : Path p → Matrix (Fin p) (Fin T) ℝ :=
  processWindow (fun i t ω => residual p i (process p t ω)) T

theorem residuals_apply (p T : ℕ) (ω : Path p) (i : Fin p) (t : Fin T) :
    residuals p T ω i t = TernaryVectorLaw.value i (ω (t : ℤ)).2 := rfl

theorem residual_pair_integrable (p T : ℕ) (i : Fin p) (s t : Fin T) :
    Integrable (fun ω => residuals p T ω i s * residuals p T ω i t) (law p) := by
  by_cases h : s = t
  · subst t
    exact (residual_row_preserving p s).integrable_comp_of_integrable
      (g := fun x => TernaryVectorLaw.value i x * TernaryVectorLaw.value i x) Integrable.of_finite
  · have hst : (s : ℤ) ≠ (t : ℤ) := by
      intro he
      apply h
      apply Fin.ext
      exact_mod_cast he
    exact (residual_pair_preserving p s t hst).integrable_comp_of_integrable
      (g := fun x => TernaryVectorLaw.value i x.1 * TernaryVectorLaw.value i x.2) Integrable.of_finite

theorem residual_inner_mean (p T : ℕ) (s t : Fin T) :
    (∫ ω, ∑ i, residuals p T ω i s * residuals p T ω i t ∂law p) =
      if s = t then (p : ℝ) else 0 := by
  rw [integral_finsetSum _ (fun i _ => residual_pair_integrable p T i s t)]
  by_cases h : s = t
  · subst t
    simp only [ite_true]
    have he i : (∫ ω, residuals p T ω i s * residuals p T ω i s ∂law p) = 1 := by
      change (∫ ω, residual p i (process p (s : ℤ) ω) * residual p i (process p (s : ℤ) ω) ∂law p) = 1
      simpa only [ite_true] using residual_second p s i i
    simp [he]
  · have hst : (s : ℤ) ≠ (t : ℤ) := by
      intro he
      apply h
      apply Fin.ext
      exact_mod_cast he
    have he i : (∫ ω, residuals p T ω i s * residuals p T ω i t ∂law p) = 0 :=
      residual_cross_time_second p s t hst i
    simp [h, he]

theorem fluctuation_diagonal (p T : ℕ) (t : Fin T) (ω : Path p) :
    residualGramFluctuation (law p) (residuals p T) t t ω =
      ∑ i, (TernaryVectorLaw.value i (ω (t : ℤ)).2 ^ 2 - 1) := by
  rw [residualGramFluctuation, residual_inner_mean]
  simp [residuals_apply, Finset.sum_sub_distrib, pow_two]

theorem fluctuation_off_diagonal (p T : ℕ) (s t : Fin T) (hst : s ≠ t) (ω : Path p) :
    residualGramFluctuation (law p) (residuals p T) s t ω =
      ∑ i, TernaryVectorLaw.value i (ω (s : ℤ)).2 * TernaryVectorLaw.value i (ω (t : ℤ)).2 := by
  rw [residualGramFluctuation, residual_inner_mean, ite_eq_right hst, sub_zero]
  rfl

theorem normalized_fluctuation_integrable (p T : ℕ) (s t : Fin T) :
    Integrable (fun ω => (residualGramFluctuation (law p) (residuals p T) s t ω / Real.sqrt p) ^ 4)
      (law p) := by
  by_cases h : s = t
  · subst t
    simp_rw [fluctuation_diagonal]
    exact (residual_row_preserving p s).integrable_comp_of_integrable
      (g := fun x => ((∑ i, (TernaryVectorLaw.value i x ^ 2 - 1)) / Real.sqrt p) ^ 4)
      Integrable.of_finite
  · simp_rw [fluctuation_off_diagonal p T s t h]
    have hst : (s : ℤ) ≠ (t : ℤ) := by
      intro he
      apply h
      apply Fin.ext
      exact_mod_cast he
    let g : TernaryVectorLaw.Vector p × TernaryVectorLaw.Vector p → ℝ := fun x =>
      ((∑ i, TernaryVectorLaw.value i x.1 * TernaryVectorLaw.value i x.2) / Real.sqrt p) ^ 4
    have hg : Integrable g ((TernaryVectorLaw.law p).prod (TernaryVectorLaw.law p)) :=
      Integrable.of_finite
    exact (residual_pair_preserving p s t hst).integrable_comp_of_integrable hg

theorem sqrt_fourth (p : ℕ) : (Real.sqrt (p : ℝ)) ^ 4 = (p : ℝ) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]

theorem normalized_fluctuation_moment (p T : ℕ) (hp : 0 < p) (s t : Fin T) :
    (∫ ω, (residualGramFluctuation (law p) (residuals p T) s t ω / Real.sqrt p) ^ 4 ∂law p) ≤ 27 := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp2 : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
  by_cases h : s = t
  · subst t
    simp_rw [fluctuation_diagonal, div_pow]
    rw [integral_div, sqrt_fourth, integral_marginal (residual_row_preserving p s)
      (fun x => (∑ i, (TernaryVectorLaw.value i x ^ 2 - 1)) ^ 4),
      TernaryVectorLaw.square_fluctuation_fourth]
    apply (div_le_iff₀ hp2).mpr
    nlinarith
  · simp_rw [fluctuation_off_diagonal p T s t h, div_pow]
    have hst : (s : ℤ) ≠ (t : ℤ) := by
      intro he
      apply h
      apply Fin.ext
      exact_mod_cast he
    rw [integral_div, sqrt_fourth, integral_marginal (residual_pair_preserving p s t hst)
      (fun x => (∑ i, TernaryVectorLaw.value i x.1 * TernaryVectorLaw.value i x.2) ^ 4),
      TernaryPairLaw.cross_sum_fourth]
    apply (div_le_iff₀ hp2).mpr
    nlinarith

theorem loading_noise_fourth (p T : ℕ) (t : Fin T) (ω : Path p) :
    ‖normalizedLoadingNoise (loadings p) (residuals p T) t ω‖ ^ 4 =
      ((∑ i, TernaryVectorLaw.value i (ω (t : ℤ)).2) / Real.sqrt p) ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, EuclideanSpace.real_norm_sq_eq]
  simp [normalizedLoadingNoise, loadingNoise, loadings, residuals_apply, div_eq_mul_inv]
  ring

theorem normalized_loading_integrable (p T : ℕ) (t : Fin T) :
    Integrable (fun ω => ‖normalizedLoadingNoise (loadings p) (residuals p T) t ω‖ ^ 4) (law p) := by
  simp_rw [loading_noise_fourth]
  exact (residual_row_preserving p t).integrable_comp_of_integrable
    (g := fun x => ((∑ i, TernaryVectorLaw.value i x) / Real.sqrt p) ^ 4) Integrable.of_finite

theorem normalized_loading_moment (p T : ℕ) (hp : 0 < p) (t : Fin T) :
    (∫ ω, ‖normalizedLoadingNoise (loadings p) (residuals p T) t ω‖ ^ 4 ∂law p) ≤ 4 := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp2 : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
  simp_rw [loading_noise_fourth, div_pow]
  rw [integral_div, sqrt_fourth, integral_marginal (residual_row_preserving p t)
    (fun x => (∑ i, TernaryVectorLaw.value i x) ^ 4), TernaryVectorLaw.sum_fourth]
  apply (div_le_iff₀ hp2).mpr
  nlinarith

end
end PoetFormal.TernaryFactorProcess
