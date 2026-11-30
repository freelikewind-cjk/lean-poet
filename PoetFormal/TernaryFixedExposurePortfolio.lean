import PoetFormal.POETFixedExposurePortfolio
import PoetFormal.TernaryPortfolioInstance
import Mathlib.Algebra.Order.Chebyshev

/-! # Long-only factor-neutral portfolios in the dense ternary model -/

open MeasureTheory Filter
open scoped BigOperators Matrix Topology RealInnerProductSpace

namespace PoetFormal.TernaryPortfolioInstance
noncomputable section

def equalWeights (n : ℕ) : EuclideanSpace ℝ (Fin (dimension n)) :=
  WithLp.toLp 2 (fun _ => (dimension n : ℝ)⁻¹)

theorem equalWeights_feasible (n : ℕ) :
    equalWeights n ∈ longOnlyFixedExposure (G n).B 0 := by
  have hp : (0 : ℝ) < dimension n := by exact_mod_cast dimension_pos n
  have hp1 : (1 : ℝ) ≤ dimension n := by exact_mod_cast Nat.succ_le_of_lt (dimension_pos n)
  refine ⟨fun _ => ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ hp1⟩, ?_, ?_⟩
  · simp only [equalWeights, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']
  · funext i
    change (∑ j, TernaryFactorProcess.signedLoadings (n + 1) j i * (dimension n : ℝ)⁻¹) = 0
    rw [← Finset.sum_mul, TernaryFactorProcess.signedLoadings_sum, zero_mul]

private theorem portfolio_risk_split (n : ℕ) (w : EuclideanSpace ℝ (Fin (dimension n))) :
    quadraticRisk (G n).portfolioPopulationCovariance w =
      ((G n).Bᵀ *ᵥ w.ofLp) ⬝ᵥ ((G n).Bᵀ *ᵥ w.ofLp) + ‖w‖ ^ 2 := by
  rw [FixedFactorSource.portfolioPopulationCovariance, quadraticRisk_add_factor,
    residual_eq_identity]
  simp only [quadraticRisk, map_one, one_apply_eq_self, real_inner_self_eq_norm_sq]

private theorem neutral_risk_eq_norm_sq (n : ℕ) {w : EuclideanSpace ℝ (Fin (dimension n))}
    (hw : w ∈ longOnlyFixedExposure (G n).B 0) :
    quadraticRisk (G n).portfolioPopulationCovariance w = ‖w‖ ^ 2 := by
  have hexposure : (G n).Bᵀ *ᵥ w.ofLp = 0 := hw.2.2
  rw [portfolio_risk_split n w, hexposure, dotProduct_zero, zero_add]

private theorem budget_norm_lower (n : ℕ) (w : EuclideanSpace ℝ (Fin (dimension n)))
    (hbudget : (∑ i, w i) = 1) : (dimension n : ℝ)⁻¹ ≤ ‖w‖ ^ 2 := by
  have hp : (0 : ℝ) < dimension n := by exact_mod_cast dimension_pos n
  have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => w i)
  rw [hbudget, one_pow, Finset.card_univ, Fintype.card_fin] at hCS
  rw [EuclideanSpace.real_norm_sq_eq, inv_eq_one_div, div_le_iff₀ hp, mul_comm]
  simpa only [pow_two] using hCS

theorem equalWeights_oracle (n : ℕ) :
    quadraticRisk (G n).portfolioPopulationCovariance (equalWeights n) = (dimension n : ℝ)⁻¹ ∧
    ∀ w ∈ longOnlyFixedExposure (G n).B 0,
      quadraticRisk (G n).portfolioPopulationCovariance (equalWeights n) ≤
        quadraticRisk (G n).portfolioPopulationCovariance w := by
  have hp : (0 : ℝ) < dimension n := by exact_mod_cast dimension_pos n
  have hn : quadraticRisk (G n).portfolioPopulationCovariance (equalWeights n) =
      (dimension n : ℝ)⁻¹ := by
    rw [neutral_risk_eq_norm_sq n (equalWeights_feasible n), EuclideanSpace.real_norm_sq_eq]
    simp only [equalWeights, PiLp.toLp_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨hn, fun w hw => ?_⟩
  rw [hn, neutral_risk_eq_norm_sq n hw]
  exact budget_norm_lower n w hw.2.1

theorem selected_longOnly_minimizer_exists (b : Bool) (n : ℕ) (C : ℝ)
    (ω : TernaryFactorProcess.Path (dimension n)) :
    ∃ y ∈ longOnlyFixedExposure (G n).B 0, ∀ w ∈ longOnlyFixedExposure (G n).B 0,
      quadraticRisk ((G n).selectedThresholdedResidualCovariance (candidate_bound n)
        (penalty b n) C hardThreshold ω) y ≤
      quadraticRisk ((G n).selectedThresholdedResidualCovariance (candidate_bound n)
        (penalty b n) C hardThreshold ω) w :=
  exists_quadraticRisk_minimizer _ (longOnlyFixedExposure_isCompact _ _)
    ⟨equalWeights n, equalWeights_feasible n⟩

theorem selected_longOnly_relative_regret (b : Bool) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
        (μ n).real {ω | ¬ (∀ y ∈ longOnlyFixedExposure (G n).B 0,
          (∀ w ∈ longOnlyFixedExposure (G n).B 0,
            quadraticRisk ((G n).selectedThresholdedResidualCovariance (candidate_bound n)
              (penalty b n) C hardThreshold ω) y ≤
            quadraticRisk ((G n).selectedThresholdedResidualCovariance (candidate_bound n)
              (penalty b n) C hardThreshold ω) w) →
          0 ≤ (dimension n : ℝ) * quadraticRisk (G n).portfolioPopulationCovariance y - 1 ∧
          (dimension n : ℝ) * quadraticRisk (G n).portfolioPopulationCovariance y - 1 ≤
            A * loadingRate (dimension n) (dimension n) ^ 2)} ≤ δ := by
  obtain ⟨C₀, hC₀, hselected⟩ := FixedFactorSource.selected_POET_fixedExposure_exact_sparse
    μ G candidate_bound (by omega) dimension_tendsto dimension_tendsto dimension_growth
    time_dimension_growth zero_lt_one zero_lt_one population_diagonal product_variance
    (penalty b) (penalty_valid b) (fun _ => 1) residual_support zero_lt_one residual_coercive
    (by simpa only [Nat.cast_one, one_mul] using rate_tendsto_zero) hardThreshold_rule
  refine ⟨C₀, hC₀, fun C hC δ hδ => ?_⟩
  obtain ⟨A, hA, htail⟩ := hselected C hC δ hδ
  refine ⟨A, hA, ?_⟩
  filter_upwards [htail] with n hn
  apply (measureReal_mono (μ := μ n) (s₂ := {ω |
    ¬ (G n).SelectedFixedExposureGuarantee (candidate_bound n) (penalty b n) C hardThreshold ω
      (A * loadingRate (dimension n) (dimension n) ^ 2)}) ?_).trans
    (by simpa only [Nat.cast_one, one_mul] using hn)
  intro ω hbad hgood
  apply hbad
  intro y hy hyopt
  have h := hgood _ (longOnlyFixedExposure_convex _ _) 0 (fun _ hw => hw.2.2)
    (equalWeights n) (equalWeights_feasible n) (equalWeights_oracle n).2 y hy hyopt
  rw [(equalWeights_oracle n).1] at h
  have hp : (0 : ℝ) < dimension n := by exact_mod_cast dimension_pos n
  have hzero := mul_nonneg hp.le h.1
  have hle := mul_le_mul_of_nonneg_left h.2 hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hzero hle
  rw [mul_left_comm _ _ ((dimension n : ℝ)⁻¹), mul_inv_cancel₀ hp.ne', mul_one] at hle
  exact ⟨hzero, hle⟩

/-- A common loading estimation error across all assets. -/
def shiftedLoadings (n : ℕ) (δ : ℝ) : Matrix (Fin (dimension n)) (Fin 1) ℝ :=
  (G n).B + Matrix.of (fun _ _ => δ)

theorem shiftedLoadings_error (n : ℕ) (δ : ℝ) (i : Fin (dimension n)) (k : Fin 1) :
    |shiftedLoadings n δ i k - (G n).B i k| = |δ| := by
  simp [shiftedLoadings]

private theorem shifted_exposure_eq (n : ℕ) (δ : ℝ)
    (w : EuclideanSpace ℝ (Fin (dimension n))) (hbudget : (∑ i, w i) = 1) (k : Fin 1) :
    ((shiftedLoadings n δ)ᵀ *ᵥ w.ofLp) k = ((G n).Bᵀ *ᵥ w.ofLp) k + δ := by
  simp only [shiftedLoadings, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + δ * (∑ i, w i) = _ + δ
  rw [hbudget, mul_one]

theorem shiftedNeutral_risk_lower (n : ℕ) (δ : ℝ)
    {w : EuclideanSpace ℝ (Fin (dimension n))}
    (hw : w ∈ longOnlyFixedExposure (shiftedLoadings n δ) 0) :
    δ ^ 2 + (dimension n : ℝ)⁻¹ ≤ quadraticRisk (G n).portfolioPopulationCovariance w := by
  have hexposure : (shiftedLoadings n δ)ᵀ *ᵥ w.ofLp = 0 := hw.2.2
  have h k : ((G n).Bᵀ *ᵥ w.ofLp) k = -δ := by
    have he := shifted_exposure_eq n δ w hw.2.1 k
    rw [hexposure, Pi.zero_apply] at he
    linarith
  rw [portfolio_risk_split n w, dotProduct, Fin.sum_univ_one, h 0, ← pow_two, neg_sq]
  exact add_le_add_right (budget_norm_lower n w hw.2.1) _

theorem shiftedNeutral_feasible (n : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1) :
    (longOnlyFixedExposure (shiftedLoadings n δ) 0).Nonempty := by
  let p := (dimension n : ℝ)
  let L : Fin (dimension n) → ℝ := fun i => (G n).B i 0
  let w : EuclideanSpace ℝ (Fin (dimension n)) :=
    WithLp.toLp 2 (fun i => (1 - δ * L i) / p)
  have hp2 : 2 ≤ p := by
    change (2 : ℝ) ≤ (dimension n : ℝ)
    exact_mod_cast candidate_bound n
  have hp : 0 < p := by linarith
  have hLsum : (∑ i, L i) = 0 := TernaryFactorProcess.signedLoadings_sum (n + 1) 0
  have hLsq (i : Fin (dimension n)) : L i ^ 2 = 1 :=
    TernaryFactorProcess.signedLoadings_sq (n + 1) i 0
  have hLabs (i : Fin (dimension n)) : |L i| = 1 :=
    TernaryFactorProcess.signedLoadings_abs (n + 1) i 0
  have hbudget : (∑ i, w i) = 1 := by
    simp only [w, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hLsum, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hp.ne'
  refine ⟨w, fun i => ?_, hbudget, ?_⟩
  · have habs : |δ * L i| ≤ 1 := by simpa only [abs_mul, hLabs, mul_one] using hδ
    exact ⟨div_nonneg (by linarith [(abs_le.mp habs).2]) hp.le,
      (div_le_iff₀ hp).mpr (by linarith [(abs_le.mp habs).1])⟩
  · funext k
    rw [shifted_exposure_eq n δ w hbudget k]
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    have hterm (i : Fin (dimension n)) : L i * ((1 - δ * L i) / p) = (L i - δ) / p := by
      rw [← mul_div_assoc]
      congr 1
      nlinarith only [congrArg (δ * ·) (hLsq i)]
    change (∑ i, L i * ((1 - δ * L i) / p)) + δ = 0
    simp only [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, hLsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (0 - p * δ) / p + δ = 0
    field_simp
    ring

/-- Loading errors of size `1 / sqrt p` can double true risk, even if the
residual covariance is supplied exactly. -/
theorem vanishing_shift_doubles_risk (n : ℕ) :
    let δ := (Real.sqrt (dimension n : ℝ))⁻¹
    (longOnlyFixedExposure (shiftedLoadings n δ) 0).Nonempty ∧
      ∀ w ∈ longOnlyFixedExposure (shiftedLoadings n δ) 0,
        2 * quadraticRisk (G n).portfolioPopulationCovariance (equalWeights n) ≤
          quadraticRisk (G n).portfolioPopulationCovariance w := by
  dsimp only
  have hp : (0 : ℝ) < dimension n := by exact_mod_cast dimension_pos n
  have hp1 : (1 : ℝ) ≤ dimension n := by exact_mod_cast Nat.succ_le_of_lt (dimension_pos n)
  have hS := (Real.one_le_sqrt).mpr hp1
  have hδ := inv_le_one_of_one_le₀ hS
  refine ⟨shiftedNeutral_feasible n (by
    simpa only [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using hδ), fun w hw => ?_⟩
  have h := shiftedNeutral_risk_lower n _ hw
  rw [inv_pow, Real.sq_sqrt hp.le] at h
  rw [(equalWeights_oracle n).1]
  linarith

theorem shift_tends_to_zero :
    Tendsto (fun n => (Real.sqrt (dimension n : ℝ))⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp dimension_tendsto))

end
end PoetFormal.TernaryPortfolioInstance
