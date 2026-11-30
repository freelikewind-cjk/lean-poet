import PoetFormal.TernaryBalancedSource
import PoetFormal.TernaryPOETInstance

/-! # End-to-end example for both data-selected information criteria -/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped BigOperators Matrix Topology RealInnerProductSpace
namespace PoetFormal.TernaryPortfolioInstance
noncomputable section
open TernaryFactorProcess

def dimension (n : ℕ) : ℕ := (n + 1) + (n + 1)
theorem dimension_eq (n : ℕ) : dimension n = TernaryPOETInstance.dimension (n + n) := by
  unfold dimension TernaryPOETInstance.dimension
  omega
theorem candidate_bound (n : ℕ) : 2 ≤ dimension n := by unfold dimension; omega
theorem dimension_pos (n : ℕ) : 0 < dimension n := (by decide : 0 < 2).trans_le (candidate_bound n)
theorem double_tendsto : Tendsto (fun n : ℕ => n + n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
theorem dimension_tendsto : Tendsto dimension atTop atTop := by
  simpa only [Function.comp_def, ← dimension_eq] using
    TernaryPOETInstance.dimension_tendsto.comp double_tendsto

def μ (n : ℕ) : Measure (Path (dimension n)) := law (dimension n)
instance (n : ℕ) : IsProbabilityMeasure (μ n) := by unfold μ; infer_instance
def G (n : ℕ) : FixedFactorSource (Path (dimension n)) (State (dimension n))
    (μ n) (dimension n) (dimension n) 1 parameters :=
  balancedSource (n + 1) (dimension n) (dimension_pos n) (dimension_pos n)

theorem dimension_growth :
    (fun n => Real.log (dimension n)) =o[atTop]
      (fun n => (dimension n : ℝ) ^ (poetDimensionExponent parameters.ru parameters.rf parameters.r / 6)) := by
  simpa only [Function.comp_def, ← dimension_eq] using
    TernaryPOETInstance.dimension_growth.comp_tendsto double_tendsto

theorem time_dimension_growth :
    (fun n => (dimension n : ℝ)) =o[atTop] (fun n => (dimension n : ℝ) ^ 2) := by
  simpa only [Function.comp_def, ← dimension_eq] using
    TernaryPOETInstance.time_dimension_growth.comp_tendsto double_tendsto

theorem rate_tendsto_zero : Tendsto (fun n => loadingRate (dimension n) (dimension n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ← dimension_eq] using
    TernaryPOETInstance.rate_tendsto_zero.comp double_tendsto

def penalty (b : Bool) (n : ℕ) : ℝ :=
  if b then poetPenaltyIC1 (dimension n) (dimension n) else poetPenaltyIC2 (dimension n) (dimension n)

theorem penalty_valid (b : Bool) (n : ℕ) :
    penalty b n = poetPenaltyIC1 (dimension n) (dimension n) ∨
      penalty b n = poetPenaltyIC2 (dimension n) (dimension n) := by cases b <;> simp [penalty]

theorem residual_eq_identity (n : ℕ) :
    processPopulationSecondMoment (μ n) (G n).Z (G n).u = 1 := noise_covariance _

theorem population_diagonal (n : ℕ) (i : Fin (dimension n)) :
    1 ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i := by
  rw [residual_eq_identity]
  simp

theorem product_variance (n : ℕ) (i j : Fin (dimension n)) :
    1 ≤ (G n).residualProductVariance i j := product_variance_lower _ i j

theorem residual_coercive (n : ℕ) :
    Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) 1 := noise_coercive _

theorem residual_support (n : ℕ) (i : Fin (dimension n)) :
    (Finset.univ.filter fun j => processPopulationSecondMoment (μ n) (G n).Z (G n).u i j ≠ 0).card ≤ 1 := by
  rw [residual_eq_identity]
  have he : (Finset.univ.filter fun j : Fin (dimension n) =>
      (1 : Matrix (Fin (dimension n)) (Fin (dimension n)) ℝ) i j ≠ 0) = {i} := by
    ext j
    simp [Matrix.one_apply, eq_comm]
  rw [he]
  simp

theorem population_budget (n : ℕ) :
    1 ≤ budgetPrecision (G n).portfolioPopulationCovariance (normalizedBudget (dimension n)) :=
  balanced_budget_lower _ _ _ _

theorem actual_covariance (n : ℕ) :
    (Matrix.of fun i j => covariance
      (fun ω => factorObservation (G n).B (G n).f (G n).u i ((G n).Z 0 ω))
      (fun ω => factorObservation (G n).B (G n).f (G n).u j ((G n).Z 0 ω)) (μ n)) =
      (G n).portfolioPopulationCovariance :=
  (G n).observed_population_covariance (fun k => factor_mean (dimension n) 0 k)

theorem covariance_off_diagonal (n : ℕ) (i j : Fin (dimension n)) (hij : i ≠ j) :
    |(G n).portfolioPopulationCovariance i j| = 1 := by
  unfold FixedFactorSource.portfolioPopulationCovariance
  rw [residual_eq_identity]
  rw [Matrix.add_apply, Matrix.one_apply_ne hij, add_zero, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.transpose_apply, abs_mul]
  have h (k : Fin (dimension n)) : |(G n).B k 0| = 1 := signedLoadings_abs (n + 1) k 0
  rw [h i, h j, one_mul]

theorem selected_portfolio (b : Bool) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Tendsto (fun n => (μ n).real {ω |
        ¬ ((G n).selectedPOETCovariance (candidate_bound n) (penalty b n) C hardThreshold ω).PosDef})
        atTop (𝓝 0) ∧
      FixedFactorSource.SelectedPortfolioRates μ G candidate_bound (penalty b) C hardThreshold
        (fun n => loadingRate (dimension n) (dimension n)) := by
  simpa only [Nat.cast_one, one_mul] using
    FixedFactorSource.selected_POET_portfolio_exact_sparse μ G candidate_bound (by omega)
      dimension_tendsto dimension_tendsto dimension_growth time_dimension_growth zero_lt_one zero_lt_one
      population_diagonal product_variance (penalty b) (penalty_valid b) (fun _ => 1) residual_support
      zero_lt_one residual_coercive
      (by simpa only [Nat.cast_one, one_mul] using rate_tendsto_zero) zero_lt_one population_budget
      hardThreshold_rule

end
end PoetFormal.TernaryPortfolioInstance
