import PoetFormal.TernaryFactorSource
import PoetFormal.POETTheorem32

/-! Full growing-dimensional instance: p=T=n+2, true K=1, candidate bound M=2.
The actual IC1 or IC2 selector still chooses between 0, 1, and 2 from the data.
All primitive assumptions, growth conditions, and vanishing sparse rate are
discharged here. This is an instance of the general mixing theorems. -/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped BigOperators Matrix Topology
namespace PoetFormal.TernaryPOETInstance
noncomputable section
open TernaryFactorProcess

def dimension (n : ℕ) : ℕ := n + 2
theorem dimension_pos (n : ℕ) : 0 < dimension n := by unfold dimension; omega
def μ (n : ℕ) : Measure (Path (dimension n)) := law (dimension n)
instance (n : ℕ) : IsProbabilityMeasure (μ n) := by unfold μ; infer_instance
def G (n : ℕ) : FixedFactorSource (Path (dimension n)) (State (dimension n))
    (μ n) (dimension n) (dimension n) 1 parameters :=
  source (dimension n) (dimension n) (dimension_pos n) (dimension_pos n)

theorem candidate_bound (n : ℕ) : 2 ≤ dimension n := by unfold dimension; omega
def penalty (useIC1 : Bool) (n : ℕ) : ℝ :=
  if useIC1 then poetPenaltyIC1 (dimension n) (dimension n) else poetPenaltyIC2 (dimension n) (dimension n)
theorem penalty_valid (b : Bool) (n : ℕ) :
    penalty b n = poetPenaltyIC1 (dimension n) (dimension n) ∨
    penalty b n = poetPenaltyIC2 (dimension n) (dimension n) := by cases b <;> simp [penalty]

theorem dimension_tendsto : Tendsto dimension atTop atTop := by
  change Tendsto (fun n : ℕ => n + 2) atTop atTop
  exact tendsto_add_atTop_nat 2

theorem real_dimension_tendsto : Tendsto (fun n => (dimension n : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp dimension_tendsto

theorem dimension_growth :
    (fun n => Real.log (dimension n)) =o[atTop]
      (fun n => (dimension n : ℝ) ^ (poetDimensionExponent parameters.ru parameters.rf parameters.r / 6)) := by
  exact (isLittleO_log_rpow_atTop (div_pos
    (poetDimensionExponent_pos parameters.hru parameters.hrf parameters.hr) (by norm_num))).comp_tendsto
      real_dimension_tendsto

theorem time_dimension_growth :
    (fun n => (dimension n : ℝ)) =o[atTop] (fun n => (dimension n : ℝ) ^ 2) := by
  simpa only [pow_one, Function.comp_def] using
    (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (p := 1) (q := 2) (by omega)).comp_tendsto
      real_dimension_tendsto

theorem population_diagonal (n : ℕ) (i : Fin (dimension n)) :
    1 ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i := by
  change 1 ≤ processPopulationSecondMoment (law (dimension n)) (process (dimension n)) (residual (dimension n)) i i
  rw [noise_covariance]
  simp

theorem product_variance (n : ℕ) (i j : Fin (dimension n)) :
    1 ≤ (G n).residualProductVariance i j := product_variance_lower (dimension n) i j

theorem residual_coercive (n : ℕ) : Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) 1 :=
  noise_coercive (dimension n)

theorem residual_support (n : ℕ) (i : Fin (dimension n)) :
    (Finset.univ.filter fun j => processPopulationSecondMoment (μ n) (G n).Z (G n).u i j ≠ 0).card ≤ 1 := by
  change (Finset.univ.filter fun j => processPopulationSecondMoment (law (dimension n))
    (process (dimension n)) (residual (dimension n)) i j ≠ 0).card ≤ 1
  rw [noise_covariance]
  have he : (Finset.univ.filter fun j : Fin (dimension n) =>
      (1 : Matrix (Fin (dimension n)) (Fin (dimension n)) ℝ) i j ≠ 0) = {i} := by
    ext j
    simp [Matrix.one_apply, eq_comm]
  rw [he]
  simp

theorem rate_tendsto_zero : Tendsto (fun n => loadingRate (dimension n) (dimension n)) atTop (𝓝 0) := by
  simpa only [loadingRate, add_zero] using
    (poet_entry_rate_tendsto_zero parameters.hru parameters.hrf parameters.hr dimension_tendsto dimension_growth).add
      (inverse_sqrt_tendsto_zero dimension_tendsto)

theorem selected_count_consistent (b : Bool) :
    Tendsto (fun n => (μ n).real {ω | (G n).selectedCount (candidate_bound n) (penalty b n) ω = 1})
      atTop (𝓝 1) :=
  FixedFactorSource.selected_count_correct_probability_tendsto_one μ G candidate_bound (by omega)
    dimension_tendsto dimension_tendsto dimension_growth time_dimension_growth zero_lt_one
    population_diagonal (penalty b) (penalty_valid b)

theorem selected_recovery (b : Bool) :
    IsBigOInProbability μ (fun n => (G n).selectedLoadingError (candidate_bound n) (penalty b n))
      (fun n => Real.sqrt (Real.log (dimension n) / dimension n) + 1 / Real.sqrt (dimension n : ℝ)) ∧
    IsBigOInProbability μ (fun n => (G n).selectedFactorError (candidate_bound n) (penalty b n))
      (fun n => 1 / Real.sqrt (dimension n : ℝ) +
        (dimension n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (dimension n : ℝ)) :=
  FixedFactorSource.selected_joint_recovery_original_rates μ G candidate_bound (by omega)
    dimension_tendsto dimension_tendsto dimension_growth time_dimension_growth zero_lt_one
    population_diagonal (penalty b) (penalty_valid b)

theorem selected_common_component (b : Bool) :
    UniformEntryBigO μ (fun n => (G n).selectedCommonError (candidate_bound n) (penalty b n))
      (fun n => commonComponentRate (dimension n) (dimension n) 1) :=
  FixedFactorSource.selected_common_entries_isBigO μ G candidate_bound (by omega)
    dimension_tendsto dimension_tendsto dimension_growth time_dimension_growth zero_lt_one
    population_diagonal (penalty b) (penalty_valid b)

theorem full_theorem_3_2 (b : Bool) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      FixedFactorSource.POETTheorem32Conclusion μ G candidate_bound (penalty b) C hardThreshold
        (fun n => loadingRate (dimension n) (dimension n)) := by
  simpa only [Nat.cast_one, one_mul] using
    FixedFactorSource.selected_POET_theorem_3_2_exact_sparse μ G candidate_bound (by omega)
      dimension_tendsto dimension_tendsto dimension_growth time_dimension_growth zero_lt_one zero_lt_one
      population_diagonal product_variance (penalty b) (penalty_valid b) (fun _ => 1) residual_support
      zero_lt_one residual_coercive hardThreshold_rule

theorem full_precision (b : Bool) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Tendsto (fun n => (μ n).real {ω | ¬ IsUnit ((G n).selectedPOETCovariance
        (candidate_bound n) (penalty b n) C hardThreshold ω)}) atTop (𝓝 0) ∧
      IsBigOInProbability μ (fun n => (G n).selectedPOETInverseError
        (candidate_bound n) (penalty b n) C hardThreshold)
        (fun n => loadingRate (dimension n) (dimension n)) ∧
      ConvergesToZeroInProbability μ (fun n => (G n).selectedPOETInverseError
        (candidate_bound n) (penalty b n) C hardThreshold) := by
  obtain ⟨C₀, hC₀, h⟩ := full_theorem_3_2 b
  exact ⟨C₀, hC₀, fun C hC => (h C hC).2.2 rate_tendsto_zero⟩

theorem actual_covariance (n : ℕ) (i j : Fin (dimension n)) :
    ProbabilityTheory.covariance
      (fun ω => factorObservation (G n).B (G n).f (G n).u i ((G n).Z 0 ω))
      (fun ω => factorObservation (G n).B (G n).f (G n).u j ((G n).Z 0 ω)) (μ n) =
        if i = j then 2 else 1 := by
  have h := (G n).observed_population_covariance
    (source_factor_mean (dimension n) (dimension n) (dimension_pos n) (dimension_pos n))
  have he := congrArg (fun A => A i j) h
  exact he.trans (dense_population_entry (dimension n) i j)

end
end PoetFormal.TernaryPOETInstance
