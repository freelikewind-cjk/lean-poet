import PoetFormal.FixedFactorSource

/-! # Fixed-K C.9 mean and uniform rates from primitive source conditions

The model and probability space may vary along the triangular array; K and
the source constants are fixed. No error-rate or spectral-probability
assumption occurs in the theorem inputs. Random K is still a separate step.
-/

open MeasureTheory Filter
open scoped Topology
namespace PoetFormal
noncomputable section

theorem factorUniformRate_eq (p T : ℕ) :
    factorUniformRate p T = 1 / Real.sqrt (T : ℝ) + (T : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p : ℝ) := by
  unfold factorUniformRate
  rw [Real.sqrt_div (by positivity), Real.sqrt_one, Real.sqrt_div (Real.sqrt_nonneg _)]
  congr 2
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg T)]
  norm_num

namespace FactorSourceParameters

theorem spectralFailure_tendsto (S : FactorSourceParameters) (K : ℕ) {T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) : Tendsto (fun n => S.spectralFailure K (T n)) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hT)
  simpa only [spectralFailure, Function.comp_def, div_eq_mul_inv, mul_inv_rev, mul_assoc,
    mul_zero] using hi.const_mul (S.observation K * (S.d ^ 2)⁻¹)

theorem large_dimension_eventually (S : FactorSourceParameters) {p : ℕ → ℕ}
    (hp : Tendsto p atTop atTop) : ∀ᶠ n in atTop, S.N ≤ 2 * S.d * (p n : ℝ) := by
  have hd := S.hd
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hp
  filter_upwards [ht.eventually (eventually_ge_atTop (S.N / (2 * S.d)))] with n hn
  have h := (div_le_iff₀ (show 0 < 2 * S.d by positivity)).mp hn
  simpa only [Function.comp_def, mul_comm] using h

end FactorSourceParameters

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

/-- Fixed-K C.9(ii) on varying probability spaces, at the original rate. -/
theorem mean_error_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop) :
    IsBigOInProbability μ (fun n => (G n).meanError) (fun n => factorMeanRate (p n) (T n)) := by
  apply isBigOInProbability_of_tunable_tail μ _ _ (fun n => S.spectralFailure K (T n))
    (S.spectralFailure_tendsto K hT)
  intro ε hε
  obtain ⟨s, hs, hbudget⟩ := inverse_square_budget_exists (S.momentFailure K) ε hε
  let A := 4 / S.d ^ 2 * ((K : ℝ) * S.temporal ^ 2 + (K : ℝ) * s + 2 * (K : ℝ) * s ^ 2) + 1
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  filter_upwards [S.large_dimension_eventually hp] with n hlarge
  have hrad : S.meanRadius (p n) (T n) K s ≤ A * factorMeanRate (p n) (T n) :=
    factor_mean_radius_le (p n) (T n) K S.temporal s S.d hs S.hd
  calc
    _ ≤ (μ n).real {ω | S.meanRadius (p n) (T n) K s < |(G n).meanError ω|} :=
      measureReal_mono (μ := μ n) (fun _ hω => lt_of_le_of_lt hrad hω)
    _ ≤ S.spectralFailure K (T n) + S.momentFailure K / s ^ 2 := (G n).mean_error_tail hlarge hs
    _ ≤ _ := add_le_add le_rfl hbudget

/-- Fixed-K C.9(i), simultaneously controlling all factor coordinates. -/
theorem max_coordinate_mean_error_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hK0 : 0 < K) (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop) :
    IsBigOInProbability μ (fun n => (G n).maxCoordinateMeanError hK0)
      (fun n => factorMeanRate (p n) (T n)) := by
  intro δ hδ
  obtain ⟨A, hA, ht⟩ := mean_error_isBigO μ G hp hT δ hδ
  refine ⟨A, hA, ?_⟩
  filter_upwards [ht] with n hn
  apply le_trans (measureReal_mono (μ := μ n) (s₂ :=
    {ω | A * factorMeanRate (p n) (T n) < |(G n).meanError ω|}) ?_) hn
  intro ω hω
  have h := pcaFactorMaxCoordinateMeanError_bounds (G n).B ((G n).factors ω) ((G n).residuals ω)
    (G n).hKT hK0
  have ha : |(G n).maxCoordinateMeanError hK0 ω| ≤ |(G n).meanError ω| := by
    calc
      _ = (G n).maxCoordinateMeanError hK0 ω := abs_of_nonneg h.1
      _ ≤ (G n).meanError ω := h.2
      _ ≤ _ := le_abs_self _
  exact lt_of_lt_of_le hω ha

/-- Fixed-K C.9(iii). The maximum is over all observation times and uses
the actual PCA estimator, not a collection of hypothetical pointwise errors. -/
theorem uniform_error_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop) :
    IsBigOInProbability μ (fun n => (G n).maxError) (fun n => factorUniformRate (p n) (T n)) := by
  apply isBigOInProbability_of_tunable_tail μ _ _ (fun n => S.spectralFailure K (T n))
    (S.spectralFailure_tendsto K hT)
  intro ε hε
  obtain ⟨s, hs, hbudget⟩ := inverse_square_budget_exists (S.momentFailure K) ε hε
  let A := (1 / S.d) * (Real.sqrt ((K : ℝ) * S.temporal ^ 2) + Real.sqrt ((K : ℝ) * s) +
    2 * Real.sqrt ((K : ℝ) * s ^ 2)) + 1
  have hd := S.hd
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  filter_upwards [S.large_dimension_eventually hp] with n hlarge
  have hrad : S.uniformRadius (p n) (T n) K s ≤ A * factorUniformRate (p n) (T n) :=
    factor_uniform_radius_le (p n) (T n) K S.temporal s S.d hs S.hd
  calc
    _ ≤ (μ n).real {ω | S.uniformRadius (p n) (T n) K s < |(G n).maxError ω|} :=
      measureReal_mono (μ := μ n) (fun _ hω => lt_of_le_of_lt hrad hω)
    _ ≤ S.spectralFailure K (T n) + S.momentFailure K / s ^ 2 := (G n).uniform_error_tail hlarge hs
    _ ≤ _ := add_le_add le_rfl hbudget

theorem uniform_error_isBigO_original_rate
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop) :
    IsBigOInProbability μ (fun n => (G n).maxError)
      (fun n => 1 / Real.sqrt (T n : ℝ) + (T n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p n : ℝ)) := by
  simpa only [factorUniformRate_eq] using uniform_error_isBigO μ G hp hT

end FixedFactorSource
end
end PoetFormal
