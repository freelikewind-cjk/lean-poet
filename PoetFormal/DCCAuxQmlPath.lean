import PoetFormal.DCCAuxMarginalQml
import PoetFormal.DCCAuxInnovationVariation
import PoetFormal.DCCLawPullback

/-! The constant conditional variance QML theorem on the actual auxiliary
DCC row, including generated residuals depending on additional observations. -/

open Filter MeasureTheory
open scoped BigOperators Topology MeasureTheory

namespace PoetFormal.DCC

noncomputable section

/-- Uniform centered scores on a deterministic auxiliary row of each panel. -/
theorem fullBiasAuxQml_score_tendsto (d : ℕ → ℕ) (i : ∀ n, Fin (d n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (fullBiasPathLaw (d n)).real {w | ∃ θ : MarginalQmlParam,
      ε ≤ |auxQmlScore θ (fun k => fullBiasAuxSampleShock (i n) k w) n|}) atTop (𝓝 0) := by
  let X n := fullBiasAuxSampleShock (i n)
  let F n := fullBiasHistorySigma (d n)
  have hF n : Monotone (F n) := fun _ _ h => fullBiasHistorySigma_mono h
  have hx n k (w : ℕ → FullBiasCompactState (d n)) : |X n k w| ≤ fullBiasShockRadius :=
    fullBiasCompactShock_abs_le (w (k+1)) _
  apply auxQmlScore_uniform_of_pointwise (fun n => fullBiasPathLaw (d n)) X hx _ hε
  intro θ e he
  let Z n k (w : ℕ → FullBiasCompactState (d n)) := (X n k w)^2-1
  let W n k (w : ℕ → FullBiasCompactState (d n)) := (marginalQmlVariance θ (fun j => X n j w) k)⁻¹-1
  have hAdapt n k : Measurable[F n (k+1)] (fun w => (X n k w)^2) :=
    (fullBiasAuxSampleShock_measurable (i n) k).pow_const 2
  exact boundedInnovation_weightedAverage_tendsto (fun n => fullBiasPathLaw (d n)) F hF
    (fun n => fullBiasHistorySigma_le (d n)) Z W (fun n k => (hAdapt n k).sub_const _)
    (fun n k => ((auxQmlVariance_predictable (F n) (hF n) (X n) (hAdapt n) θ k).inv).sub_const _)
    (fun n k => fullBiasAuxSampleShock_cond_centered_square (i n) k)
    (fun n k w => auxQmlInnovation_abs (hx n k w))
    (fun n k w => auxQml_inverseWeight_abs θ (fun j => X n j w) k) he

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

set_option maxHeartbeats 750000 in
/-- On any extension of the actual state path law, every candidate improving
the unit benchmark predicts variances uniformly close to one. The only
remaining statistical input is uniform accuracy of the generated residuals. -/
theorem fullBiasAuxQml_all_fits_variance_tendsto_under_map
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (d : ℕ → ℕ) (i : ∀ n, Fin (d n)) (path : ∀ n, Ω n → ℕ → FullBiasCompactState (d n))
    (hLaw : ∀ n, MeasurePreserving (path n) (μ n) (fullBiasPathLaw (d n)))
    (y : ∀ n, ℕ → Ω n → ℝ) (horizon : ℕ → ℕ)
    (hResidual : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w |
      ∃ k < max n (horizon n), e ≤ |y n k w-fullBiasAuxSampleShock (i n) k (path n w)|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {w | ∃ θ : MarginalQmlParam,
      marginalQmlLoss θ (fun j => y n j w) n ≤ marginalQmlLoss auxUnitQmlParam (fun j => y n j w) n ∧
      ∃ k ≤ horizon n, ε ≤ |marginalQmlVariance θ (fun j => y n j w) k-1|}) atTop (𝓝 0) := by
  let X n k (w : Ω n) := fullBiasAuxSampleShock (i n) k (path n w)
  have hp (S : ∀ n, Set (ℕ → FullBiasCompactState (d n)))
      (h : Tendsto (fun n => (fullBiasPathLaw (d n)).real (S n)) atTop (𝓝 0)) :
      Tendsto (fun n => (μ n).real ((path n) ⁻¹' S n)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => measureReal_nonneg)
      (.of_forall fun n => measureReal_preimage_le (hLaw n) (S n)) h
  let c := fullBiasAuxSquareVariationConstant fullBiasShockRadius/2
  obtain ⟨hc,hSpread⟩ := fullBiasAuxSampleShock_spread_tendsto d i
  refine auxMarginalQml_all_fits_variance_tendsto_of_scores μ X y horizon fullBiasShockRadius_nonneg
    (c := c) hc (fun n k w => fullBiasCompactShock_abs_le ((path n w) (k+1)) _) ?_ ?_ ?_ hResidual hε
  · exact hp (fun n => {w | auxQmlAverage n (fun k => ((fullBiasAuxSampleShock (i n) k w)^2-1)^2) < c})
      hSpread
  · intro e he
    exact hp (fun n => {w | e ≤ |auxQmlAverage n (fun k => (fullBiasAuxSampleShock (i n) k w)^2-1)|})
      (fullBiasAuxSampleShock_mean_tendsto d i he)
  · intro e he
    exact hp (fun n => {w | ∃ θ : MarginalQmlParam,
      e ≤ |auxQmlScore θ (fun k => fullBiasAuxSampleShock (i n) k w) n|})
      (fullBiasAuxQml_score_tendsto d i he)

/-- A directly usable form for the selected initialised GARCH fit. -/
theorem fullBiasAuxQml_fitted_variance_tendsto_under_map
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (d : ℕ → ℕ) (i : ∀ n, Fin (d n)) (path : ∀ n, Ω n → ℕ → FullBiasCompactState (d n))
    (hLaw : ∀ n, MeasurePreserving (path n) (μ n) (fullBiasPathLaw (d n)))
    (y : ∀ n, ℕ → Ω n → ℝ) (horizon : ℕ → ℕ)
    (hResidual : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w |
      ∃ k < max n (horizon n), e ≤ |y n k w-fullBiasAuxSampleShock (i n) k (path n w)|}) atTop (𝓝 0))
    (est : ∀ n, Ω n → MarginalQmlParam)
    (hFit : ∀ n w, marginalQmlLoss (est n w) (fun j => y n j w) n ≤
      marginalQmlLoss auxUnitQmlParam (fun j => y n j w) n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {w | ∃ k ≤ horizon n,
      ε ≤ |marginalQmlVariance (est n w) (fun j => y n j w) k-1|}) atTop (𝓝 0) := by
  have hAll := fullBiasAuxQml_all_fits_variance_tendsto_under_map μ d i path hLaw y horizon hResidual hε
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hAll
  exact .of_forall fun n => measureReal_mono (fun w hw => ⟨est n w,hFit n w,hw⟩) (measure_ne_top _ _)

end
end PoetFormal.DCC
