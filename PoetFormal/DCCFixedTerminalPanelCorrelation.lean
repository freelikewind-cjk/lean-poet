import PoetFormal.DCCFixedTerminalRawLaw
import PoetFormal.DCCSelectedTerminalShock

/-! The threshold and the marginal GARCH filters use the same panel of
estimated residuals. The fixed-date correlation bound allows the two DCC
coefficients and the threshold level to depend on that entire sample. -/

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

/-- Parameters fitted separately to the rows of one actual residual panel. -/
def terminalPanelMargins {p n : ℕ} (x : Fin n → Fin p → ℝ)
    (fit : Fin p → (Fin n → ℝ) → MarginalQmlParam) : Fin p → MarginalQmlParam :=
  fun row => fit row (fun t => x t row)

/-- A lower bound for the fitted three-row correlation, with data-dependent
threshold and coefficients. The only statistical input about the extracted
panel concerns its three raw return rows, prior to volatility fitting. -/
theorem fullBiasTerminalPanelCorrelation_risk_under_maps
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (d : ℕ → ℕ) (i : ∀ n, Fin (d n))
    (path : ∀ n, Ω n → ℕ → FullBiasCompactState (d n))
    (hPath : ∀ n, MeasurePreserving (path n) (μ n) (fullBiasPathLaw (d n)))
    (seed : ∀ n, Ω n → SeedPath 3) (hSeed : ∀ n, MeasurePreserving (seed n) (μ n) biasPathLaw)
    (hMatch : ∀ n, ∀ᵐ w ∂μ n, ∀ t j, fullBiasCompactShock ((path n w) t) (Sum.inl j) =
      biasShockPath (t : ℤ) (seed n w) j)
    (panel : ∀ n, Ω n → Fin n → Fin (2+d n) → ℝ)
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n, terminalMarginalComparisons (fit n))
    (hPair : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w | ∃ (j : Fin 2) (t : Fin n), e ≤
      |panel n w t (fullBiasProtectedRows (d n) j)-biasVaryingReturn ((t.val : ℤ)+1) (seed n w) j|}) atTop (𝓝 0))
    (hAux : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w | ∃ t : Fin n, e ≤
      |panel n w t (finSumFinEquiv (Sum.inr (i n)))-fullBiasAuxSampleShock (i n) t.val (path n w)|}) atTop (𝓝 0))
    (C a b : ∀ n, Ω n → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ Cmax) (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w ≤ 1 ∧ b n w < 1) :
    ∃ η > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, p ≤ (μ n).real {w |
      let rows := terminalRows (i n)
      let block := extractedResidualBlockWithCoefficients (terminalPanelMargins (panel n w) (fit n) ∘ rows)
        (fun t => panel n w t ∘ rows) (C n w) (rate n) (a n w) (b n w)
      η ≤ ‖conditionalCovariance (fun _ => 1) (rawState block.inputs (n+1)) -
        fullBiasTerminalTrueCorrelation (i n) (path n w n)‖} := by
  let θ n (w : Ω n) := terminalPanelMargins (panel n w) (fit n) ∘ terminalRows (i n)
  let x n (w : Ω n) (t : Fin n) := panel n w t ∘ terminalRows (i n)
  obtain ⟨D,_,hD⟩ := fullBiasTerminalThreeShocks_tendsto_under_maps μ d i path hPath seed hSeed hMatch
    panel fit hFit hPair hAux
  refine fullBiasTerminalFittedCorrelation_fixed_date_risk_under_map d i μ path hPath a b hAB _ ?_
  intro e he
  apply fullBiasTerminalRaw_tendsto_of_fitted_shocks μ d i path hPath θ x C a b rate hC hr hRate
    (fun n w => ⟨(hAB n w).1,(hAB n w).2.1,(hAB n w).2.2.1⟩) _ he
  refine ⟨D,?_⟩
  intro δ hδ
  obtain ⟨k,hk⟩ := hD δ hδ
  refine ⟨k,?_⟩
  change Tendsto (fun n => (μ n).real {w | fullBiasTerminalShockFailure (i n) (path n w)
    ((initializedFittedPanelGarchInput (panel n w) (fit n)).onCoordinates (terminalRows (i n))) n k D δ})
    atTop (𝓝 0) at hk
  simp_rw [initializedFittedPanelGarchInput_onCoordinates] at hk
  exact hk

end

end PoetFormal.DCC
