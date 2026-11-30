import PoetFormal.DCCIdentifiableFactorFullPanel
import PoetFormal.DCCFixedTerminalPanelCorrelation

/-! The fixed terminal correlation comparison for the actual OLS and
SOFAR panel with independent, identifiable, nonconstant factor margins. -/

open Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

/-- At the next prediction date, every allowed shared DCC coefficient fit
has a positive correlation-error tail. OLS, global SOFAR, rowwise global
QML, soft thresholding and the DCC predictor all use the same returns. -/
theorem identifiableTerminalPanelCorrelation_fixed_date_risk
    (d m : ℕ → ℕ) (i : ∀ n, Fin (d n)) (hi : ∀ᶠ n in atTop, m n ≤ (i n).val)
    (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → ℝ)
    (f : ∀ n, IdentifiableFullPanelPath (d n) → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (identifiableFullPanelOLS (m n) (A n) w)
      ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n, terminalMarginalComparisons (fit n))
    (C a b : ∀ n, IdentifiableFullPanelPath (d n) → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0))
    (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w ≤ 1 ∧ b n w < 1) :
    ∃ η > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, p ≤ (identifiableFullPanelLaw (d n)).real {w |
      let rows := terminalRows (i n)
      let x := identifiableFullPanelExtracted (m n) (A n) (g n w) (f n w) w
      let block := extractedResidualBlockWithCoefficients (terminalPanelMargins x (fit n) ∘ rows)
        (fun t => x t ∘ rows) (C n w) (rate n) (a n w) (b n w)
      η ≤ ‖conditionalCovariance (fun _ => 1) (rawState block.inputs (n+1)) -
        fullBiasTerminalTrueCorrelation (i n) (w.1.1.1.2 n)‖} :=
  fullBiasTerminalPanelCorrelation_risk_under_maps (fun n => identifiableFullPanelLaw (d n)) d i
    (fun _ w => w.1.1.1.2) (fun n => identifiableFullPanel_stateLaw (d n))
    (fun _ w => w.1.1.1.1) (fun n => identifiableFullPanel_seedLaw (d n))
    (fun n => identifiableFullPanel_pairShocks (d n))
    (fun n w => identifiableFullPanelExtracted (m n) (A n) (g n w) (f n w) w) fit hFit
    (identifiableFullPanel_extracted_pair_tendsto d m A g f hMin)
    (identifiableFullPanel_extracted_aux_tendsto d m i hi A g f hMin)
    C a b rate hC hr hRate hAB

end

end PoetFormal.DCC
