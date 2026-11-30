import PoetFormal.DCCFixedTerminalExampleInputs
import PoetFormal.DCCFixedTerminalTotalFinite

/-! A fixed, growing-panel experiment for equation (3.15). The covariance
on the right of the comparison is the conditional covariance of the next
asset returns given the observed history. -/

open MeasureTheory Filter
open scoped Topology BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

abbrev TerminalExampleMatrix (n : ℕ) := Matrix (Fin (2+identifiableGrowthD n)) (Fin (2+identifiableGrowthD n)) ℝ

def terminalExampleSelectionFailure (n : ℕ) : Set (TerminalExamplePath n) :=
  identifiableTerminalSelectionFailure (T := n) (identifiableGrowthM n) (identifiableGrowthObservedLoading n)
    (fun w => (terminalExampleSofar n w).1)

/-- Equation (3.15) on samples where the edge rule selects the one
nonzero latent factor. The factor and asset variances use actual QML fits. -/
def terminalExampleForecast (n : ℕ) (w : TerminalExamplePath n) (C a b : ℝ) : TerminalExampleMatrix n :=
  let s := terminalExampleSofar n w
  let x := terminalExampleResiduals n w
  identifiableTerminalPanelEstimate (identifiableGrowthM n) (identifiableGrowthObservedLoading n) s.1 s.2 w
    (terminalPanelMargins x fun _ => terminalSampleMarginal n) (terminalSampleMarginal n (identifiablePanelObserved w))
    (terminalSampleFactorCovariance s.2) C (terminalExampleRate n) a b

def terminalExampleTruth (n : ℕ) : TerminalExamplePath n → TerminalExampleMatrix n :=
  identifiableTerminalConditionalCovariance (identifiableGrowthObservedLoading n)
    (identifiableFullLatentLoading (identifiableGrowthD n) (identifiableGrowthM n)) n

/-- The same fully fitted estimate can be compared against any target whose
selected entries agree with the three observable conditional moments. -/
theorem terminalExample_operatorNorm_lower_of_three
    (C a b : ∀ n, TerminalExamplePath n → ℝ) {B : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ B)
    (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w < 1)
    (V : ∀ n, TerminalExamplePath n → TerminalExampleMatrix n)
    (hV : ∀ᶠ n in atTop, ∀ᵐ w ∂identifiableFullPanelLaw (identifiableGrowthD n),
      let i := identifiableGrowthAux n
      let D := Matrix.diagonal (fullBiasTerminalScale n w.1.1.1.1)
      (V n w).submatrix (fullBiasTerminalRows i) (fullBiasTerminalRows i) =
        D * fullBiasTerminalTrueCorrelation i (w.1.1.1.2 n) * D) :
    ∃ ε > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, p ≤ (identifiableFullPanelLaw (identifiableGrowthD n)).real {w |
      w ∉ terminalExampleSelectionFailure n ∧ ε ≤
        ‖terminalExampleForecast n w (C n w) (a n w) (b n w)-V n w‖} := by
  let d := identifiableGrowthD
  let m := identifiableGrowthM
  let A := identifiableGrowthObservedLoading
  let i := identifiableGrowthAux
  let g n (w : TerminalExamplePath n) := (terminalExampleSofar n w).1
  let f n (w : TerminalExamplePath n) := (terminalExampleSofar n w).2
  let fit n (_ : Fin (2+d n)) := terminalSampleMarginal n
  have hFit n : terminalMarginalComparisons (fit n) := terminalSampleMarginal_compares n (2+d n)
  have hMin n (w : TerminalExamplePath n) : IsRankOneSofarMin (identifiableFullPanelOLS (m n) (A n) w)
      ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w) := terminalSampleSofar_optimal _
  have hi : ∀ᶠ n in atTop, m n ≤ (i n).val := .of_forall identifiableGrowth_aux_outside
  have hAB' n (w : TerminalExamplePath n) : 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w ≤ 1 ∧ b n w < 1 := by
    obtain ⟨ha,hb,hab⟩ := hAB n w
    exact ⟨ha,hb,hab.le,by linarith⟩
  have hCorr := identifiableTerminalPanelCorrelation_fixed_date_risk d m i hi A g f hMin fit hFit C a b
    terminalExampleRate hC terminalExampleRate_nonneg identifiableGrowth_threshold_rate hAB'
  exact identifiableTerminalSelectedTotal_risk_of_correlation_risk_given d m i hi A identifiableGrowth_observed_rows
    g f hMin identifiableGrowth_dimensions identifiableGrowth_noise_order
    (fun n w => terminalPanelMargins (terminalExampleResiduals n w) (fit n))
    (fun n w => terminalSampleMarginal n (identifiablePanelObserved w))
    (fun n w => terminalSampleFactorCovariance (f n w)) C (fun n _ => terminalExampleRate n) a b V hV hCorr

/-- For every returned admissible DCC pair and every uniformly bounded
nonnegative threshold multiplier, there is a fixed positive error tail at
the very next date, even jointly with successful latent-rank recovery. -/
theorem dccEpoet_fixedTerminal_operatorNorm_lower
    (C a b : ∀ n, TerminalExamplePath n → ℝ) {B : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ B)
    (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w < 1) :
    ∃ ε > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, p ≤ (identifiableFullPanelLaw (identifiableGrowthD n)).real {w |
      w ∉ terminalExampleSelectionFailure n ∧ ε ≤
        ‖terminalExampleForecast n w (C n w) (a n w) (b n w)-terminalExampleTruth n w‖} := by
  apply terminalExample_operatorNorm_lower_of_three C a b hC hAB
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact identifiableTerminalConditionalCovariance_three _ _ (identifiableGrowthAux n) hn
    (identifiableGrowth_observed_rows n) (identifiableGrowth_latent_rows n)

/-- Conditional covariance of the next return using only observations
1 through n of the traded assets and the observable factor. -/
def terminalExampleFiniteTruth (n : ℕ) : TerminalExamplePath n → TerminalExampleMatrix n :=
  identifiableTerminalFiniteCovariance (identifiableGrowthObservedLoading n)
    (identifiableFullLatentLoading (identifiableGrowthD n) (identifiableGrowthM n)) n

/-- Even when the forecast and the true conditional covariance both use
exactly the finite sample, the positive terminal error tail persists. -/
theorem dccEpoet_finiteSample_fixedTerminal_operatorNorm_lower
    (C a b : ∀ n, TerminalExamplePath n → ℝ) {B : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ B)
    (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w < 1) :
    ∃ ε > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, p ≤ (identifiableFullPanelLaw (identifiableGrowthD n)).real {w |
      w ∉ terminalExampleSelectionFailure n ∧ ε ≤
        ‖terminalExampleForecast n w (C n w) (a n w) (b n w)-terminalExampleFiniteTruth n w‖} := by
  apply terminalExample_operatorNorm_lower_of_three C a b hC hAB
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact identifiableTerminalFiniteCovariance_three _ _ (identifiableGrowthAux n) hn
    (identifiableGrowth_observed_rows n) (identifiableGrowth_latent_rows n)

/-- Any implementation agreeing with the estimator on the correct-rank
event inherits the error, whatever it returns for other selected ranks. -/
theorem dccEpoet_fixedTerminal_not_consistent
    (C a b : ∀ n, TerminalExamplePath n → ℝ) {B : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ B)
    (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w < 1)
    (forecast : ∀ n, TerminalExamplePath n → TerminalExampleMatrix n)
    (hForecast : ∀ n w, w ∉ terminalExampleSelectionFailure n →
      forecast n w = terminalExampleForecast n w (C n w) (a n w) (b n w)) :
    ∃ ε > (0 : ℝ), ¬Tendsto (fun n => (identifiableFullPanelLaw (identifiableGrowthD n)).real {w |
      ε ≤ ‖forecast n w-terminalExampleTruth n w‖}) atTop (𝓝 0) := by
  obtain ⟨ε,hε,p,hp,hLower⟩ := dccEpoet_fixedTerminal_operatorNorm_lower C a b hC hAB
  refine ⟨ε,hε,?_⟩
  intro hZero
  have hEvent : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hLower,hZero.eventually (gt_mem_nhds hp)] with n hMass hSmall
    have h := hMass.trans (measureReal_mono (s₂ := {w | ε ≤ ‖forecast n w-terminalExampleTruth n w‖})
      (fun w hw => by
        rcases hw with ⟨hRank,hErr⟩
        change ε ≤ ‖forecast n w-terminalExampleTruth n w‖
        rw [hForecast n w hRank]
        exact hErr) (measure_ne_top _ _))
    exact (not_lt_of_ge h) hSmall
  exact hEvent.exists.elim fun _ h => h

end

end PoetFormal.DCC
