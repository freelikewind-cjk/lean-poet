import PoetFormal.DCCDataSelectors
import PoetFormal.DCCSofarDataSelector
import PoetFormal.DCCIdentifiableTerminalCorrelation
import PoetFormal.DCCIdentifiableFactorGrowth

/-! A fully specified sequence of sample fits. The deterministic choice
rules are measurable functions of exactly the finite data they fit. -/

open Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

private theorem examplePenalty_nonneg (n : ℕ) : 0 ≤ (n : ℝ)*fullBiasMixedNoiseBound :=
  mul_nonneg (Nat.cast_nonneg n) fullBiasMixedNoiseBound_pos.le

def terminalSampleSofar {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) : (Fin p → ℝ) × (Fin n → ℝ) :=
  let h := exists_measurable_rankOneSofarFit n p (examplePenalty_nonneg n)
  (h.choose U,h.choose_spec.choose U)

theorem terminalSampleSofar_optimal {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) :
    IsRankOneSofarMin U ((n : ℝ)*fullBiasMixedNoiseBound) (terminalSampleSofar U).1 (terminalSampleSofar U).2 :=
  (exists_measurable_rankOneSofarFit n p (examplePenalty_nonneg n)).choose_spec.choose_spec.2.2 U

theorem terminalSampleSofar_measurable (n p : ℕ) :
    Measurable (@terminalSampleSofar n p) := by
  let h := exists_measurable_rankOneSofarFit n p (examplePenalty_nonneg n)
  exact h.choose_spec.choose_spec.1.prodMk h.choose_spec.choose_spec.2.1

def terminalSampleMarginal (n : ℕ) : (Fin n → ℝ) → MarginalQmlParam :=
  (exists_legal_panel_marginalQmlFit (fun _ => 1)).choose n 0

theorem terminalSampleMarginal_measurable (n : ℕ) : Measurable (terminalSampleMarginal n) :=
  (exists_legal_panel_marginalQmlFit (fun _ => 1)).choose_spec.1 n 0

theorem terminalSampleMarginal_legal (n : ℕ) (x : Fin n → ℝ) :
    terminalSampleMarginal n x ∈ legalMarginalFitSet :=
  (exists_legal_panel_marginalQmlFit (fun _ => 1)).choose_spec.2.1 n 0 x

theorem terminalSampleMarginal_optimal (n : ℕ) (x : ℕ → ℝ) (θ : MarginalQmlParam)
    (hθ : θ ∈ legalMarginalFitSet) :
    marginalQmlLoss (terminalSampleMarginal n fun j => x j.val) x n ≤ marginalQmlLoss θ x n :=
  (exists_legal_panel_marginalQmlFit (fun _ => 1)).choose_spec.2.2.1 n 0 x θ hθ

theorem terminalSampleMarginal_compares (n p : ℕ) :
    terminalMarginalComparisons (fun _ : Fin p => terminalSampleMarginal n) :=
  fun _ z => (exists_legal_panel_marginalQmlFit (fun _ => 1)).choose_spec.2.2.2 n 0 z

abbrev TerminalExamplePath (n : ℕ) := IdentifiableFullPanelPath (identifiableGrowthD n)

def terminalExampleSofar (n : ℕ) (w : TerminalExamplePath n) :=
  terminalSampleSofar (identifiableFullPanelOLS (T := n) (identifiableGrowthM n) (identifiableGrowthObservedLoading n) w)

def terminalExampleResiduals (n : ℕ) (w : TerminalExamplePath n) :=
  let s := terminalExampleSofar n w
  identifiableFullPanelExtracted (identifiableGrowthM n) (identifiableGrowthObservedLoading n) s.1 s.2 w

def terminalExampleRate (n : ℕ) : ℝ :=
  identifiablePaperRate (2+identifiableGrowthD n) n (identifiableGrowthM n)

theorem terminalExampleRate_nonneg (n : ℕ) : 0 ≤ terminalExampleRate n := by
  unfold terminalExampleRate identifiablePaperRate
  positivity

/-- In a scalar factor block its conditional correlation is one. The latent
factor score supplied by SOFAR is fitted on exactly the same finite sample. -/
def terminalSampleFactorCovariance {n : ℕ} (score : Fin n → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  marginalQmlVariance (terminalSampleMarginal n score)
    (fun t => if h : t < n then score ⟨t,h⟩ else 0) n • 1

end

end PoetFormal.DCC
