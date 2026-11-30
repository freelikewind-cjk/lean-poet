import PoetFormal.DCCEpoetFixedTerminalCounterexample
import PoetFormal.DCCFixedTerminalMeasurability
import PoetFormal.DCCFullQmlSelector
import PoetFormal.PortfolioMeasurable

/-! Full correlation QML on the same SOFAR residuals used by the
fixed-date counterexample. -/

open MeasureTheory Filter
open scoped Topology BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def terminalExampleGarch (n : ℕ) (w : TerminalExamplePath n) :=
  initializedFittedPanelGarchInput (terminalExampleResiduals n w) (fun _ => terminalSampleMarginal n)

/-- The full likelihood of the residual correlation block used inside
the total forecast, on the actual fitted residuals and sample dates. -/
def terminalExampleCorrelationLoss (n : ℕ) (w : TerminalExamplePath n) (c : ℝ) (r : ℝ × ℝ) : ℝ :=
  let x := terminalExampleResiduals n w
  initializedFullCorrelationLoss (extractedResidualBlockWithCoefficients
    (terminalPanelMargins x fun _ => terminalSampleMarginal n) x c (terminalExampleRate n) r.1 r.2).inputs n

def terminalExamplePositiveTarget (n : ℕ) (w : TerminalExamplePath n) (c : ℝ) : Prop :=
  (standardizedResidualTarget (terminalExampleGarch n w) n c (terminalExampleRate n)).PosDef

def terminalExampleRankAndError (n : ℕ) (w : TerminalExamplePath n) (c : ℝ) (r : ℝ × ℝ) (ε : ℝ) : Prop :=
  w ∉ terminalExampleSelectionFailure n ∧
    ε ≤ ‖terminalExampleForecast n w c r.1 r.2-terminalExampleFiniteTruth n w‖

private theorem terminalCorrelationInputs_measurable (n : ℕ) {c : TerminalExamplePath n → ℝ}
    (hc : Measurable[terminalExampleDataField n] c) :
    Measurable[terminalExampleDataField n]
      (fun w => standardizedResidualTarget (terminalExampleGarch n w) n (c w) (terminalExampleRate n)) ∧
    Measurable[terminalExampleDataField n]
      (fun w (t : Fin (n+1)) => standardizedMarginalShock (terminalExampleGarch n w) t.val) := by
  let : MeasurableSpace (TerminalExamplePath n) := terminalExampleDataField n
  have hx := terminalExampleResiduals_finite_measurable n
  have hθ : Measurable (fun w => terminalPanelMargins (terminalExampleResiduals n w) fun _ => terminalSampleMarginal n) :=
    Measurable.of_eval fun _ => (terminalSampleMarginal_measurable n).comp
      (Measurable.of_eval fun _ => hx.eval.eval)
  have h := extractedResidualInputs_measurable hθ hx hc (measurable_const (a := terminalExampleRate n))
  exact ⟨Measurable.of_eval_matrix _ h.2.2,Measurable.of_eval fun t =>
    Measurable.of_eval fun i => h.2.1 t.val i⟩

private theorem terminalThreshold_isHermitian {d p q n : ℕ} (g : MarginalGarchInputs d p q) (c rate : ℝ) :
    (standardizedResidualTarget g n c rate).IsHermitian := by
  let Z := standardizedShockTarget g n
  let u := standardizedShockSample g n
  have hZ : ∀ i j, Z i j = Z j i := residualSampleCovariance_symmetric _
  have hL (i j : Fin d) : residualThresholdLevels u Z c rate i j = residualThresholdLevels u Z c rate j i := by
    simp only [residualThresholdLevels,Matrix.of_apply,hZ i j]
    congr 4
    funext t
    rw [mul_comm (u t i) (u t j)]
  have h := offDiagonalThreshold_symmetric softThreshold _ _ hL hZ
  ext i j
  exact h j i

theorem terminalExamplePositiveTarget_measurableSet (n : ℕ) {c : TerminalExamplePath n → ℝ}
    (hc : Measurable[terminalExampleDataField n] c) :
    MeasurableSet[terminalExampleDataField n] {w | terminalExamplePositiveTarget n w (c w)} := by
  let : MeasurableSpace (TerminalExamplePath n) := terminalExampleDataField n
  exact posDef_event_measurable_of_hermitian
    (terminalCorrelationInputs_measurable n hc).1 (fun w => terminalThreshold_isHermitian _ _ _)

/-- All samples have an actual full-block global QML fit on K for the
zero multiplier. The same fitted coefficients exhibit the operator-norm
error jointly with correct selection at the fixed date n+1. -/
theorem dccEpoet_fixedTerminal_qml_zero_threshold (K : Set (ℝ × ℝ))
    (hK : IsCompact K) (hne : K.Nonempty) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hlegal : ∀ r ∈ K, 0 ≤ r.1 ∧ b₀ ≤ r.2 ∧ r.1+r.2 < 1) :
    ∃ fit : ∀ n, TerminalExamplePath n → K, (∀ n, Measurable[terminalExampleDataField n] (fit n)) ∧
      (∀ n w (r : K), terminalExampleCorrelationLoss n w 0 (fit n w).val ≤
        terminalExampleCorrelationLoss n w 0 r.val) ∧
      ∃ ε > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        p ≤ (identifiableFullPanelLaw (identifiableGrowthD n)).real
          {w | terminalExampleRankAndError n w 0 (fit n w).val ε} := by
  choose s hs hMin using fun n => exists_fullCorrelationQmlFit_zero_threshold
    (2+identifiableGrowthD n) n K hK hne hb₀ hlegal
  let y n (w : TerminalExamplePath n) := fullCorrelationQmlDataOfGarch (P := Matrix.PosSemidef)
    (terminalExampleGarch n w) n (standardizedShockTarget (terminalExampleGarch n w) n)
    (standardizedShockTarget_posSemidef (terminalExampleGarch n w) n)
  let fit n (w : TerminalExamplePath n) := s n (y n w)
  have hFit n : Measurable[terminalExampleDataField n] (fit n) := by
    let : MeasurableSpace (TerminalExamplePath n) := terminalExampleDataField n
    have h := terminalCorrelationInputs_measurable n (c := fun _ => 0) measurable_const
    have hS : Measurable (fun w => standardizedShockTarget (terminalExampleGarch n w) n) := by
      simpa only [standardizedResidualTarget_zero_multiplier] using h.1
    exact (hs n).comp (hS.subtype_mk.prodMk h.2)
  refine ⟨fit,hFit,fun n w r => hMin n 1 1 (terminalExampleGarch n w) (terminalExampleRate n) r,?_⟩
  exact dccEpoet_finiteSample_fixedTerminal_operatorNorm_lower (fun _ _ => 0)
    (fun n w => (fit n w).val.1) (fun n w => (fit n w).val.2) (B := 0) (fun _ _ => ⟨le_rfl,le_rfl⟩)
    (fun n w => ⟨(hlegal _ (fit n w).property).1,hb₀.le.trans (hlegal _ (fit n w).property).2.1,
      (hlegal _ (fit n w).property).2.2⟩)

/-- For a positive threshold multiplier, the compact search contains the
true coefficients (7/24,0). A single measurable rule is an exact minimum
on every sample with a positive definite target. Target failure or a
correct-rank terminal error has positive mass without any additional
probability hypothesis. Under high-probability target positivity, both
target success and the correct-rank error occur with positive mass. -/
theorem dccEpoet_fixedTerminal_qml_positive_target (K : Set (ℝ × ℝ))
    (hK : IsCompact K) (htrue : ((7/24 : ℝ),0) ∈ K)
    (hlegal : ∀ r ∈ K, 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1+r.2 < 1)
    (C : ∀ n, TerminalExamplePath n → ℝ) {B : ℝ}
    (hCm : ∀ n, Measurable[terminalExampleDataField n] (C n)) (hC : ∀ n w, 0 < C n w ∧ C n w ≤ B) :
    ∃ fit : ∀ n, TerminalExamplePath n → K, (∀ n, Measurable[terminalExampleDataField n] (fit n)) ∧
      (∀ n w, terminalExamplePositiveTarget n w (C n w) → ∀ r : K,
        terminalExampleCorrelationLoss n w (C n w) (fit n w).val ≤ terminalExampleCorrelationLoss n w (C n w) r.val) ∧
      ∃ ε > (0 : ℝ), ∃ p > (0 : ℝ), (∀ᶠ n : ℕ in atTop,
        p ≤ (identifiableFullPanelLaw (identifiableGrowthD n)).real
          {w | ¬terminalExamplePositiveTarget n w (C n w) ∨ (terminalExamplePositiveTarget n w (C n w) ∧
            terminalExampleRankAndError n w (C n w) (fit n w).val ε)}) ∧
        (Tendsto (fun n => (identifiableFullPanelLaw (identifiableGrowthD n)).real
          {w | ¬terminalExamplePositiveTarget n w (C n w)}) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop,
          p/2 ≤ (identifiableFullPanelLaw (identifiableGrowthD n)).real
            {w | terminalExamplePositiveTarget n w (C n w) ∧
              terminalExampleRankAndError n w (C n w) (fit n w).val ε}) := by
  classical
  let G (n : ℕ) := {w : TerminalExamplePath n | terminalExamplePositiveTarget n w (C n w)}
  have hG n : MeasurableSet[terminalExampleDataField n] (G n) :=
    terminalExamplePositiveTarget_measurableSet n (hCm n)
  choose s hs hMin using fun n => exists_fullCorrelationQmlFit_of_positive_threshold_target
    (2+identifiableGrowthD n) n K hK ⟨_,htrue⟩ hlegal
  let y n (w : G n) := fullCorrelationQmlDataOfGarch (P := Matrix.PosDef)
    (terminalExampleGarch n w.val) n _ w.property
  let fit n (w : TerminalExamplePath n) : K := if h : w ∈ G n then s n (y n ⟨w,h⟩) else ⟨_,htrue⟩
  have hFit n : Measurable[terminalExampleDataField n] (fit n) := by
    let : MeasurableSpace (TerminalExamplePath n) := terminalExampleDataField n
    have h := terminalCorrelationInputs_measurable n (hCm n)
    have hy : Measurable (y n) :=
      (h.1.comp measurable_subtype_coe).subtype_mk.prodMk (h.2.comp measurable_subtype_coe)
    exact ((hs n).comp hy).dite measurable_const (hG n)
  refine ⟨fit,hFit,?_,?_⟩
  · intro n w hw r
    have h : fit n w = s n (y n ⟨w,hw⟩) := dite_eq_left (show w ∈ G n from hw)
    rw [h]
    exact hMin n 1 1 (terminalExampleGarch n w) (C n w) (terminalExampleRate n) hw r
  · obtain ⟨ε,hε,p,hp,hLarge⟩ := dccEpoet_finiteSample_fixedTerminal_operatorNorm_lower C
      (fun n w => (fit n w).val.1) (fun n w => (fit n w).val.2)
      (fun n w => ⟨(hC n w).1.le,(hC n w).2⟩)
      (fun n w => hlegal _ (fit n w).property)
    refine ⟨ε,hε,p,hp,?_,?_⟩
    · filter_upwards [hLarge] with n hn
      refine hn.trans (measureReal_mono (fun w hw => ?_) (measure_ne_top _ _))
      by_cases h : terminalExamplePositiveTarget n w (C n w)
      · exact Or.inr ⟨h,hw⟩
      · exact Or.inl h
    · intro hPD
      filter_upwards [hLarge,hPD.eventually (gt_mem_nhds (half_pos hp))] with n hn hsmall
      let E := {w : TerminalExamplePath n | terminalExampleRankAndError n w (C n w) (fit n w).val ε}
      let μ := identifiableFullPanelLaw (identifiableGrowthD n)
      have hsub : E ⊆ (G n ∩ E) ∪ (G n)ᶜ := fun w hw => by
        by_cases h : w ∈ G n
        · exact Or.inl ⟨h,hw⟩
        · exact Or.inr h
      have hm := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
      change μ.real (G n)ᶜ < p/2 at hsmall
      change p ≤ μ.real E at hn
      change p/2 ≤ μ.real (G n ∩ E)
      linarith only [hn,hsmall,hm]

end
end PoetFormal.DCC
