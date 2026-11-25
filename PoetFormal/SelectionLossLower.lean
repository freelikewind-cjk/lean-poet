import PoetFormal.SelectionOverfitReduction
import PoetFormal.SelectionLossUpper
import PoetFormal.ResidualRecoveryAsymptotic

/-! # Residual loss floor from actual residual recovery

The population lower bound below is on noise variances, as implied by source
Assumption 3.2(ii). It is not an assumed sample loss or estimated-error rate.
-/
open MeasureTheory
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section

theorem matrix_average_energy_le_of_rows {p T : ℕ} (A : Matrix (Fin p) (Fin T) ℝ)
    (hp : 0 < p) {e : ℝ} (h : ∀ i, rowMeanEnergy A i ≤ e) :
    matrixFrobenius A ^ 2 / ((p : ℝ) * T) ≤ e := by
  have he : matrixFrobenius A ^ 2 / ((p : ℝ) * T) = (∑ i, rowMeanEnergy A i) / p := by
    simp only [matrixFrobenius_sq, matrixEntrySquareSum, rowMeanEnergy, ← Finset.sum_div]
    ring
  rw [he]
  apply (div_le_iff₀ (show (0 : ℝ) < p by exact_mod_cast hp)).mpr
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem matrix_average_energy_ge_of_rows {p T : ℕ} (A : Matrix (Fin p) (Fin T) ℝ)
    (hp : 0 < p) {c : ℝ} (h : ∀ i, c ≤ rowMeanEnergy A i) :
    c ≤ matrixFrobenius A ^ 2 / ((p : ℝ) * T) := by
  have he : matrixFrobenius A ^ 2 / ((p : ℝ) * T) = (∑ i, rowMeanEnergy A i) / p := by
    simp only [matrixFrobenius_sq, matrixEntrySquareSum, rowMeanEnergy, ← Finset.sum_div]
    ring
  rw [he]
  apply (le_div_iff₀ (show (0 : ℝ) < p by exact_mod_cast hp)).mpr
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem residual_energy_lower_of_recovery {p T : ℕ}
    (U R : Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p) {c e : ℝ}
    (hU : c ≤ matrixFrobenius U ^ 2 / ((p : ℝ) * T))
    (herr : ∀ i, rowMeanEnergy (U - R) i ≤ e) :
    c / 2 - e ≤ matrixFrobenius R ^ 2 / ((p : ℝ) * T) := by
  have hE := matrix_average_energy_le_of_rows (U - R) hp herr
  have hn : matrixFrobenius U ≤ matrixFrobenius R + matrixFrobenius (U - R) := by
    simpa only [add_sub_cancel] using matrixFrobenius_add_le R (U - R)
  have hs := pow_le_pow_left₀ (matrixFrobenius_nonneg U) hn 2
  have he : matrixFrobenius U ^ 2 ≤ 2 * matrixFrobenius R ^ 2 +
      2 * matrixFrobenius (U - R) ^ 2 := by
    nlinarith [sq_nonneg (matrixFrobenius R - matrixFrobenius (U - R))]
  have hd := div_le_div_of_nonneg_right he (show (0 : ℝ) ≤ (p : ℝ) * T by positivity)
  rw [add_div, mul_div_assoc, mul_div_assoc] at hd
  linarith

theorem pcaResidualLoss_lower_of_recovery {p T K M : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p) (hT : 0 < T)
    (hM : M ≤ T) (hKM : K ≤ M) {c e : ℝ}
    (hU : c ≤ matrixFrobenius U ^ 2 / ((p : ℝ) * T))
    (herr : ∀ i, rowMeanEnergy (U - pcaResidual (B * Fᵀ + U) (hKM.trans hM)) i ≤ e) :
    c / 2 - e - ((M : ℝ) - K) * noiseSelectionScale U ≤
      pcaResidualLoss (B * Fᵀ + U) hM := by
  have hl := residual_energy_lower_of_recovery U _ hp hU herr
  change c / 2 - e ≤ pcaResidualLoss (B * Fᵀ + U) (hKM.trans hM) at hl
  have hg := pcaResidualLoss_overfit_gain_le_noise B F U hT hKM hM
  change pcaResidualLoss (B * Fᵀ + U) (hKM.trans hM) - pcaResidualLoss (B * Fᵀ + U) hM ≤
    ((M : ℝ) - K) * noiseSelectionScale U at hg
  linarith

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem residual_total_energy_lower (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    {c z : ℝ} (hpop : ∀ i, c ≤ processPopulationSecondMoment μ G.Z G.u i i)
    (hsample : ∀ i, |sampleProductError μ G.Z G.u G.u T ω i i| ≤ z) :
    c - z ≤ matrixFrobenius (G.residuals ω) ^ 2 / ((p : ℝ) * T) := by
  apply matrix_average_energy_ge_of_rows _ G.hp
  intro i
  have h := hsample i
  rw [sampleProductError_eq μ G.Z G.u G.u G.stationary G.measurable_Z G.measurable_u G.measurable_u G.hT] at h
  have he : rowMeanEnergy (G.residuals ω) i =
      (∑ t : Fin T, G.u i (G.Z (t : ℤ) ω) * G.u i (G.Z (t : ℤ) ω)) / (T : ℝ) := by
    simp only [rowMeanEnergy, residuals, processWindow, pow_two]
  rw [he]
  have hi := hpop i
  change c ≤ ∫ w, G.u i (G.Z 0 w) * G.u i (G.Z 0 w) ∂μ at hi
  linarith [(abs_le.mp h).1]

theorem selection_loss_lower_of_source (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    {M : ℕ} (hM : M ≤ T) (hKM : K ≤ M) {c z e : ℝ}
    (hpop : ∀ i, c ≤ processPopulationSecondMoment μ G.Z G.u i i)
    (hsample : ∀ i, |sampleProductError μ G.Z G.u G.u T ω i i| ≤ z)
    (herr : ∀ i, G.residualRowError ω i ≤ e) :
    (c - z) / 2 - e - ((M : ℝ) - K) * noiseSelectionScale (G.residuals ω) ≤
      pcaResidualLoss (G.B * (G.factors ω)ᵀ + G.residuals ω) hM :=
  pcaResidualLoss_lower_of_recovery G.B (G.factors ω) (G.residuals ω) G.hp G.hT hM hKM
    (G.residual_total_energy_lower ω hpop hsample) herr

/-- The loss floor is derived, not an input: only actual noise spectral control remains. -/
theorem selected_count_le_of_source_events (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    {M : ℕ} (hM : M ≤ T) (hKM : K ≤ M) {c g : ℝ} (hc : 0 < c)
    (hpop : ∀ i, c ≤ processPopulationSecondMoment μ G.Z G.u i i)
    (hpen : (M : ℝ) * g ≤ 1)
    (hsample : ∀ i, |sampleProductError μ G.Z G.u G.u T ω i i| ≤ c / 2)
    (herr : ∀ i, G.residualRowError ω i ≤ c / 8)
    (hnoise : noiseSelectionScale (G.residuals ω) < (c / 16) * g) :
    (pcaSelectedCount (G.B * (G.factors ω)ᵀ + G.residuals ω) hM g : ℕ) ≤ K := by
  have hs0 := noiseSelectionScale_nonneg (G.residuals ω)
  have hmn := mul_le_mul_of_nonneg_left hnoise.le (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  have hmp := mul_le_mul_of_nonneg_left hpen (show 0 ≤ c / 16 by positivity)
  have hk := mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) hs0
  have hgain : ((M : ℝ) - K) * noiseSelectionScale (G.residuals ω) ≤ c / 16 := by
    nlinarith only [hmn, hmp, hk]
  have hl := G.selection_loss_lower_of_source ω hM hKM hpop hsample herr
  apply pcaSelectedCount_le_of_noise G.B (G.factors ω) (G.residuals ω) G.hT hM hKM
    (show 0 < c / 16 by positivity)
  · linarith
  · exact (div_lt_iff₀ (show 0 < c / 16 by positivity)).mpr (by simpa [mul_comm] using hnoise)

theorem selected_count_overfit_source_tail (G : FixedFactorSource Ω E μ p T K S)
    {M : ℕ} (hM : M ≤ T) (hKM : K ≤ M) {c g : ℝ} (hc : 0 < c)
    (hpop : ∀ i, c ≤ processPopulationSecondMoment μ G.Z G.u i i)
    (hpen : (M : ℝ) * g ≤ 1) :
    μ.real {ω | K < (pcaSelectedCount (G.B * (G.factors ω)ᵀ + G.residuals ω) hM g : ℕ)} ≤
      (μ.real {ω | ∃ i, c / 2 < |sampleProductError μ G.Z G.u G.u T ω i i|} +
       μ.real {ω | ∃ i, c / 8 < G.residualRowError ω i}) +
       μ.real {ω | (c / 16) * g ≤ noiseSelectionScale (G.residuals ω)} := by
  let A := {ω | ∃ i, c / 2 < |sampleProductError μ G.Z G.u G.u T ω i i|}
  let B := {ω | ∃ i, c / 8 < G.residualRowError ω i}
  let D := {ω | (c / 16) * g ≤ noiseSelectionScale (G.residuals ω)}
  apply (measureReal_mono (μ := μ) (s₂ := (A ∪ B) ∪ D) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  intro ω hω
  by_contra hbad
  simp only [A, B, D, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_le] at hbad
  exact (not_lt_of_ge (G.selected_count_le_of_source_events ω hM hKM hc hpop hpen
    hbad.1.1 hbad.1.2 hbad.2)) hω

end FixedFactorSource
end
end PoetFormal
