import PoetFormal.SelectedPCA
import PoetFormal.ProbabilityTransfer
import PoetFormal.NoiseSelectionAsymptotic

/-! # Original recovery rates for the actual data-selected dimension

The displayed errors use the actual selected columns and rectangular alignment.
The count consistency premise is discharged from the source in the final theorem.
The probability bounds do not require measurability within this module.
`PCAMeasurable` proves the actual eigenbasis, selected estimates, and these
recovery events measurable, so the bounds also describe ordinary probabilities.
-/
open MeasureTheory Filter Asymptotics
open scoped Matrix Topology
namespace PoetFormal.FixedFactorSource
noncomputable section

section Definition
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}

def observed (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : Matrix (Fin p) (Fin T) ℝ :=
  G.B * (G.factors ω)ᵀ + G.residuals ω

def selectedCount (G : FixedFactorSource Ω E μ p T K S) (hM : M ≤ T) (g : ℝ) (ω : Ω) : ℕ :=
  pcaSelectedCount (G.observed ω) hM g

def selectedFactorError (G : FixedFactorSource Ω E μ p T K S) (hM : M ≤ T) (g : ℝ) (ω : Ω) : ℝ :=
  selectedFactorMaxError G.B (G.factors ω) (G.residuals ω) hM g G.hT

def selectedLoadingError (G : FixedFactorSource Ω E μ p T K S) (hM : M ≤ T) (g : ℝ) (ω : Ω) : ℝ :=
  selectedLoadingMaxError G.B (G.factors ω) (G.residuals ω) hM g G.hp

def selectedResidualRowError (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) (i : Fin p) : ℝ :=
  rowMeanEnergy (G.residuals ω - selectedPcaResidual (G.observed ω) hM g) i

theorem selectedFactorError_eq (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) (hc : G.selectedCount hM g ω = K) :
    G.selectedFactorError hM g ω = G.maxError ω :=
  selectedFactorMaxError_eq_of_count G.B (G.factors ω) (G.residuals ω) hM g G.hKT G.hT hc

theorem selectedLoadingError_eq (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) (hc : G.selectedCount hM g ω = K) :
    G.selectedLoadingError hM g ω = G.loadingMaxError ω :=
  selectedLoadingMaxError_eq_of_count G.B (G.factors ω) (G.residuals ω) hM g G.hKT G.hp hc

theorem selectedResidualRowError_eq (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) (hc : G.selectedCount hM g ω = K) (i : Fin p) :
    G.selectedResidualRowError hM g ω i = G.residualRowError ω i := by
  unfold selectedResidualRowError
  rw [selectedPcaResidual_eq_of_count (G.observed ω) hM g G.hKT hc]
  rfl

end Definition

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

/-- The two original Theorem 3.3 rates, for the actual selected dimension. -/
theorem selected_joint_recovery_original_rates
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    IsBigOInProbability μ (fun n => (G n).selectedLoadingError (hM n) (g n))
      (fun n => Real.sqrt (Real.log (p n) / T n) + 1 / Real.sqrt (p n : ℝ)) ∧
    IsBigOInProbability μ (fun n => (G n).selectedFactorError (hM n) (g n))
      (fun n => 1 / Real.sqrt (T n : ℝ) + (T n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p n : ℝ)) := by
  have hselect := selection_original_IC_consistency μ G hM hKM hp hT hgrowth hTp hc hpop g hg
  have hfixed := fixed_K_joint_recovery_original_rates μ G hp hT hgrowth
  constructor
  · exact isBigOInProbability_transfer μ (fun n => {ω | (G n).selectedCount (hM n) (g n) ω ≠ K})
      (fun n => (G n).loadingMaxError) _ _
      (fun n ω hω => (G n).selectedLoadingError_eq (hM n) (g n) ω (not_ne_iff.mp hω)) hselect hfixed.1
  · exact isBigOInProbability_transfer μ (fun n => {ω | (G n).selectedCount (hM n) (g n) ω ≠ K})
      (fun n => (G n).maxError) _ _
      (fun n ω hω => (G n).selectedFactorError_eq (hM n) (g n) ω (not_ne_iff.mp hω)) hselect hfixed.2

theorem selected_residual_rows_mean_square_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (μ n).real {ω | ∃ i, C * loadingRate (p n) (T n) ^ 2 <
        (G n).selectedResidualRowError (hM n) (g n) ω i} ≤ δ := by
  apply uniform_tail_transfer μ (fun n => {ω | (G n).selectedCount (hM n) (g n) ω ≠ K})
    (fun n => (G n).residualRowError) _ _
    (fun n ω hω i => (G n).selectedResidualRowError_eq (hM n) (g n) ω (not_ne_iff.mp hω) i)
    (selection_original_IC_consistency μ G hM hKM hp hT hgrowth hTp hc hpop g hg)
  exact residual_rows_mean_square_isBigO μ G hp hT hgrowth

end
end PoetFormal.FixedFactorSource
