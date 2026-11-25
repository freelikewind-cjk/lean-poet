import PoetFormal.CommonComponentAsymptotic
import PoetFormal.CommonComponentRateLimit
import PoetFormal.UniformEntryProbability
import PoetFormal.PCAMeasurable

/-! # Corollary 3.1 and C.11 for the actual selected estimator

The count consistency and all recovery rates are derived from the original
source conditions. Errors remain those of the actual selected estimator on
the wrong-count event. Entry-tail events are measurable.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix
namespace PoetFormal.FixedFactorSource
noncomputable section

local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi
local instance {p T : ℕ} : MeasurableSub₂ (Matrix (Fin p) (Fin T) ℝ) :=
  inferInstanceAs (MeasurableSub₂ (Fin p → Fin T → ℝ))

section Definition
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}

def selectedCommonError (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) : Matrix (Fin p) (Fin T) ℝ :=
  G.residuals ω - selectedPcaResidual (G.observed ω) hM g

theorem selectedCommonError_eq_reconstruction (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) :
    G.selectedCommonError hM g ω =
      selectedPcaLoadings (G.observed ω) hM g * (selectedPcaFactors (G.observed ω) hM g)ᵀ -
        G.B * (G.factors ω)ᵀ := by
  unfold selectedCommonError selectedPcaResidual observed
  abel

theorem selectedCommonError_eq (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) (hc : G.selectedCount hM g ω = K) :
    G.selectedCommonError hM g ω = G.commonError ω := by
  unfold selectedCommonError
  rw [selectedPcaResidual_eq_of_count (G.observed ω) hM g G.hKT hc]
  rfl

theorem selectedCommonError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) : Measurable (G.selectedCommonError hM g) :=
  G.residuals_measurable.sub
    ((selectedPcaResidual_measurable hM G.hT g).comp G.observed_measurable)

theorem selected_common_tail_event_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g x : ℝ) :
    MeasurableSet {ω | ∃ i t, x < |G.selectedCommonError hM g ω i t|} := by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro t
  exact measurableSet_lt measurable_const
    (((G.selectedCommonError_measurable hM g).eval (a := i)).eval (a := t)).norm

end Definition

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

/-- Original Corollary 3.1, using the actual IC1/IC2-selected factors and loadings. -/
theorem selected_common_entries_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    UniformEntryBigO μ (fun n => (G n).selectedCommonError (hM n) (g n))
      (fun n => commonComponentRate (p n) (T n) S.rf) := by
  exact uniformEntryBigO_transfer μ
    (fun n => {ω | (G n).selectedCount (hM n) (g n) ω ≠ K})
    (fun n => (G n).commonError) _ _
    (fun n ω hω => (G n).selectedCommonError_eq (hM n) (g n) ω (not_ne_iff.mp hω))
    (selection_original_IC_consistency μ G hM hKM hp hT hgrowth hTp hc hpop g hg)
    (common_entries_isBigO μ G hp hT hgrowth)

/-- C.11: the maximum actual residual error vanishes in probability. -/
theorem selected_residual_entries_tendsto_zero
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {ω | ∃ i t,
      ε < |((G n).residuals ω - selectedPcaResidual ((G n).observed ω) (hM n) (g n)) i t|})
      atTop (𝓝 0) :=
  uniformEntryBigO_tendsto_zero μ (fun n => (G n).selectedCommonError (hM n) (g n)) _
    (selected_common_entries_isBigO μ G hM hKM hp hT hgrowth hTp hc hpop g hg)
    (commonComponentRate_tendsto_zero S.hru S.hrf S.hr hp hT hgrowth hTp) hε

/-- Both requirements of source equation C.11, for the same actual residual. -/
theorem selected_residual_C11
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (μ n).real {ω | ∃ i, C * loadingRate (p n) (T n) ^ 2 <
        (G n).selectedResidualRowError (hM n) (g n) ω i} ≤ δ) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n).real {ω | ∃ i t,
      ε < |((G n).residuals ω - selectedPcaResidual ((G n).observed ω) (hM n) (g n)) i t|})
        atTop (𝓝 0)) :=
  ⟨selected_residual_rows_mean_square_isBigO μ G hM hKM hp hT hgrowth hTp hc hpop g hg,
    fun _ hε => selected_residual_entries_tendsto_zero μ G hM hKM hp hT hgrowth hTp hc hpop g hg hε⟩

end
end PoetFormal.FixedFactorSource
