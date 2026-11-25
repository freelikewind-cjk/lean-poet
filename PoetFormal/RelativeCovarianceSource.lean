import PoetFormal.RelativeCovarianceBounds
import PoetFormal.POETFullEntry

/-! # The actual selected POET estimator in the population-relative norm -/
open MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

def relativeCovarianceRadius (p : ℕ) (κ l a r : ℝ) : ℝ :=
  (1 + 1 / κ) ^ 2 * r + (1 + 1 / κ) ^ 2 * Real.sqrt p * l ^ 2 +
    4 * (1 + 1 / κ) * l + a / Real.sqrt p

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K M : ℕ} {S : FactorSourceParameters}

def selectedRelativeCovarianceError (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) : ℝ :=
  relativeFrobenius (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u)
    (G.selectedPOETCovarianceError hM g C s ω)

omit [IsProbabilityMeasure μ] in
theorem selectedRelativeCovarianceError_nonneg (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) :
    0 ≤ G.selectedRelativeCovarianceError hM g C s ω := relativeFrobenius_nonneg _ _

omit [IsProbabilityMeasure μ] in
theorem selectedRelativeCovarianceError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    Measurable (G.selectedRelativeCovarianceError hM g C s) := by
  have hm := G.selectedPOETCovarianceError_measurable hM g C s hs
  have he i j : Measurable fun ω => G.selectedPOETCovarianceError hM g C s ω i j :=
    (hm.eval (a := i)).eval (a := j)
  unfold selectedRelativeCovarianceError relativeFrobenius matrixFrobenius matrixEntrySquareSum
  simp only [Matrix.mul_apply]
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem selectedPOETCovariance_eq_fixed_loading_on_count (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω)
    (hc : G.selectedCount hM g ω = K) :
    G.selectedPOETCovariance hM g C s ω =
      pcaLoadings (G.observed ω) G.hKT * (pcaLoadings (G.observed ω) G.hKT)ᵀ +
        G.selectedThresholdedResidualCovariance hM g C s ω := by
  unfold selectedPOETCovariance
  rw [selectedPcaResidual_eq_of_count (G.observed ω) hM g G.hKT hc]
  have h := pcaResidual_covariance (G.observed ω) G.hKT G.hT
  change residualSampleCovariance (pcaResidual (G.observed ω) G.hKT) =
    residualSampleCovariance (G.observed ω) - pcaLoadings (G.observed ω) G.hKT *
      (pcaLoadings (G.observed ω) G.hKT)ᵀ at h
  rw [h,sub_sub_cancel]

omit [IsProbabilityMeasure μ] in
theorem selected_relative_covariance_on_events (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) {κ l a r : ℝ}
    (hκ : 0 < κ) (hcoerce : Coercive (processPopulationSecondMoment μ G.Z G.u) κ)
    (hl : 0 ≤ l) (ha1 : a ≤ 1) (ω : Ω)
    (hc : G.selectedCount hM g ω = K)
    (hload : G.loadingMaxError ω ≤ l) (halign : G.alignmentError ω ≤ a)
    (hres : G.selectedResidualOperatorError hM g C s ω ≤ r) :
    G.selectedRelativeCovarianceError hM g C s ω ≤ relativeCovarianceRadius p κ l a r := by
  let N := processPopulationSecondMoment μ G.Z G.u
  let R := pcaAlignmentTranspose G.B (G.factors ω) (G.residuals ω) G.hKT
  have hN : N.IsHermitian := processPopulationSecondMoment_isHermitian μ G.Z G.u
  have hA := (signalGram_isHermitian G.B).add hN
  have hAc := coercive_signal_add G.B N hcoerce
  have hAp := posDef_of_coercive hA hκ hAc
  have hL i : ‖WithLp.toLp 2 ((pcaLoadings (G.observed ω) G.hKT - G.B * R) i)‖ ≤ l := by
    change ‖WithLp.toLp 2 (G.loadingError ω i)‖ ≤ l
    exact (Finset.le_sup' (fun j => ‖WithLp.toLp 2 (G.loadingError ω j)‖) (Finset.mem_univ i)).trans hload
  have hR : matrixFrobenius (R * Rᵀ - 1) ≤ a := by
    rw [← gram_identity_defects_equal]
    exact halign
  have h := full_covariance_relative_row_bound G.B (pcaLoadings (G.observed ω) G.hKT) R N
    (G.selectedThresholdedResidualCovariance hM g C s ω) G.hp (posDef_of_coercive hN hκ hcoerce).posSemidef
    hAp (by positivity : 0 ≤ 1 + 1 / κ) hl
    (covarianceWhitener_norm_le_coercive_constant _ hA hκ hAc) hL hR ha1 hres
  unfold selectedRelativeCovarianceError selectedPOETCovarianceError
  rw [G.selectedPOETCovariance_eq_fixed_loading_on_count hM g C s ω hc]
  exact h

theorem selected_relative_covariance_tail (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) {κ l a r : ℝ}
    (hκ : 0 < κ) (hcoerce : Coercive (processPopulationSecondMoment μ G.Z G.u) κ)
    (hl : 0 ≤ l) (ha1 : a ≤ 1) :
    μ.real {ω | relativeCovarianceRadius p κ l a r < |G.selectedRelativeCovarianceError hM g C s ω|} ≤
      ((μ.real {ω | G.selectedCount hM g ω ≠ K} + μ.real {ω | l < |G.loadingMaxError ω|}) +
        μ.real {ω | a < |G.alignmentError ω|}) +
          μ.real {ω | r < |G.selectedResidualOperatorError hM g C s ω|} := by
  let A := {ω | G.selectedCount hM g ω ≠ K}
  let B := {ω | l < |G.loadingMaxError ω|}
  let D := {ω | a < |G.alignmentError ω|}
  let F := {ω | r < |G.selectedResidualOperatorError hM g C s ω|}
  have hsub : {ω | relativeCovarianceRadius p κ l a r < |G.selectedRelativeCovarianceError hM g C s ω|} ⊆
      ((A ∪ B) ∪ D) ∪ F := by
    intro ω hω
    by_contra hbad
    simp only [A,B,D,F,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at hbad
    have h := G.selected_relative_covariance_on_events hM g C s hκ hcoerce hl ha1 ω hbad.1.1.1
      ((le_abs_self _).trans hbad.1.1.2) ((le_abs_self _).trans hbad.1.2) ((le_abs_self _).trans hbad.2)
    have hω' : relativeCovarianceRadius p κ l a r < G.selectedRelativeCovarianceError hM g C s ω := by
      simpa only [Set.mem_ofPred_eq, abs_of_nonneg (G.selectedRelativeCovarianceError_nonneg hM g C s ω)] using hω
    exact (not_lt_of_ge h) hω'
  exact (measureReal_mono (μ := μ) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))

end FixedFactorSource
end
end PoetFormal
