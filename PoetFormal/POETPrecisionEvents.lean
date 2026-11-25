import PoetFormal.PrecisionSourceBounds

/-! # Actual selected full precision: measurability and joint failure events -/
open MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal.FixedFactorSource
noncomputable section
local instance {p : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) := MeasurableSpace.pi
local instance {p : ℕ} : BorelSpace (Matrix (Fin p) (Fin p) ℝ) :=
  inferInstanceAs (BorelSpace (Fin p → Fin p → ℝ))

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}

def selectedPOETInverseError (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) : ℝ :=
  ‖(G.selectedPOETCovariance hM g C s ω)⁻¹ -
    (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u)⁻¹‖

theorem selectedPOETCovariance_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    Measurable (G.selectedPOETCovariance hM g C s) := by
  have he := G.selectedPOETCovarianceError_measurable hM g C s hs
  have hid : G.selectedPOETCovariance hM g C s = fun ω =>
      G.selectedPOETCovarianceError hM g C s ω + (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u) := by
    funext ω
    exact (sub_add_cancel _ _).symm
  rw [hid]
  exact .of_eval fun i => .of_eval fun j => ((he.eval (a := i)).eval (a := j)).add_const _

theorem selectedPOETInverseError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    Measurable (G.selectedPOETInverseError hM g C s) := by
  have hm := real_matrix_inverse_measurable.comp (G.selectedPOETCovariance_measurable hM g C s hs)
  have hd : Measurable fun ω => (G.selectedPOETCovariance hM g C s ω)⁻¹ -
      (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u)⁻¹ :=
    .of_eval fun i => .of_eval fun j => ((hm.eval (a := i)).eval (a := j)).sub_const _
  exact hd.norm

theorem selected_POET_singular_event_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    MeasurableSet {ω | ¬ IsUnit (G.selectedPOETCovariance hM g C s ω)} := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  exact measurableSet_eq_fun (continuous_id.matrix_det.measurable.comp
    (G.selectedPOETCovariance_measurable hM g C s hs)) measurable_const

theorem selected_full_precision_joint_tail [IsProbabilityMeasure μ]
    (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) {κ l a r : ℝ}
    (hκ : 0 < κ) (hNc : Coercive (processPopulationSecondMoment μ G.Z G.u) κ)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hrκ : r ≤ κ / 2) (hr1 : r ≤ 1) (hlarge : S.N ≤ 2 * S.d * p) :
    μ.real {ω | ¬ IsUnit (G.selectedPOETCovariance hM g C s ω) ∨
        S.precisionRadius K κ l a r < |G.selectedPOETInverseError hM g C s ω|} ≤
      (((μ.real {ω | G.selectedCount hM g ω ≠ K} + μ.real {ω | l < |G.loadingMaxError ω|}) +
        μ.real {ω | a < |G.alignmentError ω|}) +
          μ.real {ω | r < |G.selectedResidualOperatorError hM g C s ω|}) + S.spectralFailure K T := by
  let A := {ω | G.selectedCount hM g ω ≠ K}
  let B := {ω | l < |G.loadingMaxError ω|}
  let D := {ω | a < |G.alignmentError ω|}
  let F := {ω | r < |G.selectedResidualOperatorError hM g C s ω|}
  let H := {ω | ∃ k, pcaEigenvalues (G.observed ω) G.hKT k < S.d * p}
  have hsub : {ω | ¬ IsUnit (G.selectedPOETCovariance hM g C s ω) ∨
      S.precisionRadius K κ l a r < |G.selectedPOETInverseError hM g C s ω|} ⊆
        (((A ∪ B) ∪ D) ∪ F) ∪ H := by
    intro ω hω
    by_contra hbad
    simp only [A, B, D, F, H, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt, not_exists] at hbad
    have hg := G.selected_full_precision_on_events hM g C s hκ hNc hl hl1 ha ha1 hrκ hr1 ω
      hbad.1.1.1.1 ((le_abs_self _).trans hbad.1.1.1.2) ((le_abs_self _).trans hbad.1.1.2)
      ((le_abs_self _).trans hbad.1.2) hbad.2
    rcases hω with hω | hω
    · exact hω hg.1.isUnit
    · exact (not_lt_of_ge hg.2) (by simpa only [selectedPOETInverseError, abs_norm] using hω)
  apply (measureReal_mono (μ := μ) hsub).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add _ (G.selection_spectrum_tail hlarge)
  exact (measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)

end
end PoetFormal.FixedFactorSource
