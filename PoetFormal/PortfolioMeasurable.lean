import PoetFormal.POETPortfolio
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! The actual portfolio, its variance, and the positive definite event are
measurable whenever the chosen threshold rule is jointly measurable. -/

open MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace

namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
local instance : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) := MeasurableSpace.pi
local instance : BorelSpace (Matrix (Fin p) (Fin p) ℝ) :=
  inferInstanceAs (BorelSpace (Fin p → Fin p → ℝ))

theorem matrixOperator_apply_measurable {A : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hA : Measurable A) {x : Ω → EuclideanSpace ℝ (Fin p)} (hx : Measurable x) :
    Measurable (fun ω => matrixOperator (A ω) (x ω)) := by
  have hf : Measurable fun ω => (x ω).ofLp :=
    (WithLp.measurable_ofLp 2 (Fin p → ℝ)).comp hx
  have hy : Measurable fun ω => A ω *ᵥ (x ω).ofLp := by
    apply Measurable.of_eval
    intro i
    unfold Matrix.mulVec dotProduct
    exact Finset.measurable_sum _ fun j _ =>
      ((hA.eval (a := i)).eval (a := j)).mul (hf.eval (a := j))
  exact (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hy

theorem minimumVariance_measurable {A : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun ω => minimumVariance (A ω) b) :=
  (matrixOperator_apply_measurable (real_matrix_inverse_measurable.comp hA)
    (measurable_const (a := b))).const_inner.inv

theorem fundedWeights_measurable {A : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hA : Measurable A) : Measurable (fun ω => fundedWeights (A ω)) := by
  let b := normalizedBudget p
  have hz := matrixOperator_apply_measurable (real_matrix_inverse_measurable.comp hA)
    (measurable_const (a := b))
  have hd : Measurable (fun ω => budgetPrecision (A ω) b) := hz.const_inner
  have hw : Measurable (fun ω => minimumVarianceWeights (A ω) b) :=
    ((minimumVariance_measurable hA b).smul hz).ite
      (measurableSet_lt measurable_const hd) measurable_const
  exact (measurable_const (a := (Real.sqrt (p : ℝ))⁻¹)).smul hw

theorem fundedPortfolio_regret_measurable (Sigma : Matrix (Fin p) (Fin p) ℝ)
    {A : Ω → Matrix (Fin p) (Fin p) ℝ} (hA : Measurable A) :
    Measurable (fun ω => quadraticRisk Sigma (fundedWeights (A ω)) -
      quadraticRisk Sigma (fundedWeights Sigma)) :=
  ((continuous_quadraticRisk Sigma).measurable.comp (fundedWeights_measurable hA)).sub_const _

theorem posDef_event_measurable_of_hermitian {A : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian) :
    MeasurableSet {ω | (A ω).PosDef} := by
  have hC : IsClosed {M : Matrix (Fin p) (Fin p) ℝ | ∀ x : Fin p → ℝ, 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    rw [show {M : Matrix (Fin p) (Fin p) ℝ | ∀ x : Fin p → ℝ, 0 ≤ star x ⬝ᵥ (M *ᵥ x)} =
        ⋂ x : Fin p → ℝ, {M | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} by ext M; simp]
    apply isClosed_iInter
    intro x
    apply isClosed_le continuous_const
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hPSD : MeasurableSet {ω | (A ω).PosSemidef} := by
    have he : {ω | (A ω).PosSemidef} =
        A ⁻¹' {M | ∀ x : Fin p → ℝ, 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
      ext ω
      change (A ω).PosSemidef ↔ ∀ x : Fin p → ℝ, 0 ≤ star x ⬝ᵥ (A ω *ᵥ x)
      exact ⟨fun h => h.dotProduct_mulVec_nonneg,
        Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hH ω)⟩
    rw [he]
    exact hA hC.measurableSet
  have hDet : MeasurableSet {ω | (A ω).det ≠ 0} :=
    (measurableSet_eq_fun (continuous_id.matrix_det.measurable.comp hA) measurable_const).compl
  have he : {ω | (A ω).PosDef} = {ω | (A ω).PosSemidef} ∩ {ω | (A ω).det ≠ 0} := by
    ext ω
    constructor
    · intro h
      exact ⟨h.posSemidef, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)⟩
    · rintro ⟨hPSD', hDet'⟩
      exact hPSD'.posDef_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDet'))
  rw [he]
  exact hPSD.inter hDet

namespace FixedFactorSource
variable {E : Type*} [MeasurableSpace E] {μ : Measure Ω}
  {T K M : ℕ} {S : FactorSourceParameters}

theorem selected_portfolio_outputs_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    Measurable (fun ω => minimumVariance (G.selectedPOETCovariance hM g C s ω) (normalizedBudget p)) ∧
    Measurable (fun ω => fundedWeights (G.selectedPOETCovariance hM g C s ω)) ∧
    Measurable (fun ω => quadraticRisk G.portfolioPopulationCovariance
      (fundedWeights (G.selectedPOETCovariance hM g C s ω)) -
      quadraticRisk G.portfolioPopulationCovariance (fundedWeights G.portfolioPopulationCovariance)) ∧
    MeasurableSet {ω | ¬ (G.selectedPOETCovariance hM g C s ω).PosDef} := by
  have hA := G.selectedPOETCovariance_measurable hM g C s hs
  refine ⟨minimumVariance_measurable hA _, fundedWeights_measurable hA,
    fundedPortfolio_regret_measurable _ hA, ?_⟩
  have hH (ω : Ω) : (G.selectedPOETCovariance hM g C s ω).IsHermitian := by
    rw [G.selectedPOETCovariance_eq_loading_gram]
    exact (signalGram_isHermitian _).add (G.selected_thresholded_residual_isHermitian hM g C s ω)
  exact (posDef_event_measurable_of_hermitian hA hH).compl

end FixedFactorSource

end
end PoetFormal
