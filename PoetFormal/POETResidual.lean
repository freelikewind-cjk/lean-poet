import PoetFormal.SelectedFixedThreshold
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # POET residual covariance operator rate, 0 < q < 1

The actual random-dimensional estimator retains the diagonal and uses one
fixed adaptive threshold multiplier. The q=0 and inverse endpoints, and the
full source-model/novelty audits, are separate remaining obligations.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal.FixedFactorSource
noncomputable section
local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi

def selectedResidualOperatorError
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}
    (G : FixedFactorSource Ω E μ p T K S) (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) : ℝ :=
  ‖G.selectedThresholdedResidualCovariance hM g C s ω - processPopulationSecondMoment μ G.Z G.u‖

theorem selectedResidualOperatorError_measurable
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}
    (G : FixedFactorSource Ω E μ p T K S) (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    Measurable (G.selectedResidualOperatorError hM g C s) := by
  let : BorelSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (BorelSpace (Fin p → Fin p → ℝ))
  have hm : Measurable (fun ω => G.selectedThresholdedResidualCovariance hM g C s ω -
      processPopulationSecondMoment μ G.Z G.u) :=
    .of_eval fun i => .of_eval fun j =>
      ((((G.selectedThresholdedResidualCovariance_measurable hM g C s hs).eval (a := i)).eval (a := j))).sub_const _
  exact hm.norm

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_residual_operator_fixed_confidence
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v q : ℝ} (hc : 0 < c) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (m : ℕ → ℝ) (hm0 : ∀ n, 0 ≤ m n)
    (hm : ∀ n i, ∑ j, |processPopulationSecondMoment (μ n) (G n).Z (G n).u i j| ^ q ≤ m n)
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Tendsto (fun n => (μ n).real {ω |
        (3 * (C * Real.sqrt (2 * S.residualFourth + 1)) ^ (1 - q)) *
          (m n * loadingRate (p n) (T n) ^ (1 - q)) <
          (G n).selectedResidualOperatorError (hM n) (g n) C s ω}) atTop (𝓝 0) := by
  obtain ⟨C₀,hC₀,hgood⟩ := selected_residual_threshold_events_probability μ G hM hKM hp hT hgrowth hTp
    hc hv hpop hvar g hg
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  have hCp : 0 < C := hC₀.trans_le hC
  let good (n : ℕ) : Set (Ω n) := {ω |
    (∀ i j, v / 2 ≤ (G n).selectedProductVariance (hM n) (g n) ω i j ∧
      (G n).selectedProductVariance (hM n) (g n) ω i j ≤ 2 * S.residualFourth + 1) ∧
    (∀ i j, |(G n).selectedResidualCovarianceError (hM n) (g n) ω i j| ≤
      C * Real.sqrt (v / 2) * loadingRate (p n) (T n) / 2)}
  have hmeas n : MeasurableSet (good n) := by
    have hmarg : MeasurableSet {ω | ∀ i j,
        |(G n).selectedResidualCovarianceError (hM n) (g n) ω i j| ≤
          C * Real.sqrt (v / 2) * loadingRate (p n) (T n) / 2} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_le ((((G n).selectedResidualCovarianceError_measurable (hM n) (g n)).eval
          (a := i)).eval (a := j)).norm measurable_const
    exact ((G n).selected_product_variance_band_measurable (hM n) (g n) (v / 2)
      (2 * S.residualFourth + 1)).inter hmarg
  have hcompl n : (μ n).real (good n)ᶜ = 1 - (μ n).real (good n) := by
    simpa using measureReal_compl (hmeas n) (μ := μ n)
  have hbad : Tendsto (fun n => (μ n).real (good n)ᶜ) atTop (𝓝 0) := by
    simp_rw [hcompl]
    simpa only [sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hgood C hC)
  have hw : Tendsto (fun n => loadingRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [loadingRate,add_zero] using
      (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).add (inverse_sqrt_tendsto_zero hp)
  have hsmall : ∀ᶠ n in atTop, C * Real.sqrt (2 * S.residualFourth + 1) * loadingRate (p n) (T n) ≤ c := by
    have h := hw.const_mul (C * Real.sqrt (2 * S.residualFourth + 1))
    simp only [mul_zero] at h
    exact h.eventually_le_const hc
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hbad
  filter_upwards [hsmall] with n hn
  apply measureReal_mono (μ := μ n)
  intro ω hω hωgood
  have hb := (G n).selected_thresholded_covariance_opNorm_on_events (hM n) (g n) hCp.le hs ω
    hq0 hq1 (hm0 n) hωgood.1 hωgood.2 (hpop n) hn (hm n)
  have he : 3 * ((C * Real.sqrt (2 * S.residualFourth + 1) * loadingRate (p n) (T n)) ^ (1 - q) * m n) =
      (3 * (C * Real.sqrt (2 * S.residualFourth + 1)) ^ (1 - q)) *
        (m n * loadingRate (p n) (T n) ^ (1 - q)) := by
    rw [Real.mul_rpow (mul_nonneg hCp.le (Real.sqrt_nonneg _)) (loadingRate_nonneg _ _)]
    ring
  rw [he] at hb
  exact (not_lt_of_ge hb) hω

theorem selected_residual_covariance_isBigO_approximate_sparse
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v q : ℝ} (hc : 0 < c) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (m : ℕ → ℝ) (hm0 : ∀ n, 0 ≤ m n)
    (hm : ∀ n i, ∑ j, |processPopulationSecondMoment (μ n) (G n).Z (G n).u i j| ^ q ≤ m n)
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      IsBigOInProbability μ (fun n => (G n).selectedResidualOperatorError (hM n) (g n) C s)
        (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) := by
  obtain ⟨C₀,hC₀,ht⟩ := selected_residual_operator_fixed_confidence μ G hM hKM hp hT hgrowth hTp
    hc hv hq0 hq1 hpop hvar g hg m hm0 hm hs
  refine ⟨C₀,hC₀,fun C hC δ hδ => ?_⟩
  have hCp : 0 < C := hC₀.trans_le hC
  have hJ := S.residualFourth_nonneg
  refine ⟨3 * (C * Real.sqrt (2 * S.residualFourth + 1)) ^ (1 - q),by positivity,?_⟩
  have h := (ht C hC).eventually_le_const hδ
  simpa only [selectedResidualOperatorError,abs_norm] using h

end
end PoetFormal.FixedFactorSource
