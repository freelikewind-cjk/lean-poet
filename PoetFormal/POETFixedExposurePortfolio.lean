import PoetFormal.FixedExposurePortfolio
import PoetFormal.POETPortfolio

/-! # Uniform relative-regret guarantees for the data-selected POET residual -/

open MeasureTheory Filter Asymptotics
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.FixedFactorSource
noncomputable section

section Finite
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
  {p T K M : ℕ} {S : FactorSourceParameters}

/-- The same bound applies to every convex feasible set with fixed population
factor exposure and every pair of exact minimizers. -/
def SelectedFixedExposureGuarantee (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) (bound : ℝ) : Prop :=
  ∀ (F : Set (EuclideanSpace ℝ (Fin p))), Convex ℝ F →
    ∀ target : Fin K → ℝ, (∀ w ∈ F, G.Bᵀ *ᵥ w.ofLp = target) →
    ∀ x ∈ F, (∀ w ∈ F, quadraticRisk G.portfolioPopulationCovariance x ≤
      quadraticRisk G.portfolioPopulationCovariance w) →
    ∀ y ∈ F, (∀ w ∈ F, quadraticRisk (G.selectedThresholdedResidualCovariance hM g C s ω) y ≤
      quadraticRisk (G.selectedThresholdedResidualCovariance hM g C s ω) w) →
    0 ≤ quadraticRisk G.portfolioPopulationCovariance y -
      quadraticRisk G.portfolioPopulationCovariance x ∧
    quadraticRisk G.portfolioPopulationCovariance y -
      quadraticRisk G.portfolioPopulationCovariance x ≤
        bound * quadraticRisk G.portfolioPopulationCovariance x

theorem selected_fixedExposure_guarantee (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) {κ ε : ℝ}
    (hκ : 0 < κ) (hNc : Coercive (processPopulationSecondMoment μ G.Z G.u) κ)
    (herr : G.selectedResidualOperatorError hM g C s ω ≤ ε) (hsmall : ε < κ) :
    G.SelectedFixedExposureGuarantee hM g C s ω (ε ^ 2 / (κ ^ 2 - ε ^ 2)) := by
  intro F hF target ht x hx htrue y hy hfit
  exact fixedExposure_relative_regret G.B
    (processPopulationSecondMoment_isHermitian μ G.Z G.u)
    (G.selected_thresholded_residual_isHermitian hM g C s ω) hκ hNc herr hsmall hF target ht
    hx hy htrue hfit

end Finite

section Source
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

/-- A probability rate uniform over the constrained optimization problems in
each experiment. It does not require a measurable selection of an optimizer. -/
def SelectedFixedExposureRates
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (g : ℕ → ℝ) (C : ℝ) (s : ℝ → ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
    (μ n).real {ω | ¬ (G n).SelectedFixedExposureGuarantee (hM n) (g n) C s ω
      (A * r n ^ 2)} ≤ δ

theorem selected_fixedExposure_rates_from_residual
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (g : ℕ → ℝ) (C : ℝ) (s : ℝ → ℝ → ℝ)
    {κ : ℝ} (hκ : 0 < κ)
    (hNc : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hres : IsBigOInProbability μ (fun n => (G n).selectedResidualOperatorError (hM n) (g n) C s) r) :
    SelectedFixedExposureRates μ G hM g C s r := by
  intro δ hδ
  obtain ⟨H, hH, htail⟩ := hres δ hδ
  have hHr := hr.const_mul H
  rw [mul_zero] at hHr
  refine ⟨2 * H ^ 2 / κ ^ 2, by positivity, ?_⟩
  filter_upwards [htail, hHr.eventually_le_const (half_pos hκ)] with n hn hsmall
  apply (measureReal_mono (μ := μ n) (s₂ :=
    {ω | H * r n < |(G n).selectedResidualOperatorError (hM n) (g n) C s ω|}) ?_).trans hn
  intro ω hω
  by_contra! hbad
  let ε := H * r n
  have herr : (G n).selectedResidualOperatorError (hM n) (g n) C s ω ≤ ε :=
    (le_abs_self _).trans (le_of_not_gt hbad)
  have he0 : 0 ≤ ε := (norm_nonneg _).trans herr
  have heκ : ε < κ := hsmall.trans_lt (half_lt_self hκ)
  have hguarantee := (G n).selected_fixedExposure_guarantee (hM n) (g n) C s ω hκ
    (hNc n) herr heκ
  have hdenom : κ ^ 2 / 2 ≤ κ ^ 2 - ε ^ 2 := by
    nlinarith only [pow_le_pow_left₀ he0 hsmall 2, sq_nonneg κ]
  have hhalf : 0 < κ ^ 2 / 2 := by positivity
  have hinv := (inv_le_inv₀ (hhalf.trans_le hdenom) hhalf).mpr hdenom
  have hcoef : ε ^ 2 / (κ ^ 2 - ε ^ 2) ≤ 2 * H ^ 2 / κ ^ 2 * r n ^ 2 := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ ε ^ 2 * (κ ^ 2 / 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (sq_nonneg ε)
      _ = _ := by dsimp [ε]; rw [inv_div]; ring
  apply hω
  intro F hF target ht x hx htrue y hy hfit
  obtain ⟨h0, hE⟩ := hguarantee F hF target ht x hx htrue y hy hfit
  have hrisk : 0 ≤ quadraticRisk (G n).portfolioPopulationCovariance x :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans ((G n).portfolioPopulationCovariance_coercive (hNc n) x)
  exact ⟨h0, hE.trans (mul_le_mul_of_nonneg_right hcoef hrisk)⟩

theorem selected_POET_fixedExposure_exact_sparse
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (k : ℕ → ℕ)
    (hk : ∀ n i, (Finset.univ.filter fun j =>
      processPopulationSecondMoment (μ n) (G n).Z (G n).u i j ≠ 0).card ≤ k n)
    {κ : ℝ} (hκ : 0 < κ)
    (hNc : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (hrate : Tendsto (fun n => (k n : ℝ) * loadingRate (p n) (T n)) atTop (𝓝 0))
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      SelectedFixedExposureRates μ G hM g C s (fun n => (k n : ℝ) * loadingRate (p n) (T n)) := by
  obtain ⟨C₀, hC₀, hres⟩ := selected_residual_covariance_isBigO_exact_sparse μ G hM hKM hp hT
    hgrowth hTp hc hv hpop hvar g hg k hk hs
  exact ⟨C₀, hC₀, fun C hC =>
    selected_fixedExposure_rates_from_residual μ G hM g C s hκ hNc _ hrate (hres C hC)⟩

theorem selected_POET_fixedExposure_approximate_sparse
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
    {κ : ℝ} (hκ : 0 < κ)
    (hNc : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (hrate : Tendsto (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) atTop (𝓝 0))
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      SelectedFixedExposureRates μ G hM g C s (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) := by
  obtain ⟨C₀, hC₀, hres⟩ := selected_residual_covariance_isBigO_approximate_sparse μ G hM hKM hp hT
    hgrowth hTp hc hv hq0 hq1 hpop hvar g hg m hm0 hm hs
  exact ⟨C₀, hC₀, fun C hC =>
    selected_fixedExposure_rates_from_residual μ G hM g C s hκ hNc _ hrate (hres C hC)⟩

end Source
end
end PoetFormal.FixedFactorSource
