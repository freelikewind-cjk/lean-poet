import PoetFormal.PortfolioAsymptotic
import PoetFormal.POETTheorem32

/-! # Portfolio consequences of the actual data-selected POET precision rate -/

open MeasureTheory Filter Asymptotics
open scoped Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal.FixedFactorSource
noncomputable section

section Finite
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
  {p T K : ℕ} {S : FactorSourceParameters}

def portfolioPopulationCovariance (G : FixedFactorSource Ω E μ p T K S) :
    Matrix (Fin p) (Fin p) ℝ :=
  G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u

theorem portfolioPopulationCovariance_isHermitian (G : FixedFactorSource Ω E μ p T K S) :
    G.portfolioPopulationCovariance.IsHermitian :=
  (signalGram_isHermitian G.B).add (processPopulationSecondMoment_isHermitian μ G.Z G.u)

theorem portfolioPopulationCovariance_coercive (G : FixedFactorSource Ω E μ p T K S)
    {κ : ℝ} (hc : Coercive (processPopulationSecondMoment μ G.Z G.u) κ) :
    Coercive G.portfolioPopulationCovariance κ :=
  coercive_signal_add G.B _ hc

theorem portfolioPopulationCovariance_norm (G : FixedFactorSource Ω E μ p T K S) :
    ‖G.portfolioPopulationCovariance‖ ≤ ((S.precisionLoadingScale K) ^ 2 + S.N) * (p : ℝ) := by
  have ht : ‖G.Bᵀ‖ = ‖G.B‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose G.B
  have hprod : ‖G.B * G.Bᵀ‖ ≤ (S.precisionLoadingScale K) ^ 2 * (p : ℝ) := by
    calc
      _ ≤ ‖G.B‖ * ‖G.Bᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖G.B‖ ^ 2 := by rw [ht, pow_two]
      _ ≤ (S.precisionLoadingScale K * Real.sqrt (p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) G.population_loading_opNorm_bound 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast G.hp
  have hN := G.population_noise_opNorm_bound
  unfold portfolioPopulationCovariance
  apply (norm_add_le _ _).trans
  calc
    _ ≤ (S.precisionLoadingScale K) ^ 2 * (p : ℝ) + S.N := add_le_add hprod hN
    _ ≤ (S.precisionLoadingScale K) ^ 2 * (p : ℝ) + S.N * (p : ℝ) := by
      exact add_le_add_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp1 S.hN) _
    _ = _ := by ring

/-- A bounded normalized portfolio that cancels the population factor is a
concrete sufficient condition for a stable precision denominator. -/
theorem portfolio_budget_lower_of_neutral (G : FixedFactorSource Ω E μ p T K S)
    {κ M : ℝ} (hκ : 0 < κ) (hNc : Coercive (processPopulationSecondMoment μ G.Z G.u) κ)
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin p))
    (hx : ⟪normalizedBudget p, x⟫ = 1) (horth : G.Bᵀ *ᵥ x.ofLp = 0)
    (hbound : S.N * ‖x‖ ^ 2 ≤ M) :
    M⁻¹ ≤ budgetPrecision G.portfolioPopulationCovariance (normalizedBudget p) := by
  let b := normalizedBudget p
  have hb : b ≠ 0 := by
    intro hz
    have hn := normalizedBudget_norm G.hp
    change ‖b‖ = 1 at hn
    rw [hz, norm_zero] at hn
    norm_num at hn
  have hH := G.portfolioPopulationCovariance_isHermitian
  have hC := G.portfolioPopulationCovariance_coercive hNc
  have hd := budgetPrecision_pos hH hκ hC hb
  have hR : quadraticRisk G.portfolioPopulationCovariance x ≤ M := by
    have hzero : matrixOperator (G.B * G.Bᵀ) x = 0 := by
      apply WithLp.ofLp_injective
      change (G.B * G.Bᵀ) *ᵥ x.ofLp = 0
      rw [← Matrix.mulVec_mulVec, horth, Matrix.mulVec_zero]
    unfold quadraticRisk portfolioPopulationCovariance
    have hop : matrixOperator (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u) x =
        matrixOperator (processPopulationSecondMoment μ G.Z G.u) x := by
      have he : matrixOperator (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u) x =
          matrixOperator (G.B * G.Bᵀ) x +
            matrixOperator (processPopulationSecondMoment μ G.Z G.u) x := by
        simp only [matrixOperator, map_add, add_apply]
      rw [he, hzero, zero_add]
    rw [hop]
    exact (real_inner_le_norm _ _).trans (by
      calc
        _ ≤ ‖x‖ * (S.N * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            ((matrixOperator_apply_le _ _).trans
              (mul_le_mul_of_nonneg_right G.population_noise_opNorm_bound (norm_nonneg _)))
            (norm_nonneg _)
        _ = S.N * ‖x‖ ^ 2 := by ring
        _ ≤ _ := hbound)
  have ho := minimumVariance_unique hH hκ hC hb hx
  have hmin : (budgetPrecision G.portfolioPopulationCovariance b)⁻¹ ≤ M := by
    have h0 : 0 ≤ κ * ‖x - minimumVarianceWeights G.portfolioPopulationCovariance b‖ ^ 2 :=
      mul_nonneg hκ.le (sq_nonneg _)
    change κ * ‖x - minimumVarianceWeights G.portfolioPopulationCovariance b‖ ^ 2 ≤
      quadraticRisk G.portfolioPopulationCovariance x -
        (budgetPrecision G.portfolioPopulationCovariance b)⁻¹ at ho
    linarith
  have hinv := (inv_le_inv₀ hM (inv_pos.mpr hd)).mpr hmin
  rwa [inv_inv] at hinv

end Finite

section Source
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_portfolio_posDef_probability
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (g : ℕ → ℝ) (C : ℝ) (s : ℝ → ℝ → ℝ)
    {κ : ℝ} (hκ : 0 < κ)
    (hNc : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hres : IsBigOInProbability μ (fun n => (G n).selectedResidualOperatorError (hM n) (g n) C s) r) :
    Tendsto (fun n => (μ n).real {ω | ¬ ((G n).selectedPOETCovariance (hM n) (g n) C s ω).PosDef})
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro δ hδ
    obtain ⟨H,hH,ht⟩ := hres (δ / 2) (by positivity)
    have hs := hr.const_mul H
    simp only [mul_zero] at hs
    filter_upwards [ht, hs.eventually_le_const (half_pos hκ)] with n hn hsmall
    have htail : (μ n).real {ω | ¬ ((G n).selectedPOETCovariance (hM n) (g n) C s ω).PosDef} ≤ δ / 2 := by
      refine (measureReal_mono (μ := μ n) (s₂ :=
        {ω | H * r n < |(G n).selectedResidualOperatorError (hM n) (g n) C s ω|}) ?_).trans hn
      intro ω hω
      by_contra he
      have herr : (G n).selectedResidualOperatorError (hM n) (g n) C s ω ≤ κ / 2 := by
        have hle := le_of_not_gt (show ¬ H * r n <
          |(G n).selectedResidualOperatorError (hM n) (g n) C s ω| from he)
        exact (le_abs_self _).trans (hle.trans hsmall)
      let L := selectedPcaLoadings ((G n).observed ω) (hM n) (g n)
      let V := (G n).selectedThresholdedResidualCovariance (hM n) (g n) C s ω
      have hc : Coercive V (κ / 2) := by
        have hh := coercive_perturbation (hNc n) herr
        simpa only [show κ - κ / 2 = κ / 2 by ring] using hh
      have hh := (signalGram_isHermitian L).add
        ((G n).selected_thresholded_residual_isHermitian (hM n) (g n) C s ω)
      exact hω (by
        rw [(G n).selectedPOETCovariance_eq_loading_gram]
        exact posDef_of_coercive hh (half_pos hκ) (coercive_signal_add L V hc))
    linarith

def SelectedPortfolioRates
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (g : ℕ → ℝ) (C : ℝ) (s : ℝ → ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  IsBigOInProbability μ (fun n ω =>
    minimumVariance ((G n).selectedPOETCovariance (hM n) (g n) C s ω) (normalizedBudget (p n)) -
      minimumVariance (G n).portfolioPopulationCovariance (normalizedBudget (p n))) r ∧
  IsBigOInProbability μ (fun n ω =>
    ‖fundedWeights ((G n).selectedPOETCovariance (hM n) (g n) C s ω) -
      fundedWeights (G n).portfolioPopulationCovariance‖)
    (fun n => r n / Real.sqrt (p n : ℝ)) ∧
  IsBigOInProbability μ (fun n ω =>
    quadraticRisk (G n).portfolioPopulationCovariance
      (fundedWeights ((G n).selectedPOETCovariance (hM n) (g n) C s ω)) -
    quadraticRisk (G n).portfolioPopulationCovariance (fundedWeights (G n).portfolioPopulationCovariance))
    (fun n => r n ^ 2)

theorem selected_portfolio_rates_from_POET_precision
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (g : ℕ → ℝ) (C : ℝ) (s : ℝ → ℝ → ℝ)
    {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η)
    (hNc : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    (hd : ∀ n, η ≤ budgetPrecision (G n).portfolioPopulationCovariance (normalizedBudget (p n)))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hr0 : ∀ n, 0 ≤ r n)
    (hprec : IsBigOInProbability μ (fun n => (G n).selectedPOETInverseError (hM n) (g n) C s) r) :
    SelectedPortfolioRates μ G hM g C s r := by
  have hN := S.hN
  refine minimumVariance_rates_from_precision μ (fun n => (G n).portfolioPopulationCovariance)
    (fun n => (G n).selectedPOETCovariance (hM n) (g n) C s) (fun n => (G n).hp)
    (fun n => (G n).portfolioPopulationCovariance_isHermitian) hκ hη
    (by positivity : 0 ≤ 1 / κ)
    (by positivity : 0 ≤ (S.precisionLoadingScale K) ^ 2 + S.N)
    (fun n => (G n).portfolioPopulationCovariance_coercive (hNc n)) hd
    (fun n => inverse_opNorm_le_of_coercive (G n).portfolioPopulationCovariance_isHermitian hκ
      ((G n).portfolioPopulationCovariance_coercive (hNc n)))
    (fun n => (G n).portfolioPopulationCovariance_norm) r hr hr0 hprec


theorem selected_POET_portfolio_approximate_sparse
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
    {η : ℝ} (hη : 0 < η)
    (hd : ∀ n, η ≤ budgetPrecision (G n).portfolioPopulationCovariance (normalizedBudget (p n)))
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Tendsto (fun n => (μ n).real {ω | ¬ ((G n).selectedPOETCovariance (hM n) (g n) C s ω).PosDef})
        atTop (𝓝 0) ∧
      SelectedPortfolioRates μ G hM g C s (fun n => m n * loadingRate (p n) (T n) ^ (1 - q)) := by
  obtain ⟨A, hA, hprecision⟩ := selected_POET_precision_approximate_sparse μ G hM hKM hp hT
    hgrowth hTp hc hv hq0 hq1 hpop hvar g hg m hm0 hm hκ hNc hrate hs
  obtain ⟨B, hB, hresidual⟩ := selected_residual_covariance_isBigO_approximate_sparse μ G hM hKM hp hT
    hgrowth hTp hc hv hq0 hq1 hpop hvar g hg m hm0 hm hs
  refine ⟨max A B, hA.trans_le (le_max_left _ _), fun C hC => ⟨?_, ?_⟩⟩
  · exact selected_portfolio_posDef_probability μ G hM g C s hκ hNc _ hrate
      (hresidual C ((le_max_right _ _).trans hC))
  · exact selected_portfolio_rates_from_POET_precision μ G hM g C s hκ hη hNc hd _ hrate
      (fun n => mul_nonneg (hm0 n) (Real.rpow_nonneg (loadingRate_nonneg _ _) _)) (hprecision C ((le_max_left _ _).trans hC)).2.1


theorem selected_POET_portfolio_exact_sparse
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
    {η : ℝ} (hη : 0 < η)
    (hd : ∀ n, η ≤ budgetPrecision (G n).portfolioPopulationCovariance (normalizedBudget (p n)))
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Tendsto (fun n => (μ n).real {ω | ¬ ((G n).selectedPOETCovariance (hM n) (g n) C s ω).PosDef})
        atTop (𝓝 0) ∧
      SelectedPortfolioRates μ G hM g C s (fun n => (k n : ℝ) * loadingRate (p n) (T n)) := by
  obtain ⟨A, hA, hprecision⟩ := selected_POET_precision_exact_sparse μ G hM hKM hp hT
    hgrowth hTp hc hv hpop hvar g hg k hk hκ hNc hrate hs
  obtain ⟨B, hB, hresidual⟩ := selected_residual_covariance_isBigO_exact_sparse μ G hM hKM hp hT
    hgrowth hTp hc hv hpop hvar g hg k hk hs
  refine ⟨max A B, hA.trans_le (le_max_left _ _), fun C hC => ⟨?_, ?_⟩⟩
  · exact selected_portfolio_posDef_probability μ G hM g C s hκ hNc _ hrate
      (hresidual C ((le_max_right _ _).trans hC))
  · exact selected_portfolio_rates_from_POET_precision μ G hM g C s hκ hη hNc hd _ hrate
      (fun n => mul_nonneg (Nat.cast_nonneg _) (loadingRate_nonneg _ _)) (hprecision C ((le_max_left _ _).trans hC)).2.1

end Source
end
end PoetFormal.FixedFactorSource
