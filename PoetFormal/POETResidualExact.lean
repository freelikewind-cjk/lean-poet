import PoetFormal.POETResidual

/-! # Exact sparsity endpoint for the actual POET residual estimator

The diagonal is retained. A nonzero population diagonal ensures that its
sampling error belongs to the counted row support. No use is made of 0^0.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

theorem offDiagonalThreshold_exact_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) (A Z L : Matrix ι ι ℝ)
    (i : ι) {Λ : ℝ} {k : ℕ} (hΛ : 0 ≤ Λ)
    (hL : ∀ j, 0 ≤ L i j) (hLU : ∀ j, L i j ≤ Λ)
    (he : ∀ j, |Z i j - A i j| ≤ L i j) (hd : A i i ≠ 0)
    (hk : (Finset.univ.filter fun j => A i j ≠ 0).card ≤ k) :
    ∑ j, |offDiagonalThreshold s L Z i j - A i j| ≤ 2 * (k : ℝ) * Λ := by
  classical
  let S := Finset.univ.filter fun j => A i j ≠ 0
  have hz : ∀ j ∈ Finset.univ, j ∉ S → |offDiagonalThreshold s L Z i j - A i j| = 0 := by
    intro j hj hjS
    have ha : A i j = 0 := by
      by_contra hn
      exact hjS (Finset.mem_filter.mpr ⟨hj,hn⟩)
    have hij : i ≠ j := by intro hij; subst j; exact hd ha
    have hs0 := threshold_zero_of_true_zero hs (hL j) (by simpa [ha] using he j)
    simp [offDiagonalThreshold,hij,ha,hs0]
  calc
    _ = ∑ j ∈ S, |offDiagonalThreshold s L Z i j - A i j| :=
      (Finset.sum_subset (Finset.filter_subset _ _) hz).symm
    _ ≤ ∑ _j ∈ S, 2 * Λ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · simp only [offDiagonalThreshold,Matrix.of_apply,ite_eq_left hij]
        exact (he j).trans (by linarith [hLU j])
      · simp only [offDiagonalThreshold,Matrix.of_apply,ite_eq_right hij]
        exact (threshold_error_le hs (hL j) (he j)).trans (by linarith [hLU j])
    _ = (S.card : ℝ) * (2 * Λ) := by simp
    _ ≤ (k : ℝ) * (2 * Λ) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hk
      · positivity
    _ = _ := by ring

theorem offDiagonalThreshold_exact_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) (A Z L : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hZ : ∀ i j, Z i j = Z j i)
    (hLs : ∀ i j, L i j = L j i) {Λ : ℝ} {k : ℕ} (hΛ : 0 ≤ Λ)
    (hL : ∀ i j, 0 ≤ L i j) (hLU : ∀ i j, L i j ≤ Λ)
    (he : ∀ i j, |Z i j - A i j| ≤ L i j) (hd : ∀ i, A i i ≠ 0)
    (hk : ∀ i, (Finset.univ.filter fun j => A i j ≠ 0).card ≤ k) :
    ‖offDiagonalThreshold s L Z - A‖ ≤ 2 * (k : ℝ) * Λ := by
  apply symmetric_opNorm_le_of_row_bound
  · positivity
  · intro i j
    simp only [Matrix.sub_apply,offDiagonalThreshold_symmetric s L Z hLs hZ i j,hA i j]
  · intro i
    exact offDiagonalThreshold_exact_row_bound hs A Z L i hΛ (hL i) (hLU i) (he i) (hd i) (hk i)

namespace FixedFactorSource

theorem selected_thresholded_covariance_exact_on_events
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}
    (G : FixedFactorSource Ω E μ p T K S) (hM : M ≤ T) (g : ℝ)
    {C v c : ℝ} {k : ℕ} (hC : 0 ≤ C) (hc : 0 < c)
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) (ω : Ω)
    (hvar : ∀ i j, v / 2 ≤ G.selectedProductVariance hM g ω i j ∧
      G.selectedProductVariance hM g ω i j ≤ 2 * S.residualFourth + 1)
    (herr : ∀ i j, |G.selectedResidualCovarianceError hM g ω i j| ≤
      C * Real.sqrt (v / 2) * loadingRate p T / 2)
    (hpop : ∀ i, c ≤ processPopulationSecondMoment μ G.Z G.u i i)
    (hk : ∀ i, (Finset.univ.filter fun j => processPopulationSecondMoment μ G.Z G.u i j ≠ 0).card ≤ k) :
    G.selectedResidualOperatorError hM g C s ω ≤
      (2 * (C * Real.sqrt (2 * S.residualFourth + 1))) * ((k : ℝ) * loadingRate p T) := by
  have hb := G.selected_adaptive_threshold_band hM g hC ω hvar
  have he : ∀ i j, |G.selectedResidualCovarianceError hM g ω i j| ≤
      G.selectedAdaptiveThreshold hM g C ω i j := by
    intro i j
    have hn := G.selectedAdaptiveThreshold_nonneg hM g hC ω i j
    linarith [(herr i j),(hb i j).1]
  have bound := offDiagonalThreshold_exact_opNorm_bound hs
    (processPopulationSecondMoment μ G.Z G.u)
    (residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g))
    (G.selectedAdaptiveThreshold hM g C ω)
    (by intro i j; simp only [processPopulationSecondMoment,Matrix.of_apply,mul_comm])
    (residualSampleCovariance_symmetric _) (G.selectedAdaptiveThreshold_symmetric hM g C ω)
    (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (loadingRate_nonneg p T))
    (G.selectedAdaptiveThreshold_nonneg hM g hC ω) (fun i j => (hb i j).2) he
    (fun i => ne_of_gt (hc.trans_le (hpop i))) hk
  calc
    _ ≤ 2 * (k : ℝ) * (C * Real.sqrt (2 * S.residualFourth + 1) * loadingRate p T) := bound
    _ = _ := by ring

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_residual_operator_exact_fixed_confidence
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
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Tendsto (fun n => (μ n).real {ω |
        (2 * (C * Real.sqrt (2 * S.residualFourth + 1))) *
          ((k n : ℝ) * loadingRate (p n) (T n)) <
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
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hbad
  apply Eventually.of_forall
  intro n
  apply measureReal_mono (μ := μ n)
  intro ω hω hωgood
  have hb := (G n).selected_thresholded_covariance_exact_on_events (hM n) (g n) hCp.le hc hs ω
    hωgood.1 hωgood.2 (hpop n) (hk n)
  exact (not_lt_of_ge hb) hω

theorem selected_residual_covariance_isBigO_exact_sparse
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
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      IsBigOInProbability μ (fun n => (G n).selectedResidualOperatorError (hM n) (g n) C s)
        (fun n => (k n : ℝ) * loadingRate (p n) (T n)) := by
  obtain ⟨C₀,hC₀,ht⟩ := selected_residual_operator_exact_fixed_confidence μ G hM hKM hp hT hgrowth hTp
    hc hv hpop hvar g hg k hk hs
  refine ⟨C₀,hC₀,fun C hC δ hδ => ?_⟩
  have hCp : 0 < C := hC₀.trans_le hC
  have hJ := S.residualFourth_nonneg
  refine ⟨2 * (C * Real.sqrt (2 * S.residualFourth + 1)),by positivity,?_⟩
  have h := (ht C hC).eventually_le_const hδ
  simpa only [selectedResidualOperatorError,abs_norm] using h

end FixedFactorSource
end
end PoetFormal
