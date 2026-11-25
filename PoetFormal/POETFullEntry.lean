import PoetFormal.POETResidualInverse

/-! # Full POET covariance: actual estimator and entrywise error

The retained low-rank part is the actual selected loading Gram matrix. The
target need not be sparse. Relative Frobenius and full precision rates are
separate obligations, not consequences of this entrywise statement alone.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix BigOperators
namespace PoetFormal
noncomputable section
local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi

theorem uniformEntryBigO_of_fixedConfidence
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {a b : ℕ → ℕ} (X : ∀ n, Ω n → Matrix (Fin (a n)) (Fin (b n)) ℝ) (rate : ℕ → ℝ)
    (h : UniformEntryFixedConfidence μ X rate) : UniformEntryBigO μ X rate := by
  obtain ⟨C,hC,ht⟩ := h
  intro δ hδ
  exact ⟨C,hC,ht.eventually_le_const hδ⟩

theorem offDiagonalThreshold_deviation {ι : Type*} [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) (L Z : Matrix ι ι ℝ)
    (hL : ∀ i j, 0 ≤ L i j) (i j : ι) :
    |(offDiagonalThreshold s L Z - Z) i j| ≤ L i j := by
  by_cases hij : i = j
  · simp only [Matrix.sub_apply,offDiagonalThreshold,Matrix.of_apply,ite_eq_left hij,sub_self,abs_zero]
    exact hL i j
  · simp only [Matrix.sub_apply,offDiagonalThreshold,Matrix.of_apply,ite_eq_right hij]
    exact hs.deviation (hL i j)

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}

theorem observed_population_second_moment [IsProbabilityMeasure μ]
    (G : FixedFactorSource Ω E μ p T K S) :
    processPopulationSecondMoment μ G.Z (factorObservation G.B G.f G.u) =
      G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u := by
  have hf2 k : MemLp (fun ω => G.f k (G.Z 0 ω)) 2 μ :=
    (memLp_four_of_source_tail ((G.measurable_f k).comp (G.measurable_Z 0))
      S.hbf S.hrf (G.factor_tail k 0)).1.mono_exponent (by norm_num)
  have hu2 i : MemLp (fun ω => G.u i (G.Z 0 ω)) 2 μ :=
    (memLp_four_of_source_tail ((G.measurable_u i).comp (G.measurable_Z 0))
      S.hbu S.hru (G.residual_tail i 0)).1.mono_exponent (by norm_num)
  exact factor_population_decomposition μ G.Z G.B G.f G.u
    (fun k l => (hf2 k).integrable_mul (hf2 l))
    (fun k i => (hf2 k).integrable_mul (hu2 i))
    (fun i j => (hu2 i).integrable_mul (hu2 j)) G.factor_moment G.cross_moment

theorem observed_mean_zero [IsProbabilityMeasure μ]
    (G : FixedFactorSource Ω E μ p T K S)
    (hf0 : ∀ k, ∫ ω, G.f k (G.Z 0 ω) ∂μ = 0) (i : Fin p) :
    ∫ ω, factorObservation G.B G.f G.u i (G.Z 0 ω) ∂μ = 0 := by
  have hfi k : Integrable (fun ω => G.B i k * G.f k (G.Z 0 ω)) μ :=
    ((memLp_four_of_source_tail ((G.measurable_f k).comp (G.measurable_Z 0))
      S.hbf S.hrf (G.factor_tail k 0)).1.integrable (by norm_num)).const_mul _
  have hui : Integrable (fun ω => G.u i (G.Z 0 ω)) μ :=
    (memLp_four_of_source_tail ((G.measurable_u i).comp (G.measurable_Z 0))
      S.hbu S.hru (G.residual_tail i 0)).1.integrable (by norm_num)
  unfold factorObservation
  rw [integral_add (integrable_finsetSum _ fun k _ => hfi k) hui,
    integral_finsetSum _ fun k _ => hfi k]
  simp only [integral_const_mul,hf0,mul_zero,Finset.sum_const_zero,G.mean_u,add_zero]

/-- The full target is a covariance under the paper's zero-mean convention.
The weaker raw-second-moment source record does not silently supply this premise. -/
theorem observed_population_covariance [IsProbabilityMeasure μ]
    (G : FixedFactorSource Ω E μ p T K S)
    (hf0 : ∀ k, ∫ ω, G.f k (G.Z 0 ω) ∂μ = 0) :
    (Matrix.of fun i j => ProbabilityTheory.covariance
      (fun ω => factorObservation G.B G.f G.u i (G.Z 0 ω))
      (fun ω => factorObservation G.B G.f G.u j (G.Z 0 ω)) μ) =
      G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u := by
  rw [← G.observed_population_second_moment]
  ext i j
  simp only [Matrix.of_apply,ProbabilityTheory.covariance,G.observed_mean_zero hf0,sub_zero,
    processPopulationSecondMoment]

def selectedPOETCovariance (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  residualSampleCovariance (G.observed ω) -
    residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g) +
    G.selectedThresholdedResidualCovariance hM g C s ω

def selectedPOETCovarianceError (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  G.selectedPOETCovariance hM g C s ω - (G.B * G.Bᵀ + processPopulationSecondMoment μ G.Z G.u)

theorem selectedPOETCovariance_eq_loading_gram (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) :
    G.selectedPOETCovariance hM g C s ω =
      selectedPcaLoadings (G.observed ω) hM g * (selectedPcaLoadings (G.observed ω) hM g)ᵀ +
        G.selectedThresholdedResidualCovariance hM g C s ω := by
  have h := pcaResidual_covariance (G.observed ω) ((pcaSelectedCount_le (G.observed ω) hM g).trans hM) G.hT
  change residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g) =
    residualSampleCovariance (G.observed ω) -
      selectedPcaLoadings (G.observed ω) hM g * (selectedPcaLoadings (G.observed ω) hM g)ᵀ at h
  simp only [selectedPOETCovariance,h,sub_sub_cancel]

theorem selectedPOETCovariance_diagonal (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ) (ω : Ω) (i : Fin p) :
    G.selectedPOETCovariance hM g C s ω i i = residualSampleCovariance (G.observed ω) i i := by
  simp only [selectedPOETCovariance,Matrix.add_apply,Matrix.sub_apply,
    G.selectedThresholdedResidualCovariance_diagonal]
  ring

theorem selectedPOETCovarianceError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g C : ℝ) (s : ℝ → ℝ → ℝ)
    (hs : Measurable fun x : ℝ × ℝ => s x.1 x.2) :
    Measurable (G.selectedPOETCovarianceError hM g C s) := by
  have hY := residualSampleCovariance_measurable _ G.observed_measurable
  have hR := residualSampleCovariance_measurable _
    ((selectedPcaResidual_measurable hM G.hT g).comp G.observed_measurable)
  have hS := G.selectedThresholdedResidualCovariance_measurable hM g C s hs
  exact .of_eval fun i => .of_eval fun j =>
    ((((hY.eval (a := i)).eval (a := j)).sub ((hR.eval (a := i)).eval (a := j))).add
      ((hS.eval (a := i)).eval (a := j))).sub_const _

theorem selectedPOETCovariance_entry_bound (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) {C : ℝ} (hC : 0 ≤ C) {s : ℝ → ℝ → ℝ}
    (hs : ThresholdRule s) (ω : Ω) {e J : ℝ}
    (hobs : ∀ i j, |G.observedCovarianceError ω i j| ≤ e)
    (hvar : ∀ i j, G.selectedProductVariance hM g ω i j ≤ J) (i j : Fin p) :
    |G.selectedPOETCovarianceError hM g C s ω i j| ≤
      e + C * Real.sqrt J * loadingRate p T := by
  have hd := offDiagonalThreshold_deviation hs (G.selectedAdaptiveThreshold hM g C ω)
    (residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g))
    (G.selectedAdaptiveThreshold_nonneg hM g hC ω) i j
  have hband : G.selectedAdaptiveThreshold hM g C ω i j ≤ C * Real.sqrt J * loadingRate p T := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hvar i j)) hC) (loadingRate_nonneg _ _)
  have he : G.selectedPOETCovarianceError hM g C s ω i j =
      G.observedCovarianceError ω i j +
        (G.selectedThresholdedResidualCovariance hM g C s ω -
          residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g)) i j := by
    simp only [selectedPOETCovarianceError,selectedPOETCovariance,observedCovarianceError,
      Matrix.sub_apply,Matrix.add_apply]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hobs i j) (hd.trans hband))

end FixedFactorSource

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_POET_covariance_entry_fixed_confidence
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    {C : ℝ} (hC : 0 ≤ C) {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    UniformEntryFixedConfidence μ (fun n => (G n).selectedPOETCovarianceError (hM n) (g n) C s)
      (fun n => loadingRate (p n) (T n)) := by
  obtain ⟨E,hE,hobs⟩ := observed_covariance_fixed_confidence μ G hp hT hgrowth
  have hvar := selected_product_variance_error_tendsto_zero μ G hM hKM hp hT hgrowth hTp hc hpop g hg
    (show (0 : ℝ) < 1 by norm_num)
  let B := E + C * Real.sqrt (2 * S.residualFourth + 1)
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (by simpa only [zero_add] using hvar.add hobs)
  apply Eventually.of_forall
  intro n
  apply (measureReal_mono (μ := μ n) (s₂ :=
    {ω | ∃ i j, 1 < |(G n).selectedProductVarianceError (hM n) (g n) ω i j|} ∪
    {ω | ∃ i j, E * Real.sqrt (Real.log (p n) / T n) < |(G n).observedCovarianceError ω i j|}) ?_).trans
    (measureReal_union_le _ _)
  rintro ω ⟨i,j,hij⟩
  by_contra hbad
  have hnone := not_or.mp hbad
  have he : ∀ i j, |(G n).observedCovarianceError ω i j| ≤ E * Real.sqrt (Real.log (p n) / T n) := by
    intro i j
    exact le_of_not_gt fun h => hnone.2 ⟨i,j,h⟩
  have hv : ∀ i j, (G n).selectedProductVariance (hM n) (g n) ω i j ≤ 2 * S.residualFourth + 1 := by
    intro i j
    have h := le_of_not_gt (fun h => hnone.1 ⟨i,j,h⟩)
    change |(G n).selectedProductVariance (hM n) (g n) ω i j - (G n).residualProductVariance i j| ≤ 1 at h
    have hb := ((G n).residual_product_variance_bounds i j).2
    linarith [(abs_le.mp h).2]
  have hb := (G n).selectedPOETCovariance_entry_bound (hM n) (g n) hC hs ω he hv i j
  have hr : Real.sqrt (Real.log (p n) / T n) ≤ loadingRate (p n) (T n) := by
    unfold loadingRate
    exact le_add_of_nonneg_right (by positivity)
  have hh := mul_le_mul_of_nonneg_left hr hE.le
  dsimp [B] at hij
  nlinarith

theorem selected_POET_covariance_entries_isBigO_and_consistent
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    {C : ℝ} (hC : 0 ≤ C) {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    UniformEntryBigO μ (fun n => (G n).selectedPOETCovarianceError (hM n) (g n) C s)
      (fun n => loadingRate (p n) (T n)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n).real {ω | ∃ i j,
      ε < |(G n).selectedPOETCovarianceError (hM n) (g n) C s ω i j|}) atTop (𝓝 0) := by
  have hb := uniformEntryBigO_of_fixedConfidence μ _ _
    (selected_POET_covariance_entry_fixed_confidence μ G hM hKM hp hT hgrowth hTp hc hpop g hg hC hs)
  refine ⟨hb,fun ε hε => ?_⟩
  apply uniformEntryBigO_tendsto_zero μ _ _ hb _ hε
  simpa only [loadingRate,add_zero] using
    (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).add (inverse_sqrt_tendsto_zero hp)

end FixedFactorSource
end
end PoetFormal
