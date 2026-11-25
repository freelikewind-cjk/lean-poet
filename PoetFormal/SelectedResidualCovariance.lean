import PoetFormal.SelectedCommonComponent
import PoetFormal.Residual

/-! # Actual selected-residual sample covariance

This proves the first event needed by Appendix A.1 directly from the source.
The empirical product variance, adaptive thresholding and inverse bounds are
separate obligations; they are not assumptions hidden in this result.
-/
open MeasureTheory Filter Asymptotics
open scoped Matrix BigOperators Topology
namespace PoetFormal
noncomputable section

local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi

def residualSampleCovariance {p T : ℕ} (V : Matrix (Fin p) (Fin T) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (T : ℝ)⁻¹ • (V * Vᵀ)

theorem residualSampleCovariance_entry {p T : ℕ} (V : Matrix (Fin p) (Fin T) ℝ) (i j : Fin p) :
    residualSampleCovariance V i j = empiricalMoment (V i) (V j) := by
  simp only [residualSampleCovariance,empiricalMoment,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.transpose_apply,div_eq_mul_inv,mul_comm]

theorem residualSampleCovariance_perturbation {p T : ℕ} (U V : Matrix (Fin p) (Fin T) ℝ)
    (hT : 0 < T) {v e : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e)
    (hU : ∀ i, rowMeanEnergy U i ≤ v) (hE : ∀ i, rowMeanEnergy (U - V) i ≤ e)
    (i j : Fin p) :
    |(residualSampleCovariance V - residualSampleCovariance U) i j| ≤
      2 * Real.sqrt (v * e) + e := by
  have he' (i : Fin p) : (∑ t, ((V - U) i t) ^ 2) / (T : ℝ) ≤ e := by
    simpa only [rowMeanEnergy,Matrix.sub_apply,sub_sq_comm] using hE i
  have h := residual_secondMoment_bound hT (U i) (U j) ((V - U) i) ((V - U) j)
    hv he (hU i) (hU j) (he' i) (he' j)
  have hid (i : Fin p) : U i + (V - U) i = V i := by ext t; simp
  rw [hid i,hid j] at h
  simpa only [Matrix.sub_apply,residualSampleCovariance_entry] using h

namespace FixedFactorSource
section Definition
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K M : ℕ} {S : FactorSourceParameters}

def selectedResidualCovarianceError (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g) -
    processPopulationSecondMoment μ G.Z G.u

theorem residual_sample_covariance_error_eq (G : FixedFactorSource Ω E μ p T K S)
    (ω : Ω) (i j : Fin p) :
    (residualSampleCovariance (G.residuals ω) - processPopulationSecondMoment μ G.Z G.u) i j =
      sampleProductError μ G.Z G.u G.u T ω i j := by
  rw [sampleProductError_eq μ G.Z G.u G.u G.stationary G.measurable_Z G.measurable_u G.measurable_u G.hT]
  simp only [Matrix.sub_apply,residualSampleCovariance_entry,empiricalMoment,residuals,
    processWindow,processPopulationSecondMoment,Matrix.of_apply]

theorem residual_energy_of_sample_error (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    (hu : ∀ i j, |sampleProductError μ G.Z G.u G.u T ω i j| ≤ 1) (i : Fin p) :
    rowMeanEnergy (G.residuals ω) i ≤ S.N + 1 := by
  have h := hu i i
  rw [← G.residual_sample_covariance_error_eq] at h
  have he : residualSampleCovariance (G.residuals ω) i i = rowMeanEnergy (G.residuals ω) i := by
    rw [residualSampleCovariance_entry]
    simp only [empiricalMoment,rowMeanEnergy,pow_two]
  simp only [Matrix.sub_apply,he] at h
  have hpop := (Finset.single_le_sum (s := Finset.univ)
    (fun j _ => abs_nonneg (processPopulationSecondMoment μ G.Z G.u i j)) (Finset.mem_univ i)).trans
      (G.noise_row_bound i)
  linarith [(abs_le.mp h).2,(abs_le.mp hpop).2]

theorem selected_residual_covariance_entry_bound (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (ω : Ω) {w e : ℝ} (he : 0 ≤ e) (hw : w ≤ 1)
    (hU : ∀ i j, |sampleProductError μ G.Z G.u G.u T ω i j| ≤ w)
    (hE : ∀ i, G.selectedResidualRowError hM g ω i ≤ e) (i j : Fin p) :
    |G.selectedResidualCovarianceError hM g ω i j| ≤
      w + 2 * Real.sqrt ((S.N + 1) * e) + e := by
  have hv : 0 ≤ S.N + 1 := by linarith [S.hN]
  have hp := residualSampleCovariance_perturbation (G.residuals ω)
    (selectedPcaResidual (G.observed ω) hM g) G.hT hv he
    (G.residual_energy_of_sample_error ω (fun i j => (hU i j).trans hw)) hE i j
  have hs := hU i j
  rw [← G.residual_sample_covariance_error_eq] at hs
  have ht := abs_sub_le (residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g) i j)
    (residualSampleCovariance (G.residuals ω) i j) (processPopulationSecondMoment μ G.Z G.u i j)
  change |residualSampleCovariance (selectedPcaResidual (G.observed ω) hM g) i j -
    processPopulationSecondMoment μ G.Z G.u i j| ≤ _
  simp only [Matrix.sub_apply] at hp hs
  linarith

theorem selected_residual_covariance_tail (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) {w e : ℝ} (he : 0 ≤ e) (hw : w ≤ 1) :
    μ.real {ω | ∃ i j, w + 2 * Real.sqrt ((S.N + 1) * e) + e <
      |G.selectedResidualCovarianceError hM g ω i j|} ≤
      μ.real {ω | ∃ i j, w < |sampleProductError μ G.Z G.u G.u T ω i j|} +
      μ.real {ω | ∃ i, e < G.selectedResidualRowError hM g ω i} := by
  apply (measureReal_mono (μ := μ) (s₂ :=
    {ω | ∃ i j, w < |sampleProductError μ G.Z G.u G.u T ω i j|} ∪
      {ω | ∃ i, e < G.selectedResidualRowError hM g ω i}) ?_).trans (measureReal_union_le _ _)
  rintro ω ⟨i,j,hij⟩
  by_contra hbad
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_exists,not_lt] at hbad
  exact (not_lt_of_ge (G.selected_residual_covariance_entry_bound hM g ω he hw hbad.1 hbad.2 i j)) hij

omit [IsProbabilityMeasure μ] in
theorem selectedResidualCovarianceError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) : Measurable (G.selectedResidualCovarianceError hM g) := by
  have hv := (selectedPcaResidual_measurable hM G.hT g).comp G.observed_measurable
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable fun ω => (T : ℝ)⁻¹ *
    (∑ t, selectedPcaResidual (G.observed ω) hM g i t * selectedPcaResidual (G.observed ω) hM g j t) -
      processPopulationSecondMoment μ G.Z G.u i j
  exact ((Finset.measurable_sum _ fun t _ =>
    ((hv.eval (a := i)).eval (a := t)).mul ((hv.eval (a := j)).eval (a := t))).const_mul _).sub_const _

omit [IsProbabilityMeasure μ] in
theorem selected_residual_covariance_event_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g x : ℝ) :
    MeasurableSet {ω | ∃ i j, x < |G.selectedResidualCovarianceError hM g ω i j|} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    measurableSet_lt measurable_const
      (((G.selectedResidualCovarianceError_measurable hM g).eval (a := i)).eval (a := j)).norm

end Definition
end FixedFactorSource

def residualCovarianceRateConstant (N D E : ℝ) : ℝ := D + 2 * Real.sqrt ((N + 1) * E) + E + 1

theorem residual_covariance_radius_rate_bound {p T : ℕ} {N D E : ℝ}
    (hN : 0 ≤ N) (hD : 0 ≤ D) (hE : 0 ≤ E) (hw : loadingRate p T ≤ 1) :
    D * Real.sqrt (Real.log p / T) + 2 * Real.sqrt ((N + 1) * (E * loadingRate p T ^ 2)) +
      E * loadingRate p T ^ 2 ≤ residualCovarianceRateConstant N D E * loadingRate p T := by
  have hw0 := loadingRate_nonneg p T
  have hlog : Real.sqrt (Real.log p / T) ≤ loadingRate p T := le_add_of_nonneg_right (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hlog hD
  have h2 : Real.sqrt ((N + 1) * (E * loadingRate p T ^ 2)) ≤
      Real.sqrt ((N + 1) * E) * loadingRate p T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (N + 1) * E)]
    ring_nf
    exact le_refl _
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hw0) hE
  unfold residualCovarianceRateConstant
  nlinarith only [h1,h2,h3,hw0]

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_residual_covariance_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    UniformEntryBigO μ (fun n => (G n).selectedResidualCovarianceError (hM n) (g n))
      (fun n => loadingRate (p n) (T n)) := by
  intro δ hδ
  obtain ⟨D,hD,hprod⟩ := residual_products_uniform_isBigO μ G hp hT hgrowth (δ / 2) (by positivity)
  obtain ⟨E,hE,hrows⟩ := selected_residual_rows_mean_square_isBigO μ G hM hKM hp hT hgrowth hTp hc hpop g hg
    (δ / 2) (by positivity)
  refine ⟨residualCovarianceRateConstant S.N D E, by unfold residualCovarianceRateConstant; positivity, ?_⟩
  have hw : Tendsto (fun n => loadingRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [loadingRate,add_zero] using
      (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).add (inverse_sqrt_tendsto_zero hp)
  have hd : Tendsto (fun n => D * Real.sqrt (Real.log (p n) / T n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).const_mul D
  filter_upwards [hprod,hrows,hw.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hd.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hpn hen hwn hdn
  have hrad := residual_covariance_radius_rate_bound S.hN hD.le hE.le hwn
  have ht := (G n).selected_residual_covariance_tail (hM n) (g n)
    (e := E * loadingRate (p n) (T n) ^ 2) (by positivity) hdn
  apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i j,
    D * Real.sqrt (Real.log (p n) / T n) + 2 * Real.sqrt ((S.N + 1) * (E * loadingRate (p n) (T n) ^ 2)) +
      E * loadingRate (p n) (T n) ^ 2 < |(G n).selectedResidualCovarianceError (hM n) (g n) ω i j|})
    ?_).trans (ht.trans (by linarith))
  rintro ω ⟨i,j,hij⟩
  exact ⟨i,j,hrad.trans_lt hij⟩

theorem selected_residual_covariance_entries_tendsto_zero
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
    Tendsto (fun n => (μ n).real {ω | ∃ i j,
      ε < |(G n).selectedResidualCovarianceError (hM n) (g n) ω i j|}) atTop (𝓝 0) := by
  apply uniformEntryBigO_tendsto_zero μ _ _
    (selected_residual_covariance_isBigO μ G hM hKM hp hT hgrowth hTp hc hpop g hg) _ hε
  simpa only [loadingRate,add_zero] using
    (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).add (inverse_sqrt_tendsto_zero hp)

end FixedFactorSource
end
end PoetFormal
