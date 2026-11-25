import PoetFormal.MixingSummability

/-! # Stationary time processes and covariance decay

Strict stationarity is stated as invariance of all finite-dimensional laws.
The mixing coefficient is anchored at time zero, as in the source paper.
Only scalar coordinate processes are needed for the temporal Gram term.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
namespace PoetFormal.Mixing
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def IsStrictlyStationary {E : Type*} [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℤ) (k : ℤ),
    (μ.map fun ω (i : Fin n) => X (t i + k) ω) =
      μ.map fun ω (i : Fin n) => X (t i) ω

/-- Measurable coordinates of a stationary vector process are stationary. -/
theorem IsStrictlyStationary.comp {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {X : ℤ → Ω → E} (hs : IsStrictlyStationary X μ)
    (hX : ∀ s, Measurable (X s)) {g : E → F} (hg : Measurable g) :
    IsStrictlyStationary (fun s ω => g (X s ω)) μ := by
  intro n t k
  have hl := congrArg (Measure.map (fun x : Fin n → E => fun i => g (x i))) (hs n t k)
  have hm : Measurable (fun x : Fin n → E => fun i => g (x i)) :=
    Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
  simpa only [Measure.map_map hm (Measurable.of_eval fun i => hX (t i + k)),
    Measure.map_map hm (Measurable.of_eval fun i => hX (t i)), Function.comp_def] using hl

private theorem discrepancy_le_one [IsProbabilityMeasure μ] (A B : Set Ω) :
    |(μ (A ∩ B)).toReal - (μ A).toReal * (μ B).toReal| ≤ 1 := by
  have hA : (μ A).toReal ≤ 1 := measureReal_le_one
  have hB : (μ B).toReal ≤ 1 := measureReal_le_one
  have hAB : (μ (A ∩ B)).toReal ≤ 1 := measureReal_le_one
  have hA0 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ (μ B).toReal := ENNReal.toReal_nonneg
  have hAB0 : 0 ≤ (μ (A ∩ B)).toReal := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor <;> nlinarith

omit [MeasurableSpace Ω] in
/-- The zero-lag coefficient is bounded without any decay assumption. -/
theorem alphaMixCoeff_le_one {m₁ m₂ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    alphaMixCoeff μ m₁ m₂ ≤ 1 := by
  apply Real.sSup_le _ zero_le_one
  rintro z ⟨A, B, _, _, rfl⟩
  exact discrepancy_le_one A B

omit [MeasurableSpace Ω] in
theorem alphaMixCoeff_mono {m₁ m₂ m₁' m₂' mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h₁ : m₁' ≤ m₁) (h₂ : m₂' ≤ m₂) :
    alphaMixCoeff μ m₁' m₂' ≤ alphaMixCoeff μ m₁ m₂ := by
  apply csSup_le_csSup
  · refine ⟨1, ?_⟩
    rintro z ⟨A, B, _, _, rfl⟩
    exact discrepancy_le_one A B
  · exact ⟨0, ∅, ∅, @MeasurableSet.empty Ω m₁', @MeasurableSet.empty Ω m₂', by simp⟩
  · rintro z ⟨A, B, hA, hB, rfl⟩
    exact ⟨A, B, h₁ _ hA, h₂ _ hB, rfl⟩

@[reducible] def pastSigma {E : Type*} [MeasurableSpace E]
    (X : ℤ → Ω → E) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Iic t, MeasurableSpace.comap (X s) inferInstance

@[reducible] def futureSigma {E : Type*} [MeasurableSpace E]
    (X : ℤ → Ω → E) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Ici t, MeasurableSpace.comap (X s) inferInstance

/-- A coordinate's mixing coefficient is bounded by the full vector process
coefficient. Thus coordinatewise hypotheses do not strengthen joint mixing. -/
theorem alpha_process_comp_le [IsProbabilityMeasure μ]
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (X : ℤ → Ω → E) {g : E → F} (hg : Measurable g) (n : ℕ) :
    alphaMixCoeff μ (pastSigma (fun s ω => g (X s ω)) 0)
      (futureSigma (fun s ω => g (X s ω)) n) ≤
      alphaMixCoeff μ (pastSigma X 0) (futureSigma X n) := by
  have hcomp : ∀ s : ℤ,
      MeasurableSpace.comap (fun ω => g (X s ω)) inferInstance ≤
        MeasurableSpace.comap (X s) inferInstance := by
    intro s
    change MeasurableSpace.comap (g ∘ X s) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  exact alphaMixCoeff_mono (iSup₂_mono fun s _ => hcomp s) (iSup₂_mono fun s _ => hcomp s)

theorem pastSigma_le {X : ℤ → Ω → ℝ} (hX : ∀ s, Measurable (X s)) (t : ℤ) :
    pastSigma X t ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun s => iSup_le fun _ => (hX s).comap_le

theorem futureSigma_le {X : ℤ → Ω → ℝ} (hX : ∀ s, Measurable (X s)) (t : ℤ) :
    futureSigma X t ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun s => iSup_le fun _ => (hX s).comap_le

omit [MeasurableSpace Ω] in
theorem measurable_past (X : ℤ → Ω → ℝ) (t : ℤ) :
    Measurable[pastSigma X t] (X t) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le t (le_iSup_of_le (show t ∈ Set.Iic t by simp) le_rfl)

omit [MeasurableSpace Ω] in
theorem measurable_future (X : ℤ → Ω → ℝ) (t : ℤ) :
    Measurable[futureSigma X t] (X t) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le t (le_iSup_of_le (show t ∈ Set.Ici t by simp) le_rfl)

theorem mixing_bound_of_positive_lags [IsProbabilityMeasure μ]
    (X : ℤ → Ω → ℝ) {c r : ℝ} (hr : 0 < r)
    (hmix : ∀ n : ℕ, 0 < n →
      alphaMixCoeff μ (pastSigma X 0) (futureSigma X n) ≤ Real.exp (-c * (n : ℝ) ^ r)) :
    ∀ n : ℕ, alphaMixCoeff μ (pastSigma X 0) (futureSigma X n) ≤
      Real.exp (-c * (n : ℝ) ^ r) := by
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [Real.zero_rpow hr.ne'] using
      (alphaMixCoeff_le_one (μ := μ) (m₁ := pastSigma X 0) (m₂ := futureSigma X 0))
  · exact hmix n hn

/-- Two-time products inherit shift invariance from the finite-dimensional law.
The statement remains valid without extra integrability hypotheses. -/
theorem IsStrictlyStationary.integral_mul_shift {X : ℤ → Ω → ℝ}
    (hs : IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s)) (s t k : ℤ) :
    (∫ ω, X (s + k) ω * X (t + k) ω ∂μ) = ∫ ω, X s ω * X t ω ∂μ := by
  let v : Fin 2 → ℤ := ![s, t]
  have hl := hs 2 v k
  have hm : StronglyMeasurable (fun x : Fin 2 → ℝ => x 0 * x 1) :=
    ((measurable_pi_apply 0).mul (measurable_pi_apply 1)).stronglyMeasurable
  have hleft := integral_map_of_stronglyMeasurable (μ := μ)
    (Measurable.of_eval fun i : Fin 2 => hX (v i + k)) hm
  have hright := integral_map_of_stronglyMeasurable (μ := μ)
    (Measurable.of_eval fun i : Fin 2 => hX (v i)) hm
  rw [hl] at hleft
  simpa [v] using hleft.symm.trans hright

/-- A zero-mean stationary coordinate inherits the stretched-exponential
covariance envelope at every ordered pair of times. -/
theorem stationary_integral_mul_le_ordered [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hs : IsStrictlyStationary X μ)
    (hX : ∀ s, Measurable (X s)) (hzero : ∀ s, ∫ ω, X s ω ∂μ = 0)
    (h4 : ∀ s, MemLp (X s) 4 μ) {D c r : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ s, (eLpNorm (X s) 4 μ).toReal ≤ D)
    (hmix : ∀ n : ℕ, alphaMixCoeff μ (pastSigma X 0) (futureSigma X n) ≤
      Real.exp (-c * (n : ℝ) ^ r)) (s t : ℤ) (hst : s ≤ t) :
    |∫ ω, X s ω * X t ω ∂μ| ≤ covarianceEnvelope D c r (t - s) := by
  let n := (t - s).toNat
  have hn : (n : ℤ) = t - s := Int.toNat_of_nonneg (sub_nonneg.mpr hst)
  have he : (∫ ω, X s ω * X t ω ∂μ) = ∫ ω, X 0 ω * X n ω ∂μ := by
    simpa only [zero_add, hn, sub_add_cancel] using hs.integral_mul_shift hX 0 n s
  have hc := abs_covariance_le_exp (pastSigma_le hX 0) (futureSigma_le hX n)
    (measurable_past X 0) (measurable_future X n) (h4 0) (h4 n)
    hD n (hbound 0) (hbound n) (hmix n)
  have hnabs : (t - s).natAbs = n := by omega
  simpa only [he, covariance, hzero, sub_zero, covarianceEnvelope, hnabs] using hc

theorem stationary_integral_mul_le [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hs : IsStrictlyStationary X μ)
    (hX : ∀ s, Measurable (X s)) (hzero : ∀ s, ∫ ω, X s ω ∂μ = 0)
    (h4 : ∀ s, MemLp (X s) 4 μ) {D c r : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ s, (eLpNorm (X s) 4 μ).toReal ≤ D)
    (hmix : ∀ n : ℕ, alphaMixCoeff μ (pastSigma X 0) (futureSigma X n) ≤
      Real.exp (-c * (n : ℝ) ^ r)) (s t : ℤ) :
    |∫ ω, X s ω * X t ω ∂μ| ≤ covarianceEnvelope D c r (s - t) := by
  rcases le_total s t with hst | hts
  · have h := stationary_integral_mul_le_ordered hs hX hzero h4 hD hbound hmix s t hst
    simpa only [covarianceEnvelope, show t - s = -(s - t) by omega, Int.natAbs_neg] using h
  · have h := stationary_integral_mul_le_ordered hs hX hzero h4 hD hbound hmix t s hts
    simpa only [mul_comm] using h

end
end PoetFormal.Mixing
