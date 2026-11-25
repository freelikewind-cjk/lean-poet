import PoetFormal.SourceTheorem

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal Matrix.Norms.L2Operator

noncomputable section
namespace PoetFormal

variable {Ω ι : Type*} {n : ℕ}

theorem sampleMean_add (X e : Fin n → Ω → ι → ℝ) (ω : Ω) (i : ι) :
    sampleMean (X + e) ω i = sampleMean X ω i + sampleMean e ω i := by
  simp [sampleMean, Finset.sum_add_distrib, add_div]

theorem centered_energy_le (hn : 0 < n) (e : Fin n → Ω → ι → ℝ)
    (ω : Ω) (i : ι) :
    (∑ t, (e t ω i - sampleMean e ω i) ^ 2) / (n : ℝ) ≤
      (∑ t, e t ω i ^ 2) / (n : ℝ) := by
  have h := sampleCovariance_eq hn e ω i i
  simp only [sampleCovariance, sampleSecondMoment, ← pow_two] at h
  nlinarith [sq_nonneg (sampleMean e ω i)]

/-- Observation errors may depend arbitrarily on the clean observations. -/
theorem sampleCovariance_perturbation (hn : 0 < n)
    (X e : Fin n → Ω → ι → ℝ) (ω : Ω) (i j : ι)
    {U E : ℝ} (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hi : sampleCovariance X ω i i ≤ U) (hj : sampleCovariance X ω j j ≤ U)
    (hei : (∑ t, e t ω i ^ 2) / (n : ℝ) ≤ E)
    (hej : (∑ t, e t ω j ^ 2) / (n : ℝ) ≤ E) :
    |sampleCovariance (X + e) ω i j - sampleCovariance X ω i j| ≤
      2 * sqrt (U * E) + E := by
  have hei' := (centered_energy_le hn e ω i).trans hei
  have hej' := (centered_energy_le hn e ω j).trans hej
  have hi' : (∑ t, (X t ω i - sampleMean X ω i) ^ 2) / (n : ℝ) ≤ U := by
    simpa only [sampleCovariance, ← pow_two] using hi
  have hj' : (∑ t, (X t ω j - sampleMean X ω j) ^ 2) / (n : ℝ) ≤ U := by
    simpa only [sampleCovariance, ← pow_two] using hj
  have h := residual_secondMoment_bound hn
    (fun t => X t ω i - sampleMean X ω i)
    (fun t => X t ω j - sampleMean X ω j)
    (fun t => e t ω i - sampleMean e ω i)
    (fun t => e t ω j - sampleMean e ω j) hU hE hi' hj' hei' hej'
  have hc : sampleCovariance (X + e) ω i j =
      empiricalMoment ((fun t => X t ω i - sampleMean X ω i) +
        (fun t => e t ω i - sampleMean e ω i))
        ((fun t => X t ω j - sampleMean X ω j) +
        (fun t => e t ω j - sampleMean e ω j)) := by
    unfold sampleCovariance empiricalMoment
    simp only [sampleMean_add, Pi.add_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    ring
  rw [hc]
  exact h

def noisyEntryRadius (δ V E : ℝ) : ℝ := δ + 2 * sqrt ((V + δ) * E) + E

theorem noisyEntryRadius_nonneg {δ V E : ℝ} (hδ : 0 ≤ δ) (hE : 0 ≤ E) :
    0 ≤ noisyEntryRadius δ V E := by
  unfold noisyEntryRadius
  positivity

theorem noisy_sampleCovariance_entry_bound (hn : 0 < n)
    (X e : Fin n → Ω → ι → ℝ) (ω : Ω) (Sigma : Matrix ι ι ℝ)
    {δ V E : ℝ} (hδ : 0 ≤ δ) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hdiag : ∀ i, Sigma i i ≤ V)
    (hclean : ∀ i j, |sampleCovariance X ω i j - Sigma i j| ≤ δ)
    (herr : ∀ i, (∑ t, e t ω i ^ 2) / (n : ℝ) ≤ E) (i j : ι) :
    |sampleCovariance (X + e) ω i j - Sigma i j| ≤ noisyEntryRadius δ V E := by
  have hd (k : ι) : sampleCovariance X ω k k ≤ V + δ := by
    have hk := (abs_le.mp (hclean k k)).2
    linarith [hdiag k]
  have hp := sampleCovariance_perturbation hn X e ω i j
    (add_nonneg hV hδ) hE (hd i) (hd j) (herr i) (herr j)
  have ht := abs_sub_le (sampleCovariance (X + e) ω i j)
    (sampleCovariance X ω i j) (Sigma i j)
  unfold noisyEntryRadius
  linarith [hclean i j]

def cleanCovarianceRadius (n : ℕ) (K u : ℝ) : ℝ :=
  deviationScale n (centeredPsi1Scale (K ^ 2)) u +
    (deviationScale n (K / sqrt (log 2)) u) ^ 2

theorem cleanCovarianceRadius_nonneg {n : ℕ} {K u : ℝ}
    (hK : 0 < K) (hu : 0 ≤ u) : 0 ≤ cleanCovarianceRadius n K u := by
  unfold cleanCovarianceRadius
  exact add_nonneg (deviationScale_nonneg (centeredPsi1Scale_pos (sq_pos_of_pos hK)).le hu)
    (sq_nonneg _)

def noisyCovarianceRadius (n : ℕ) (K u V E q m : ℝ) : ℝ :=
  3 * ((2 * noisyEntryRadius (cleanCovarianceRadius n K u) V E) ^ (1 - q) * m)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A complete finite-sample bound: the clean-sample probability estimate is proved,
not assumed. The separate energy budget is the observation-error model. -/
theorem noisy_threshold_covariance_confidence {p : ℕ} (hn : 0 < n)
    (X e : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ t, Measurable (X t)) (_hem : ∀ t, Measurable (e t))
    (hInd : iIndepFun X μ) {K u V E q m β : ℝ} (hK : 0 < K)
    (hPsi : ∀ t i, HasOrliczPsi2Bound (fun ω => X t ω i) μ K)
    (hmean : ∀ t i, ∫ ω, X t ω i ∂μ = 0)
    (hcov : ∀ t i j, ∫ ω, X t ω i * X t ω j ∂μ = Sigma i j)
    (hu : 0 ≤ u) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hdiag : ∀ i, Sigma i i ≤ V)
    (herr : μ.real {ω | ∃ i, E < (∑ t, e t ω i ^ 2) / (n : ℝ)} ≤ β)
    (hq0 : 0 < q) (hq1 : q < 1) (hm0 : 0 ≤ m)
    (hm : ∀ i, ∑ j, |Sigma i j| ^ q ≤ m) :
    μ.real {ω | noisyCovarianceRadius n K u V E q m <
      ‖sourceThresholdCovariance (X + e)
        (2 * noisyEntryRadius (cleanCovarianceRadius n K u) V E) ω - Sigma‖} ≤
      2 * ((p : ℝ) ^ 2 + p) * exp (-u) + β := by
  let δ := cleanCovarianceRadius n K u
  let A : Set Ω := {ω | ∃ i j, δ < |sampleCovariance X ω i j - Sigma i j|}
  let N : Set Ω := {ω | ∃ i, E < (∑ t, e t ω i ^ 2) / (n : ℝ)}
  have hδ : 0 ≤ δ := cleanCovarianceRadius_nonneg hK hu
  have hA : μ.real A ≤ 2 * ((p : ℝ) ^ 2 + p) * exp (-u) :=
    sampleCovariance_entry_confidence hn X Sigma hXm hInd hK hPsi hmean hcov hu
  have hsym : ∀ i j, Sigma i j = Sigma j i := by
    intro i j
    rw [← hcov ⟨0, hn⟩ i j, ← hcov ⟨0, hn⟩ j i]
    congr 1; funext ω; exact mul_comm _ _
  have hsub : {ω | noisyCovarianceRadius n K u V E q m <
      ‖sourceThresholdCovariance (X + e) (2 * noisyEntryRadius δ V E) ω - Sigma‖}
      ⊆ A ∪ N := by
    intro ω hω
    by_contra hbad
    have ha : ω ∉ A := fun h => hbad (Or.inl h)
    have hn' : ω ∉ N := fun h => hbad (Or.inr h)
    have hc : ∀ i j, |sampleCovariance X ω i j - Sigma i j| ≤ δ := by
      intro i j
      exact le_of_not_gt fun h => ha ⟨i, j, h⟩
    have he : ∀ i, (∑ t, e t ω i ^ 2) / (n : ℝ) ≤ E := by
      intro i
      exact le_of_not_gt fun h => hn' ⟨i, h⟩
    have hentries := noisy_sampleCovariance_entry_bound hn X e ω Sigma hδ hV hE hdiag hc he
    have hb := inclusive_threshold_opNorm_bound Sigma (sampleCovariance (X + e) ω)
      (l := 2 * noisyEntryRadius δ V E)
      (mul_nonneg (by norm_num) (noisyEntryRadius_nonneg hδ hE))
      hsym (sampleCovariance_symmetric (X + e) ω)
      (by intro i j; convert hentries i j using 1; ring)
      hq0 hq1 hm0 hm
    exact (not_lt_of_ge hb) hω
  exact (measureReal_mono hsub).trans ((measureReal_union_le A N).trans (add_le_add hA herr))

/-- Gaussian specialization with the covariance diagonal as variance bound. -/
theorem gaussian_noisy_threshold_covariance_confidence {p : ℕ} (hn : 0 < n)
    (X e : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ t, Measurable (X t)) (hem : ∀ t, Measurable (e t))
    (hInd : iIndepFun X μ) (hGauss : ∀ t, HasGaussianLaw (X t) μ)
    {V : ℝ≥0} (hV : 0 < V) {u E q m β : ℝ}
    (hmean : ∀ t i, ∫ ω, X t ω i ∂μ = 0)
    (hcov : ∀ t i j, ∫ ω, X t ω i * X t ω j ∂μ = Sigma i j)
    (hu : 0 ≤ u) (hE : 0 ≤ E) (hdiag : ∀ i, Sigma i i ≤ V)
    (herr : μ.real {ω | ∃ i, E < (∑ t, e t ω i ^ 2) / (n : ℝ)} ≤ β)
    (hq0 : 0 < q) (hq1 : q < 1) (hm0 : 0 ≤ m)
    (hm : ∀ i, ∑ j, |Sigma i j| ^ q ≤ m) :
    let K := 2 * sqrt (2 * (V : ℝ))
    μ.real {ω | noisyCovarianceRadius n K u V E q m <
      ‖sourceThresholdCovariance (X + e)
        (2 * noisyEntryRadius (cleanCovarianceRadius n K u) V E) ω - Sigma‖} ≤
      2 * ((p : ℝ) ^ 2 + p) * exp (-u) + β := by
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  apply noisy_threshold_covariance_confidence hn X e Sigma hXm hem hInd (by positivity)
    _ hmean hcov hu V.coe_nonneg hE hdiag herr hq0 hq1 hm0 hm
  intro t i
  apply gaussian_vector_psi2 (hGauss t) hV (hmean t) _ i
  intro j
  rw [variance_eq_integral ((hGauss t).eval j).aemeasurable, hmean t j]
  simpa only [sub_zero, pow_two, hcov t j j] using hdiag j

end PoetFormal
