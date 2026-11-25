import PoetFormal.Gaussian
import PoetFormal.InclusiveThreshold
import PoetFormal.Rates
import PoetFormal.BickelLevina

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal Matrix.Norms.L2Operator

noncomputable section
namespace PoetFormal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The centered sample covariance with the source's inclusive threshold. -/
def sourceThresholdCovariance {n p : ℕ} (X : Fin n → Ω → Fin p → ℝ)
    (lam : ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  thresholdMatrix inclusiveHardThreshold (fun _ _ => lam) (sampleCovariance X ω)

theorem sampleCovariance_entry_confidence {n p : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    {K u : ℝ} (hKpos : 0 < K)
    (hK : ∀ k i, HasOrliczPsi2Bound (fun ω => X k ω i) μ K)
    (hmean : ∀ k i, ∫ ω, X k ω i ∂μ = 0)
    (hcov : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j)
    (hu : 0 ≤ u) :
    let r := deviationScale n (centeredPsi1Scale (K ^ 2)) u
    let s := deviationScale n (K / sqrt (log 2)) u
    μ.real {ω | ∃ i j, r + s ^ 2 < |sampleCovariance X ω i j - Sigma i j|} ≤
      2 * ((p : ℝ) ^ 2 + p) * exp (-u) := by
  dsimp only
  have hB := centeredPsi1Scale_pos (sq_pos_of_pos hKpos)
  have hA := div_pos hKpos (sqrt_pos.mpr log_two_pos)
  apply (sampleCovariance_entry_failure_le hn X Sigma hXm hInd hKpos hK hmean hcov
    (deviationScale_nonneg hB.le hu) (deviationScale_nonneg hA.le hu)).trans
  calc
    _ ≤ (p : ℝ) ^ 2 * (2 * exp (-u)) + (p : ℝ) * (2 * exp (-u)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (bernsteinTail_deviationScale hn hB hu) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (bernsteinTail_deviationScale hn hA hu) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A general event-transfer lemma: sample concentration is proved, and only
the deterministic behavior of the desired estimator remains to be supplied. -/
theorem sampleCovariance_log_event {n p : ℕ} (hn : 0 < n) (hp : 1 ≤ p)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    {K M : ℝ} (hKpos : 0 < K)
    (hK : ∀ k i, HasOrliczPsi2Bound (fun ω => X k ω i) μ K)
    (hmean : ∀ k i, ∫ ω, X k ω i ∂μ = 0)
    (hcov : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j)
    (hM : 2 * thresholdRateConstant K ≤ M) (hregime : 4 * log (p : ℝ) ≤ n)
    (P : Ω → Prop)
    (hP : ∀ ω, (∀ i j, |sampleCovariance X ω i j - Sigma i j| ≤
      (M * sqrt (log (p : ℝ) / n)) / 2) → P ω) :
    μ.real {ω | ¬ P ω} ≤ 4 / (p : ℝ) ^ 2 := by
  have hlog : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hp)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let r := deviationScale n (centeredPsi1Scale (K ^ 2)) (4 * log (p : ℝ))
  let s := deviationScale n (K / sqrt (log 2)) (4 * log (p : ℝ))
  have hrad : 2 * (r + s ^ 2) ≤ M * sqrt (log (p : ℝ) / n) := by
    calc
      _ ≤ thresholdRateConstant K * sqrt (4 * log (p : ℝ) / n) :=
        deviation_radius_le_sqrt hn hKpos (by positivity) ((div_le_one hnR).mpr hregime)
      _ = (2 * thresholdRateConstant K) * sqrt (log (p : ℝ) / n) := by
        rw [sqrt_four_log_ratio]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (sqrt_nonneg _)
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | ∃ i j, r + s ^ 2 < |sampleCovariance X ω i j - Sigma i j|}) ?_)
    ((sampleCovariance_entry_confidence hn X Sigma hXm hInd hKpos hK hmean hcov
      (by positivity)).trans (logarithmic_failure_le hp))
  intro ω hω
  by_contra hbad
  apply hω (hP ω ?_)
  intro i j
  have he := le_of_not_gt fun h => hbad ⟨i, j, h⟩
  linarith

/-- Finite, explicit form of the approximate-sparsity rate in Theorem 1 of
Bickel–Levina (Annals of Statistics, December 2008). -/
theorem source_covariance_log_tail {n p : ℕ} (hn : 0 < n) (hp : 1 ≤ p)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    {K M q m : ℝ} (hKpos : 0 < K)
    (hK : ∀ k i, HasOrliczPsi2Bound (fun ω => X k ω i) μ K)
    (hmean : ∀ k i, ∫ ω, X k ω i ∂μ = 0)
    (hcov : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j)
    (hM : 2 * thresholdRateConstant K ≤ M) (hregime : 4 * log (p : ℝ) ≤ n)
    (hq0 : 0 < q) (hq1 : q < 1) (hm0 : 0 ≤ m)
    (hm : ∀ i, ∑ j, |Sigma i j| ^ q ≤ m) :
    μ.real {ω | (3 * M ^ (1 - q)) * (m * (log (p : ℝ) / n) ^ ((1 - q) / 2)) <
      ‖sourceThresholdCovariance X (M * sqrt (log (p : ℝ) / n)) ω - Sigma‖} ≤
      4 / (p : ℝ) ^ 2 := by
  have hM0 : 0 ≤ M := by linarith [thresholdRateConstant_pos hKpos]
  have hlog : 0 ≤ log (p : ℝ) / n := div_nonneg
    (log_nonneg (by exact_mod_cast hp)) (Nat.cast_nonneg _)
  have hsym : ∀ i j, Sigma i j = Sigma j i := by
    intro i j
    rw [← hcov ⟨0, hn⟩ i j, ← hcov ⟨0, hn⟩ j i]
    congr 1; funext ω; exact mul_comm _ _
  have h := sampleCovariance_log_event hn hp X Sigma hXm hInd hKpos hK hmean hcov
    hM hregime (fun ω => ‖sourceThresholdCovariance X (M * sqrt (log (p : ℝ) / n)) ω - Sigma‖ ≤
      (3 * M ^ (1 - q)) * (m * (log (p : ℝ) / n) ^ ((1 - q) / 2))) (by
      intro ω he
      rw [← threshold_power_rate hlog hM0]
      exact inclusive_threshold_opNorm_bound Sigma (sampleCovariance X ω) (by positivity)
        hsym (sampleCovariance_symmetric X ω) he hq0 hq1 hm0 hm)
  simpa only [not_le] using h

/-- The source Gaussian assumptions imply the preceding finite-sample theorem;
the covariance diagonal supplies the variance bound, and coordinates may be
arbitrarily correlated. Degenerate Gaussian coordinates are included. -/
theorem gaussian_source_covariance_log_tail {n p : ℕ} (hn : 0 < n) (hp : 1 ≤ p)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    (hGauss : ∀ k, HasGaussianLaw (X k) μ)
    {V : ℝ≥0} (hV : 0 < V) {M q m : ℝ}
    (hmean : ∀ k i, ∫ ω, X k ω i ∂μ = 0)
    (hcov : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j)
    (hdiag : ∀ i, Sigma i i ≤ V)
    (hM : 2 * thresholdRateConstant (2 * sqrt (2 * (V : ℝ))) ≤ M)
    (hregime : 4 * log (p : ℝ) ≤ n)
    (hq0 : 0 < q) (hq1 : q < 1) (hm0 : 0 ≤ m)
    (hm : ∀ i, ∑ j, |Sigma i j| ^ q ≤ m) :
    μ.real {ω | (3 * M ^ (1 - q)) * (m * (log (p : ℝ) / n) ^ ((1 - q) / 2)) <
      ‖sourceThresholdCovariance X (M * sqrt (log (p : ℝ) / n)) ω - Sigma‖} ≤
      4 / (p : ℝ) ^ 2 := by
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  apply source_covariance_log_tail hn hp X Sigma hXm hInd (by positivity) _ hmean hcov
    hM hregime hq0 hq1 hm0 hm
  intro k i
  apply gaussian_vector_psi2 (hGauss k) hV (hmean k) _ i
  intro j
  rw [variance_eq_integral ((hGauss k).eval j).aemeasurable, hmean k j]
  simpa only [sub_zero, pow_two, hcov k j j] using hdiag j

end PoetFormal
