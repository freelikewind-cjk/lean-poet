import PoetFormal.SampleCovariance
import PoetFormal.MatrixNorm
import PoetFormal.Inverse

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section
namespace PoetFormal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Hard thresholding of the genuinely centered empirical covariance. -/
def thresholdSampleCovariance {n p : ℕ} (X : Fin n → Ω → Fin p → ℝ)
    (lam : ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  thresholdMatrix hardThreshold (fun _ _ => lam) (sampleCovariance X ω)

/-- Finite-sample Bickel–Levina weak-sparsity bound. Every probabilistic input
is a sample hypothesis: no concentration event is assumed. This is the explicit
finite-sample result; the original asymptotic source bridge is separate. -/
theorem threshold_sampleCovariance_tail {n p : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    {K r s q m : ℝ} (hKpos : 0 < K)
    (hK : ∀ k i, HasOrliczPsi2Bound (fun ω => X k ω i) μ K)
    (hmean : ∀ k i, ∫ ω, X k ω i ∂μ = 0)
    (hcov : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hq0 : 0 < q) (hq1 : q < 1)
    (hm0 : 0 ≤ m) (hm : ∀ i, ∑ j, |Sigma i j| ^ q ≤ m) :
    μ.real {ω | 3 * ((2 * (r + s ^ 2)) ^ (1 - q) * m) <
      ‖thresholdSampleCovariance X (2 * (r + s ^ 2)) ω - Sigma‖} ≤
      (p : ℝ) ^ 2 * bernsteinTail n (centeredPsi1Scale (K ^ 2)) r +
      (p : ℝ) * bernsteinTail n (K / sqrt (log 2)) s := by
  have hsym : ∀ i j, Sigma i j = Sigma j i := by
    intro i j
    rw [← hcov ⟨0, hn⟩ i j, ← hcov ⟨0, hn⟩ j i]
    congr 1
    funext ω
    exact mul_comm _ _
  have hL : 0 ≤ 2 * (r + s ^ 2) := by positivity
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | ∃ i j, r + s ^ 2 < |sampleCovariance X ω i j - Sigma i j|}) ?_)
    (sampleCovariance_entry_failure_le hn X Sigma hXm hInd hKpos hK hmean hcov hr hs)
  intro ω hω
  by_contra hbad
  have he : ∀ i j, |sampleCovariance X ω i j - Sigma i j| ≤ 2 * (r + s ^ 2) / 2 := by
    intro i j
    have h := le_of_not_gt fun h => hbad ⟨i, j, h⟩
    linarith
  exact (not_lt_of_ge (threshold_margin_opNorm_bound hardThreshold_rule Sigma
    (sampleCovariance X ω) (fun _ _ => 2 * (r + s ^ 2)) hsym
    (sampleCovariance_symmetric X ω) (fun _ _ => rfl) hL hm0
    (fun _ _ => hL) (fun _ _ => le_rfl) he hq0 hq1 hm)) hω

/-- Exact sparsity is handled by support cardinality, without interpreting 0^0. -/
theorem threshold_sampleCovariance_exact_tail {n p k : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ t, Measurable (X t)) (hInd : iIndepFun X μ)
    {K r s : ℝ} (hKpos : 0 < K)
    (hK : ∀ t i, HasOrliczPsi2Bound (fun ω => X t ω i) μ K)
    (hmean : ∀ t i, ∫ ω, X t ω i ∂μ = 0)
    (hcov : ∀ t i j, ∫ ω, X t ω i * X t ω j ∂μ = Sigma i j)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hk : ∀ i, (Finset.univ.filter fun j => Sigma i j ≠ 0).card ≤ k) :
    μ.real {ω | 2 * (k : ℝ) * (r + s ^ 2) <
      ‖thresholdSampleCovariance X (r + s ^ 2) ω - Sigma‖} ≤
      (p : ℝ) ^ 2 * bernsteinTail n (centeredPsi1Scale (K ^ 2)) r +
      (p : ℝ) * bernsteinTail n (K / sqrt (log 2)) s := by
  have hsym : ∀ i j, Sigma i j = Sigma j i := by
    intro i j
    rw [← hcov ⟨0, hn⟩ i j, ← hcov ⟨0, hn⟩ j i]
    congr 1
    funext ω
    exact mul_comm _ _
  have hL : 0 ≤ r + s ^ 2 := by positivity
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | ∃ i j, r + s ^ 2 < |sampleCovariance X ω i j - Sigma i j|}) ?_)
    (sampleCovariance_entry_failure_le hn X Sigma hXm hInd hKpos hK hmean hcov hr hs)
  intro ω hω
  by_contra hbad
  have he : ∀ i j, |sampleCovariance X ω i j - Sigma i j| ≤ r + s ^ 2 :=
    fun i j => le_of_not_gt fun h => hbad ⟨i, j, h⟩
  exact (not_lt_of_ge (threshold_exact_opNorm_bound hardThreshold_rule Sigma
    (sampleCovariance X ω) (fun _ _ => r + s ^ 2) hsym
    (sampleCovariance_symmetric X ω) (fun _ _ => rfl) hL
    (fun _ _ => hL) (fun _ _ => le_rfl) he hk)) hω

/-- Confidence-parameter form of the complete sample-to-matrix theorem. -/
theorem threshold_sampleCovariance_confidence {n p : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    {K u q m : ℝ} (hKpos : 0 < K)
    (hK : ∀ k i, HasOrliczPsi2Bound (fun ω => X k ω i) μ K)
    (hmean : ∀ k i, ∫ ω, X k ω i ∂μ = 0)
    (hcov : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j)
    (hu : 0 ≤ u) (hq0 : 0 < q) (hq1 : q < 1)
    (hm0 : 0 ≤ m) (hm : ∀ i, ∑ j, |Sigma i j| ^ q ≤ m) :
    let r := deviationScale n (centeredPsi1Scale (K ^ 2)) u
    let s := deviationScale n (K / sqrt (log 2)) u
    μ.real {ω | 3 * ((2 * (r + s ^ 2)) ^ (1 - q) * m) <
      ‖thresholdSampleCovariance X (2 * (r + s ^ 2)) ω - Sigma‖} ≤
      2 * ((p : ℝ) ^ 2 + p) * exp (-u) := by
  dsimp only
  have hB := centeredPsi1Scale_pos (sq_pos_of_pos hKpos)
  have hA := div_pos hKpos (sqrt_pos.mpr log_two_pos)
  apply (threshold_sampleCovariance_tail hn X Sigma hXm hInd hKpos hK hmean hcov
    (deviationScale_nonneg hB.le hu) (deviationScale_nonneg hA.le hu)
    hq0 hq1 hm0 hm).trans
  calc
    _ ≤ (p : ℝ) ^ 2 * (2 * exp (-u)) + (p : ℝ) * (2 * exp (-u)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (bernsteinTail_deviationScale hn hB hu) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (bernsteinTail_deviationScale hn hA hu) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The same sample hypotheses guarantee genuine inverse stability whenever the
finite-sample covariance error radius is below the population coercivity. -/
theorem threshold_sampleCovariance_inverse_tail {n p : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    {K r s q m κ : ℝ} (hKpos : 0 < K)
    (hK : ∀ k i, HasOrliczPsi2Bound (fun ω => X k ω i) μ K)
    (hmean : ∀ k i, ∫ ω, X k ω i ∂μ = 0)
    (hcov : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hq0 : 0 < q) (hq1 : q < 1)
    (hm0 : 0 ≤ m) (hm : ∀ i, ∑ j, |Sigma i j| ^ q ≤ m)
    (hκ : 0 < κ) (hc : Coercive Sigma κ)
    (hsmall : 3 * ((2 * (r + s ^ 2)) ^ (1 - q) * m) < κ) :
    let ε := 3 * ((2 * (r + s ^ 2)) ^ (1 - q) * m)
    μ.real {ω | ¬ (Sigma.PosDef ∧ (thresholdSampleCovariance X (2 * (r + s ^ 2)) ω).PosDef ∧
      IsUnit Sigma ∧ IsUnit (thresholdSampleCovariance X (2 * (r + s ^ 2)) ω) ∧
      ‖(thresholdSampleCovariance X (2 * (r + s ^ 2)) ω)⁻¹ - Sigma⁻¹‖ ≤
        ε / (κ * (κ - ε)))} ≤
      (p : ℝ) ^ 2 * bernsteinTail n (centeredPsi1Scale (K ^ 2)) r +
      (p : ℝ) * bernsteinTail n (K / sqrt (log 2)) s := by
  dsimp only
  have hA : Sigma.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    rw [← hcov ⟨0, hn⟩ j i, ← hcov ⟨0, hn⟩ i j]
    congr 1
    funext ω
    exact mul_comm _ _
  have hB (ω : Ω) : (thresholdSampleCovariance X (2 * (r + s ^ 2)) ω).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    exact thresholdMatrix_symmetric hardThreshold
      (fun _ _ => 2 * (r + s ^ 2)) (sampleCovariance X ω)
      (fun _ _ => rfl) (sampleCovariance_symmetric X ω) j i
  have hε : 0 ≤ 3 * ((2 * (r + s ^ 2)) ^ (1 - q) * m) := by positivity
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | 3 * ((2 * (r + s ^ 2)) ^ (1 - q) * m) <
      ‖thresholdSampleCovariance X (2 * (r + s ^ 2)) ω - Sigma‖}) ?_)
    (threshold_sampleCovariance_tail hn X Sigma hXm hInd hKpos hK hmean hcov hr hs hq0 hq1 hm0 hm)
  intro ω hω
  by_contra hbad
  exact hω (inverse_stability hA (hB ω) hκ hε hsmall hc (le_of_not_gt hbad))

end PoetFormal
