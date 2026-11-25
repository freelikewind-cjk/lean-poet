import PoetFormal.SourceTheorem
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator Topology

noncomputable section
namespace PoetFormal

/-- `Z = O_P(rate)` on possibly different probability spaces: for each failure
budget, one constant controls the normalized error eventually. -/
def IsBigOInProbability {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (μ : ∀ t, Measure (Ω t)) (Z : ∀ t, Ω t → ℝ) (rate : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ t in atTop, (μ t).real {ω | C * rate t < |Z t ω|} ≤ δ

/-- Explicit tail definition of convergence to zero in probability. -/
def ConvergesToZeroInProbability {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (μ : ∀ t, Measure (Ω t)) (Z : ∀ t, Ω t → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun t => (μ t).real {ω | ε < |Z t ω|}) atTop (𝓝 0)

theorem logarithmic_failure_tendsto {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun t => 4 / (p t : ℝ) ^ 2) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hp)
  simpa only [Function.comp_def, div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero] using
    (hi.pow 2).const_mul 4

theorem isBigOInProbability_of_tail {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (μ : ∀ t, Measure (Ω t)) (Z : ∀ t, Ω t → ℝ) (rate bound : ℕ → ℝ)
    {C : ℝ} (hC : 0 < C)
    (htail : ∀ᶠ t in atTop, (μ t).real {ω | C * rate t < |Z t ω|} ≤ bound t)
    (hbound : Tendsto bound atTop (𝓝 0)) : IsBigOInProbability μ Z rate := by
  intro δ hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [htail, hbound.eventually_le_const hδ] with t ht hb
  exact ht.trans hb

theorem convergenceInProbability_of_tail {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (μ : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (μ t)]
    (Z : ∀ t, Ω t → ℝ) (radius bound : ℕ → ℝ)
    (htail : ∀ᶠ t in atTop, (μ t).real {ω | radius t < |Z t ω|} ≤ bound t)
    (hradius : Tendsto radius atTop (𝓝 0))
    (hbound : Tendsto bound atTop (𝓝 0)) : ConvergesToZeroInProbability μ Z := by
  intro ε hε
  apply squeeze_zero' (Eventually.of_forall fun t => measureReal_nonneg) _ hbound
  filter_upwards [htail, hradius.eventually_le_const hε] with t ht hr
  apply (measureReal_mono (μ := μ t) (s₂ := {ω | radius t < |Z t ω|}) ?_).trans ht
  intro ω hω
  exact lt_of_le_of_lt hr hω

/-- Source assumptions, stored as data to make a triangular-array statement
readable. There is no estimator error or concentration assumption in this record. -/
structure GaussianCovarianceSamples (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) (n p : ℕ) (V : ℝ≥0) (q m : ℝ) where
  X : Fin n → Ω → Fin p → ℝ
  Sigma : Matrix (Fin p) (Fin p) ℝ
  measurable : ∀ k, Measurable (X k)
  independent : iIndepFun X μ
  gaussian : ∀ k, HasGaussianLaw (X k) μ
  mean_zero : ∀ k i, ∫ ω, X k ω i ∂μ = 0
  covariance : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j
  diagonal : ∀ i, Sigma i i ≤ V
  sparse : ∀ i, ∑ j, |Sigma i j| ^ q ≤ m

namespace GaussianCovarianceSamples
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n p : ℕ} {V : ℝ≥0} {q m : ℝ}

def estimate (G : GaussianCovarianceSamples Ω μ n p V q m) (M : ℝ) (ω : Ω) :=
  sourceThresholdCovariance G.X (M * sqrt (log (p : ℝ) / n)) ω

def error (G : GaussianCovarianceSamples Ω μ n p V q m) (M : ℝ) (ω : Ω) : ℝ :=
  ‖G.estimate M ω - G.Sigma‖

def inverseError (G : GaussianCovarianceSamples Ω μ n p V q m) (M : ℝ) (ω : Ω) : ℝ :=
  ‖(G.estimate M ω)⁻¹ - G.Sigma⁻¹‖

theorem population_isHermitian (G : GaussianCovarianceSamples Ω μ n p V q m) (hn : 0 < n) :
    G.Sigma.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  rw [← G.covariance ⟨0, hn⟩ j i, ← G.covariance ⟨0, hn⟩ i j]
  congr 1; funext ω; exact mul_comm _ _

theorem estimate_isHermitian (G : GaussianCovarianceSamples Ω μ n p V q m) (M : ℝ) (ω : Ω) :
    (G.estimate M ω).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  exact thresholdMatrix_symmetric inclusiveHardThreshold
    (fun _ _ => M * sqrt (log (p : ℝ) / n)) (sampleCovariance G.X ω)
    (fun _ _ => rfl) (sampleCovariance_symmetric G.X ω) j i

theorem log_tail [IsProbabilityMeasure μ]
    (G : GaussianCovarianceSamples Ω μ n p V q m) (hn : 0 < n) (hp : 1 ≤ p)
    (hV : 0 < V) {M : ℝ}
    (hM : 2 * thresholdRateConstant (2 * sqrt (2 * (V : ℝ))) ≤ M)
    (hregime : 4 * log (p : ℝ) ≤ n) (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 ≤ m) :
    μ.real {ω | (3 * M ^ (1 - q)) * (m * (log (p : ℝ) / n) ^ ((1 - q) / 2)) <
      |G.error M ω|} ≤ 4 / (p : ℝ) ^ 2 := by
  simpa only [error, estimate, abs_norm] using
    gaussian_source_covariance_log_tail hn hp G.X G.Sigma G.measurable G.independent G.gaussian
      hV G.mean_zero G.covariance G.diagonal hM hregime hq0 hq1 hm G.sparse

end GaussianCovarianceSamples

theorem GaussianCovarianceSamples.inverse_good_of_error
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {V : ℝ≥0} {q m M κ ε : ℝ}
    (G : GaussianCovarianceSamples Ω μ n p V q m) (hn : 0 < n)
    (hκ : 0 < κ) (hc : Coercive G.Sigma κ) (hε : 0 ≤ ε) (hsmall : ε ≤ κ / 2)
    (ω : Ω) (he : G.error M ω ≤ ε) :
    (G.estimate M ω).PosDef ∧ IsUnit (G.estimate M ω) ∧
      G.inverseError M ω ≤ 2 * ε / κ ^ 2 := by
  have hs := inverse_stability (G.population_isHermitian hn) (G.estimate_isHermitian M ω)
    hκ hε (by linarith) hc he
  refine ⟨hs.2.1, hs.2.2.2.1, hs.2.2.2.2.trans ?_⟩
  apply (div_le_div_iff₀ (mul_pos hκ (by linarith)) (sq_pos_of_pos hκ)).mpr
  have h := mul_nonneg hε (mul_nonneg hκ.le (show 0 ≤ κ - 2 * ε by linarith))
  nlinarith

theorem eventually_log_regime {p : ℕ → ℕ}
    (hratio : Tendsto (fun t => log (p t : ℝ) / (t + 1 : ℕ)) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, 4 * log (p t : ℝ) ≤ (t + 1 : ℕ) := by
  filter_upwards [hratio.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
  have hn : (0 : ℝ) < (t + 1 : ℕ) := by positivity
  have h := (div_le_iff₀ hn).mp ht
  linarith

/-- Bickel–Levina Theorem 1, approximate sparsity, in the explicit
high-dimensional regime p → ∞. The threshold constant is fixed, not retuned
for each probability budget. The sample size is t+1, so no zero-size sample occurs. -/
theorem gaussian_source_covariance_isBigO
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (μ : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (μ t)]
    {p : ℕ → ℕ} {m : ℕ → ℝ} {V : ℝ≥0} {q M : ℝ}
    (G : ∀ t, GaussianCovarianceSamples (Ω t) (μ t) (t + 1) (p t) V q (m t))
    (hV : 0 < V) (hq0 : 0 < q) (hq1 : q < 1) (hm : ∀ t, 0 ≤ m t)
    (hM : 2 * thresholdRateConstant (2 * sqrt (2 * (V : ℝ))) ≤ M)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun t => log (p t : ℝ) / (t + 1 : ℕ)) atTop (𝓝 0)) :
    IsBigOInProbability μ (fun t => (G t).error M)
      (fun t => m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2)) := by
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have hMpos : 0 < M := by
    linarith [thresholdRateConstant_pos (show 0 < 2 * sqrt (2 * (V : ℝ)) by positivity)]
  apply isBigOInProbability_of_tail μ _ _ (fun t => 4 / (p t : ℝ) ^ 2)
    (show 0 < 3 * M ^ (1 - q) by positivity) _ (logarithmic_failure_tendsto hp)
  filter_upwards [hp.eventually_ge_atTop 1, eventually_log_regime hratio] with t hpt hreg
  exact (G t).log_tail (Nat.succ_pos t) hpt hV hM hreg hq0 hq1 (hm t)

/-- Consistency additionally requires the full sparse rate to vanish; the
condition log p/n → 0 alone does not control a growing sparsity radius. -/
theorem gaussian_source_covariance_consistent
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (μ : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (μ t)]
    {p : ℕ → ℕ} {m : ℕ → ℝ} {V : ℝ≥0} {q M : ℝ}
    (G : ∀ t, GaussianCovarianceSamples (Ω t) (μ t) (t + 1) (p t) V q (m t))
    (hV : 0 < V) (hq0 : 0 < q) (hq1 : q < 1) (hm : ∀ t, 0 ≤ m t)
    (hM : 2 * thresholdRateConstant (2 * sqrt (2 * (V : ℝ))) ≤ M)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun t => log (p t : ℝ) / (t + 1 : ℕ)) atTop (𝓝 0))
    (hrate : Tendsto (fun t => m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2))
      atTop (𝓝 0)) : ConvergesToZeroInProbability μ (fun t => (G t).error M) := by
  apply convergenceInProbability_of_tail μ _
    (fun t => (3 * M ^ (1 - q)) * (m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2)))
    (fun t => 4 / (p t : ℝ) ^ 2) _ _ (logarithmic_failure_tendsto hp)
  · filter_upwards [hp.eventually_ge_atTop 1, eventually_log_regime hratio] with t hpt hreg
    exact (G t).log_tail (Nat.succ_pos t) hpt hV hM hreg hq0 hq1 (hm t)
  · simpa using hrate.const_mul (3 * M ^ (1 - q))

/-- Eventual inverse tail, including existence and positive definiteness of
the estimated inverse. This prevents Lean's totalized singular inverse from
being mistaken for a statistically meaningful inverse. -/
theorem gaussian_source_inverse_eventually
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (μ : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (μ t)]
    {p : ℕ → ℕ} {m : ℕ → ℝ} {V : ℝ≥0} {q M κ : ℝ}
    (G : ∀ t, GaussianCovarianceSamples (Ω t) (μ t) (t + 1) (p t) V q (m t))
    (hV : 0 < V) (hq0 : 0 < q) (hq1 : q < 1) (hm : ∀ t, 0 ≤ m t)
    (hM : 2 * thresholdRateConstant (2 * sqrt (2 * (V : ℝ))) ≤ M)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun t => log (p t : ℝ) / (t + 1 : ℕ)) atTop (𝓝 0))
    (hrate : Tendsto (fun t => m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2))
      atTop (𝓝 0))
    (hκ : 0 < κ) (hc : ∀ t, Coercive (G t).Sigma κ) :
    ∀ᶠ t in atTop, (μ t).real {ω | ¬ ((G t).estimate M ω).PosDef ∨
      ¬ IsUnit ((G t).estimate M ω) ∨
      ((2 / κ ^ 2) * (3 * M ^ (1 - q))) *
        (m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2)) <
          |(G t).inverseError M ω|} ≤ 4 / (p t : ℝ) ^ 2 := by
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have hMpos : 0 < M := by
    linarith [thresholdRateConstant_pos (show 0 < 2 * sqrt (2 * (V : ℝ)) by positivity)]
  have heps : Tendsto (fun t => (3 * M ^ (1 - q)) *
      (m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2))) atTop (𝓝 0) := by
    simpa using hrate.const_mul (3 * M ^ (1 - q))
  filter_upwards [hp.eventually_ge_atTop 1, eventually_log_regime hratio,
    heps.eventually_le_const (half_pos hκ)] with t hpt hreg hsmall
  apply le_trans (measureReal_mono (μ := μ t) (s₂ := {ω |
    (3 * M ^ (1 - q)) * (m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2)) <
      |(G t).error M ω|}) ?_)
    ((G t).log_tail (Nat.succ_pos t) hpt hV hM hreg hq0 hq1 (hm t))
  intro ω hω
  by_contra hbad
  have hlog : 0 ≤ log (p t : ℝ) := log_nonneg (by exact_mod_cast hpt)
  have hmt := hm t
  have he : |(G t).error M ω| ≤ (3 * M ^ (1 - q)) *
      (m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2)) := le_of_not_gt hbad
  have hgood := (G t).inverse_good_of_error (M := M) (Nat.succ_pos t) hκ (hc t)
    (show 0 ≤ (3 * M ^ (1 - q)) *
      (m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2)) by positivity)
    hsmall ω (by simpa only [GaussianCovarianceSamples.error, abs_norm] using he)
  rcases hω with hω | hω | hω
  · exact hω hgood.1
  · exact hω hgood.2.1
  · have hbound := hgood.2.2
    rw [GaussianCovarianceSamples.inverseError, abs_norm] at hω
    dsimp [GaussianCovarianceSamples.inverseError] at hbound
    apply not_lt_of_ge _ hω
    convert hbound using 1; ring

/-- Inverse part of the high-dimensional source theorem, with the explicitly
needed vanishing sparse-rate and uniform positive eigenvalue lower bound. -/
theorem gaussian_source_inverse_isBigO_and_consistent
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (μ : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (μ t)]
    {p : ℕ → ℕ} {m : ℕ → ℝ} {V : ℝ≥0} {q M κ : ℝ}
    (G : ∀ t, GaussianCovarianceSamples (Ω t) (μ t) (t + 1) (p t) V q (m t))
    (hV : 0 < V) (hq0 : 0 < q) (hq1 : q < 1) (hm : ∀ t, 0 ≤ m t)
    (hM : 2 * thresholdRateConstant (2 * sqrt (2 * (V : ℝ))) ≤ M)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun t => log (p t : ℝ) / (t + 1 : ℕ)) atTop (𝓝 0))
    (hrate : Tendsto (fun t => m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2))
      atTop (𝓝 0))
    (hκ : 0 < κ) (hc : ∀ t, Coercive (G t).Sigma κ) :
    IsBigOInProbability μ (fun t => (G t).inverseError M)
      (fun t => m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2)) ∧
    ConvergesToZeroInProbability μ (fun t => (G t).inverseError M) := by
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have hMpos : 0 < M := by
    linarith [thresholdRateConstant_pos (show 0 < 2 * sqrt (2 * (V : ℝ)) by positivity)]
  let C := (2 / κ ^ 2) * (3 * M ^ (1 - q))
  have hC : 0 < C := by dsimp [C]; positivity
  have htail : ∀ᶠ t in atTop, (μ t).real {ω | C *
      (m t * (log (p t : ℝ) / (t + 1 : ℕ)) ^ ((1 - q) / 2)) <
      |(G t).inverseError M ω|} ≤ 4 / (p t : ℝ) ^ 2 := by
    filter_upwards [gaussian_source_inverse_eventually μ G hV hq0 hq1 hm hM hp hratio
      hrate hκ hc] with t ht
    exact (measureReal_mono (fun _ h => Or.inr (Or.inr h))).trans ht
  refine ⟨isBigOInProbability_of_tail μ _ _ _ hC htail (logarithmic_failure_tendsto hp), ?_⟩
  apply convergenceInProbability_of_tail μ _ _ _ htail _ (logarithmic_failure_tendsto hp)
  simpa using hrate.const_mul C

end PoetFormal
