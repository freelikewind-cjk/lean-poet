import PoetFormal.TailMoments
import PoetFormal.FactorTemporal
import PoetFormal.FactorCrossMoments

/-! # POET temporal and cross-term bounds from the original marginal tails

The temporal bound uses the actual joint-process mixing and marginal tails
of Assumptions 3.2(i),(iii) and 3.3. It does not assume a moment or covariance
rate. These are components of C.8, not the full factor-recovery theorem.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

def sourceTemporalConstant (b r c q : ℝ) : ℝ :=
  ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget (b ^ r)⁻¹ r) c q k

/-- C.5: a uniform column sum bound, with the original marginal-tail
parameters. The constant does not depend on the dimension or time window. -/
theorem temporal_covariance_sum_of_source {E : Type*} [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (u : Fin p → E → ℝ) (hu : ∀ i, Measurable (u i)) (hp : 0 < p)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hzero : ∀ i s, ∫ ω, u i (Z s ω) ∂μ = 0)
    {b r c q : ℝ} (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hq : 0 < q)
    (htail : ∀ i s (x : ℝ), 0 < x → μ {ω | x < |u i (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / b) ^ r)))
    (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
      (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤
      Real.exp (-c * (n : ℝ) ^ q)) (t : Fin T) :
    ∑ s : Fin T, |meanResidualGram μ
      (processWindow (fun i s ω => u i (Z s ω)) T) s t| ≤ sourceTemporalConstant b r c q := by
  have hL4 i s := memLp_four_of_source_tail ((hu i).comp (hZ s)) hb hr (htail i s)
  apply temporal_covariance_sum_bound μ _ hp
    (fun i => hstat.comp hZ (hu i)) (fun i s => (hu i).comp (hZ s))
    hzero (fun i s => (hL4 i s).1) (tailL4Budget_nonneg _ _) (fun i s => (hL4 i s).2)
    hc hq _ t
  intro i
  apply Mixing.mixing_bound_of_positive_lags _ hq
  intro n hn
  exact (Mixing.alpha_process_comp_le Z (hu i) n).trans (hmix n hn)

/-- C.8(i), with no assumed L4 or covariance-summability premise. The actual
PCA estimate is allowed to use the same observations as the residual process. -/
theorem pca_temporal_bound_of_source {E : Type*} [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (u : Fin p → E → ℝ) (hu : ∀ i, Measurable (u i)) (hp : 0 < p)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hzero : ∀ i s, ∫ ω, u i (Z s ω) ∂μ = 0)
    {b r c q : ℝ} (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hq : 0 < q)
    (htail : ∀ i s (x : ℝ), 0 < x → μ {ω | x < |u i (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / b) ^ r)))
    (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
      (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤
      Real.exp (-c * (n : ℝ) ^ q))
    (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) (hT : 0 < T) (t : Fin T) :
    ‖pcaWeightedColumn Y hK (fun s => meanResidualGram μ
      (processWindow (fun i s ω => u i (Z s ω)) T) s t)‖ ≤
      Real.sqrt ((K : ℝ) * sourceTemporalConstant b r c q ^ 2 / (T : ℝ)) := by
  apply pca_temporal_column_bound Y hK hT _
    (tsum_nonneg fun k => Mixing.covarianceEnvelope_nonneg _ _ _ k)
  exact temporal_covariance_sum_of_source μ Z u hu hp hstat hZ hzero hb hr hc hq htail hmix t

/-- Finite-dimensional Cauchy-Schwarz, including the empty factor vector. -/
theorem euclidean_norm_four_le (x : EuclideanSpace ℝ (Fin K)) :
    ‖x‖ ^ 4 ≤ (K : ℝ) * ∑ i, x i ^ 4 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin K => x i ^ 2) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← pow_mul] at hcs
  norm_num only [show 2 * 2 = 4 by omega] at hcs
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, EuclideanSpace.real_norm_sq_eq]
  simpa only [mul_comm] using hcs

/-- Marginal factor tails control the fourth moment of the full factor
vector even when its coordinates are arbitrarily dependent. -/
theorem factor_fourth_moment_of_source (μ : Measure Ω)
    (F : Ω → EuclideanSpace ℝ (Fin K)) (hF : Measurable F)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (htail : ∀ i (x : ℝ), 0 < x → μ {ω | x < |F ω i|} ≤
      ENNReal.ofReal (Real.exp (-(x / b) ^ r))) :
    Integrable (fun ω => ‖F ω‖ ^ 4) μ ∧
      (∫ ω, ‖F ω‖ ^ 4 ∂μ) ≤ (K : ℝ) ^ 2 * tailFourthBudget (b ^ r)⁻¹ r := by
  have hi (i : Fin K) : Integrable (fun ω => F ω i ^ 4) μ ∧
      (∫ ω, F ω i ^ 4 ∂μ) ≤ tailFourthBudget (b ^ r)⁻¹ r :=
    fourth_moment_of_source_tail
      ((PiLp.continuous_apply 2 (fun _ : Fin K => ℝ) i).measurable.comp hF)
      hb hr (htail i)
  have hsum : Integrable (fun ω => (K : ℝ) * ∑ i, F ω i ^ 4) μ :=
    (integrable_finsetSum Finset.univ fun i _ => (hi i).1).const_mul _
  have hint : Integrable (fun ω => ‖F ω‖ ^ 4) μ := hsum.mono'
    (hF.norm.pow_const 4).aestronglyMeasurable
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖F ω‖ ^ 4 by positivity)]
      exact euclidean_norm_four_le (F ω))
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ ω, (K : ℝ) * ∑ i, F ω i ^ 4 ∂μ :=
      integral_mono hint hsum fun ω => euclidean_norm_four_le (F ω)
    _ = (K : ℝ) * ∑ i, ∫ ω, F ω i ^ 4 ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hi i).1)]
    _ ≤ (K : ℝ) * ∑ _i : Fin K, tailFourthBudget (b ^ r)⁻¹ r := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hi i).2) (Nat.cast_nonneg K)
    _ = _ := by simp; ring

/-- C.8(iii),(iv) from the source factor marginal tails and primitive
loading-weighted residual fourth moments of Assumption 3.4(iii). -/
theorem pca_factor_cross_tails_of_source
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Fin T → Ω → EuclideanSpace ℝ (Fin K))
    (hT : 0 < T) (hp : 0 < p) (hK : K ≤ T) (hF : ∀ t, Measurable (F t))
    {scale r MW a b : ℝ} (hs : 0 < scale) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (htail : ∀ t i (x : ℝ), 0 < x → μ {ω | x < |F t ω i|} ≤
      ENNReal.ofReal (Real.exp (-(x / scale) ^ r)))
    (hiW : ∀ t, Integrable (fun ω => ‖normalizedLoadingNoise B U t ω‖ ^ 4) μ)
    (hmW : ∀ t, ∫ ω, ‖normalizedLoadingNoise B U t ω‖ ^ 4 ∂μ ≤ MW) :
    (μ.real {ω | ∃ t, Real.sqrt ((K : ℝ) * (a * b * Real.sqrt T) / (p : ℝ)) <
      ‖pcaWeightedColumn (Y ω) hK (fun s => factorEta B F U s t ω)‖} ≤
        ((K : ℝ) ^ 2 * tailFourthBudget (scale ^ r)⁻¹ r) / a ^ 2 + MW / b ^ 2) ∧
    (μ.real {ω | ∃ t, Real.sqrt ((K : ℝ) * (a * b * Real.sqrt T) / (p : ℝ)) <
      ‖pcaWeightedColumn (Y ω) hK (fun s => factorXi B F U s t ω)‖} ≤
        ((K : ℝ) ^ 2 * tailFourthBudget (scale ^ r)⁻¹ r) / a ^ 2 + MW / b ^ 2) := by
  have hmoment t := factor_fourth_moment_of_source μ (F t) (hF t) hs hr (htail t)
  exact pca_factor_cross_tails μ Y U B F hT hp hK ha hb
    (fun t => (hmoment t).1) hiW (fun t => (hmoment t).2) hmW

end
end PoetFormal
