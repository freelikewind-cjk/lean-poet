import PoetFormal.OuterBlockAsymptotic

/-! # Scalar source concentration throughout the original POET growth range

This scalar endpoint retains the prefactor-one tail assumption. It must not
be advertised as C.3 until the centered-product tail bridge and coordinate
union bounds have been supplied.
-/

open Filter Asymptotics MeasureTheory
open scoped Topology
namespace PoetFormal
noncomputable section

theorem poet_product_geometric_condition {ru rf rm : ℝ}
    (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) :
    ((1 / 2 : ℝ) / 2) ^ (rm / poetProductTailExponent ru rf - rm) ≤ 2 := by
  have ha : 0 ≤ rm / poetProductTailExponent ru rf - rm := by
    simp only [poetProductTailExponent, div_inv_eq_mul]
    have hp : 0 ≤ rm * (4 / ru + 4 / rf) := by positivity
    nlinarith only [hp]
  exact (Real.rpow_le_one (by norm_num) (by norm_num) ha).trans (by norm_num)

theorem poet_original_growth_block_gate {N : ℕ → ℕ} {y : ℕ → ℝ}
    {ru rf rm c ct : ℝ} (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm)
    (hN : Tendsto N atTop atTop)
    (hy : y =o[atTop] (fun n => (N n : ℝ) ^ (poetDimensionExponent ru rf rm / 6)))
    (hy1 : ∀ᶠ n in atTop, 1 ≤ y n) :
    ∀ᶠ n in atTop, 2 * (outerSourceBlockLength (1 / 2) c rm ct (N n) (y n) : ℝ) ^
      (1 + rm / poetProductTailExponent ru rf) ≤ Real.sqrt (N n) := by
  have ht := poetProductTailExponent_pos hu hf
  have hg := poetDimensionExponent_pos hu hf hm
  exact outerLogBlock_gate_eventually hN hm (outerBlockMultiplier_one_le _ _)
    (show 0 < 1 + rm / poetProductTailExponent ru rf by positivity)
    (show 0 < poetDimensionExponent ru rf rm / 6 by positivity)
    (poet_original_growth_margin hu hf hm) hy hy1

theorem poet_scalar_confidence_eventually {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, ℤ → Ω n → ℝ) {ru rf rm c ct : ℝ}
    (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) (hc : 0 < c) (hct : 0 < ct)
    (hs : ∀ n, Mixing.IsStrictlyStationary (X n) (μ n))
    (hX : ∀ n z, Measurable (X n z)) (hz : ∀ n z, (∫ ω, X n z ω ∂μ n) = 0)
    (htail : ∀ n z x, 0 < x →
      μ n {ω | x < |X n z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ poetProductTailExponent ru rf)))
    (hmix : ∀ n (k : ℕ), 0 < k → Mixing.alphaMixCoeff (μ n) (Mixing.pastSigma (X n) 0)
      (Mixing.futureSigma (X n) k) ≤ Real.exp (-c * (k : ℝ) ^ rm))
    {N : ℕ → ℕ} {y : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hy : y =o[atTop] (fun n => (N n : ℝ) ^ (poetDimensionExponent ru rf rm / 6)))
    (hy1 : ∀ᶠ n in atTop, 1 ≤ y n) :
    ∀ᶠ n in atTop,
      μ n {ω | (2 + 4 * outerClipCoefficient (1 / 2) rm (poetProductTailExponent ru rf) +
        2 * tailL4Budget ct (poetProductTailExponent ru rf)) * outerGaussianRadius (N n) (y n) <
        |∑ k ∈ Finset.range (N n), X n k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-y n /
        (8 * cantorAmplitudeRateConstant (1 / 2) c rm ct (poetProductTailExponent ru rf) ^ 2 +
          4 * cantorScaleRateConstant (1 / 2) c rm ct (poetProductTailExponent ru rf))) +
        (32 * outerClipCoefficient (1 / 2) rm (poetProductTailExponent ru rf) + 9) * Real.exp (-y n)) := by
  have hgate := poet_original_growth_block_gate (c := c) (ct := ct) hu hf hm hN hy hy1
  filter_upwards [hgate, hy1, hN.eventually (eventually_ge_atTop 1)] with n hg hy' hn
  exact outerSource_confidence_tail (μ n) (hs n) (hX n) (hz n) (by norm_num) (by norm_num)
    hc hm hct (poetProductTailExponent_pos hu hf) (poet_product_geometric_condition hu hf hm)
    (poet_product_scale_positive hu hf hm) (htail n) (hmix n) hn hy' hg

end
end PoetFormal
