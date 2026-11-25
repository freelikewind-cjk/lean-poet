import PoetFormal.PrefactorConfidence
import PoetFormal.OuterBlockAsymptotic

/-! # The direct prefactor route retains the original POET dimension growth -/

open Filter Asymptotics MeasureTheory
open scoped Topology
namespace PoetFormal
noncomputable section

theorem poet_product_exponent_four_le {ru rf : ℝ} (hu : 0 < ru) (hf : 0 < rf) :
    4 * poetProductTailExponent ru rf ≤ ru ∧ 4 * poetProductTailExponent ru rf ≤ rf := by
  have hd : 0 < 4 / ru + 4 / rf + 1 := by positivity
  have heu : ru * (4 / ru) = 4 := by field_simp
  have hef : rf * (4 / rf) = 4 := by field_simp
  change 4 / (4 / ru + 4 / rf + 1) ≤ ru ∧ 4 / (4 / ru + 4 / rf + 1) ≤ rf
  constructor
  · apply (div_le_iff₀ hd).mpr
    have h := mul_nonneg hu.le (show 0 ≤ 4 / rf by positivity)
    nlinarith only [heu, h, hu]
  · apply (div_le_iff₀ hd).mpr
    have h := mul_nonneg hf.le (show 0 ≤ 4 / ru by positivity)
    nlinarith only [hef, h, hf]

theorem prefactor_poet_growth_margin {ru rf rm : ℝ} (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) :
    2 * (1 + rm / poetProductTailExponent ru rf + rm) * (poetDimensionExponent ru rf rm / 6) < rm := by
  have hden : 0 < 3 / ru + (3 / 2) / rf + 1 / rm + 1 := by positivity
  have hru : 0 < 1 / ru := by positivity
  have hrf : 0 < 1 / rf := by positivity
  have hcancel : rm * (1 / rm) = 1 := by field_simp
  simp only [poetProductTailExponent, poetDimensionExponent, div_inv_eq_mul]
  have heq : 2 * (1 + rm * (4 / ru + 4 / rf + 1) + rm) *
      ((3 / ru + (3 / 2) / rf + 1 / rm + 1)⁻¹ / 6) =
      (1 + rm * (4 / ru + 4 / rf + 1) + rm) / (3 * (3 / ru + (3 / 2) / rf + 1 / rm + 1)) := by
    field_simp
    ring
  rw [heq, div_lt_iff₀ (by positivity : 0 < 3 * (3 / ru + (3 / 2) / rf + 1 / rm + 1))]
  simp only [div_eq_mul_inv] at *
  nlinarith only [mul_pos hm hru, mul_pos hm hrf, hm, hcancel]

theorem prefactor_poet_block_gate {N : ℕ → ℕ} {y : ℕ → ℝ} {ru rf rm c ct : ℝ}
    (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) (hN : Tendsto N atTop atTop)
    (hy : y =o[atTop] (fun n => (N n : ℝ) ^ (poetDimensionExponent ru rf rm / 6)))
    (hy1 : ∀ᶠ n in atTop, 1 ≤ y n) :
    ∀ᶠ n in atTop, 2 * (prefactorBlockLength c rm ct (N n) (y n) : ℝ) ^
      (1 + rm / poetProductTailExponent ru rf + rm) ≤ Real.sqrt (N n) := by
  have ht := poetProductTailExponent_pos hu hf
  have hg := poetDimensionExponent_pos hu hf hm
  exact outerLogBlock_gate_eventually hN hm (outerBlockMultiplier_one_le _ _)
    (show 0 < 1 + rm / poetProductTailExponent ru rf + rm by positivity)
    (show 0 < poetDimensionExponent ru rf rm / 6 by positivity)
    (prefactor_poet_growth_margin hu hf hm) hy hy1

theorem prefactor_poet_confidence_eventually {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, ℤ → Ω n → ℝ) {K ru rf rm c ct : ℝ}
    (hK : 0 ≤ K) (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) (hc : 0 < c) (hct : 0 < ct)
    (hs : ∀ n, Mixing.IsStrictlyStationary (X n) (μ n))
    (hX : ∀ n z, Measurable (X n z)) (hz : ∀ n z, (∫ ω, X n z ω ∂μ n) = 0)
    (htail : ∀ n z x, 0 < x → μ n {ω | x < |X n z ω|} ≤
      ENNReal.ofReal (K * Real.exp (-ct * x ^ poetProductTailExponent ru rf)))
    (hmix : ∀ n (k : ℕ), 0 < k → Mixing.alphaMixCoeff (μ n) (Mixing.pastSigma (X n) 0)
      (Mixing.futureSigma (X n) k) ≤ Real.exp (-c * (k : ℝ) ^ rm))
    {N : ℕ → ℕ} {y : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hy : y =o[atTop] (fun n => (N n : ℝ) ^ (poetDimensionExponent ru rf rm / 6)))
    (hy1 : ∀ᶠ n in atTop, 1 ≤ y n) :
    ∀ᶠ n in atTop,
      μ n {ω | (6 + 2 * prefactorTailL4 K ct (poetProductTailExponent ru rf) * Real.sqrt K) *
        outerGaussianRadius (N n) (y n) < |∑ k ∈ Finset.range (N n), X n k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-y n /
        (8 * prefactorVarianceBudget K c rm ct (poetProductTailExponent ru rf) + 8)) +
        (40 + K) * Real.exp (-y n)) := by
  have hgate := prefactor_poet_block_gate (c := c) (ct := ct) hu hf hm hN hy hy1
  filter_upwards [hgate, hy1, hN.eventually (eventually_ge_atTop 1)] with n hg hy' hn
  exact prefactor_confidence_tail (hs n) (hX n) (hz n) hK hc hm hct (poetProductTailExponent_pos hu hf)
    (htail n) (hmix n) hn hy' hg

end
end PoetFormal
