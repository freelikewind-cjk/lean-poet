import PoetFormal.CenteredProductConcentration
import PoetFormal.ProductSampling

/-! # Uniform actual sample-product bounds in the original POET growth range

The same joint source process supplies every coordinate. No independence of
coordinates, supplied estimator rate, or prefactor-one centered tail is assumed.
-/

open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology
namespace PoetFormal
noncomputable section

def productConfidenceScale (cx cy p : ℝ) : ℝ :=
  6 + 2 * prefactorTailL4 (productTailPrefactor cx cy p) (productTailCoefficient cx cy p) p *
    Real.sqrt (productTailPrefactor cx cy p)

def productConfidenceFailure (cx cy p c r y : ℝ) : ℝ :=
  4 * Real.exp (-y / (8 * prefactorVarianceBudget (productTailPrefactor cx cy p) c r
    (productTailCoefficient cx cy p) p + 8)) + (40 + productTailPrefactor cx cy p) * Real.exp (-y)

theorem productConfidenceScale_pos (cx cy p : ℝ) : 0 < productConfidenceScale cx cy p := by
  have h := prefactorTailL4_nonneg (productTailPrefactor_pos cx cy p).le
    (productTailCoefficient cx cy p) p
  unfold productConfidenceScale
  positivity

theorem productConfidenceFailure_pos (cx cy p c r y : ℝ) :
    0 < productConfidenceFailure cx cy p c r y := by
  have h := productTailPrefactor_pos cx cy p
  unfold productConfidenceFailure
  positivity

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

theorem centeredProductProcess_sum_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → E} {a b : ℕ} {u : Fin a → E → ℝ} {v : Fin b → E → ℝ}
    (hs : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ z, Measurable (Z z))
    (hu : ∀ i, Measurable (u i)) (hv : ∀ j, Measurable (v j))
    {N : ℕ} (hN : 0 < N) (ω : Ω) (i : Fin a) (j : Fin b) :
    (∑ k ∈ Finset.range N, centeredProductProcess μ Z (u i) (v j) k ω) =
      (N : ℝ) * sampleProductError μ Z u v N ω i j := by
  rw [sampleProductError_eq μ Z u v hs hZ hu hv hN]
  simp only [centeredProductProcess, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => u i (Z k ω) * v j (Z k ω))]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem sampleProductError_uniform_confidence (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → E} {a b : ℕ} {u : Fin a → E → ℝ} {v : Fin b → E → ℝ}
    (hs : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ z, Measurable (Z z))
    (hu : ∀ i, Measurable (u i)) (hv : ∀ j, Measurable (v j))
    {cx cy rx ry p c r : ℝ} (hcx : 0 < cx) (hcy : 0 < cy) (hp : 0 < p)
    (hpx : 2 * p ≤ rx) (hpy : 2 * p ≤ ry) (hc : 0 < c) (hr : 0 < r)
    (htu : ∀ i z s, 0 < s → μ {ω | s < |u i (Z z ω)|} ≤ ENNReal.ofReal (Real.exp (-cx * s ^ rx)))
    (htv : ∀ j z s, 0 < s → μ {ω | s < |v j (Z z ω)|} ≤ ENNReal.ofReal (Real.exp (-cy * s ^ ry)))
    (hmix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma Z 0) (Mixing.futureSigma Z k) ≤
      Real.exp (-c * (k : ℝ) ^ r))
    {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 1 ≤ y)
    (hsize : 2 * (prefactorBlockLength c r (productTailCoefficient cx cy p) N y : ℝ) ^
      (1 + r / p + r) ≤ Real.sqrt N) :
    μ {ω | ∃ i j, productConfidenceScale cx cy p * outerGaussianRadius N y / N <
      |sampleProductError μ Z u v N ω i j|} ≤
      (a : ℝ≥0∞) * b * ENNReal.ofReal (productConfidenceFailure cx cy p c r y) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let A (i : Fin a) (j : Fin b) : Set Ω :=
    {ω | productConfidenceScale cx cy p * outerGaussianRadius N y / N <
      |sampleProductError μ Z u v N ω i j|}
  have hentry (i : Fin a) (j : Fin b) : μ (A i j) ≤
      ENNReal.ofReal (productConfidenceFailure cx cy p c r y) := by
    have ht := centered_product_sum_confidence μ hs hZ (hu i) (hv j) hcx hcy hp hpx hpy hc hr
      (htu i) (htv j) hmix hN hy hsize
    apply (measure_mono (t := {ω | productConfidenceScale cx cy p * outerGaussianRadius N y <
      |∑ k ∈ Finset.range N, centeredProductProcess μ Z (u i) (v j) k ω|}) ?_).trans ht
    intro ω hω
    change productConfidenceScale cx cy p * outerGaussianRadius N y / N <
      |sampleProductError μ Z u v N ω i j| at hω
    change productConfidenceScale cx cy p * outerGaussianRadius N y <
      |∑ k ∈ Finset.range N, centeredProductProcess μ Z (u i) (v j) k ω|
    rw [centeredProductProcess_sum_eq μ hs hZ hu hv hN ω i j, abs_mul, abs_of_pos hn]
    exact (div_lt_iff₀ hn).mp hω |>.trans_le (by rw [mul_comm])
  have heq : {ω | ∃ i j, productConfidenceScale cx cy p * outerGaussianRadius N y / N <
      |sampleProductError μ Z u v N ω i j|} = ⋃ i, ⋃ j, A i j := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
  rw [heq]
  apply (measure_iUnion_fintype_le μ _).trans
  calc
    ∑ i, μ (⋃ j, A i j) ≤ ∑ i : Fin a, ∑ j : Fin b,
        ENNReal.ofReal (productConfidenceFailure cx cy p c r y) :=
      Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le μ _).trans
        (Finset.sum_le_sum fun j _ => hentry i j)
    _ = _ := by simp [mul_assoc]

theorem sampleProductError_poet_confidence_eventually
    {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {a b N : ℕ → ℕ} (Z : ∀ n, ℤ → Ω n → E n)
    (u : ∀ n, Fin (a n) → E n → ℝ) (v : ∀ n, Fin (b n) → E n → ℝ)
    (hs : ∀ n, Mixing.IsStrictlyStationary (Z n) (μ n)) (hZ : ∀ n z, Measurable (Z n z))
    (hu : ∀ n i, Measurable (u n i)) (hv : ∀ n j, Measurable (v n j))
    {cx cy rx ry ru rf rm c : ℝ} (hcx : 0 < cx) (hcy : 0 < cy)
    (hru : 0 < ru) (hrf : 0 < rf) (hrm : 0 < rm) (hc : 0 < c)
    (hpx : 2 * poetProductTailExponent ru rf ≤ rx) (hpy : 2 * poetProductTailExponent ru rf ≤ ry)
    (htu : ∀ n i z s, 0 < s → μ n {ω | s < |u n i (Z n z ω)|} ≤ ENNReal.ofReal (Real.exp (-cx * s ^ rx)))
    (htv : ∀ n j z s, 0 < s → μ n {ω | s < |v n j (Z n z ω)|} ≤ ENNReal.ofReal (Real.exp (-cy * s ^ ry)))
    (hmix : ∀ n (k : ℕ), 0 < k → Mixing.alphaMixCoeff (μ n) (Mixing.pastSigma (Z n) 0)
      (Mixing.futureSigma (Z n) k) ≤ Real.exp (-c * (k : ℝ) ^ rm))
    {y : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hy : y =o[atTop] (fun n => (N n : ℝ) ^ (poetDimensionExponent ru rf rm / 6)))
    (hy1 : ∀ᶠ n in atTop, 1 ≤ y n) :
    ∀ᶠ n in atTop,
      μ n {ω | ∃ i j, productConfidenceScale cx cy (poetProductTailExponent ru rf) *
        outerGaussianRadius (N n) (y n) / N n < |sampleProductError (μ n) (Z n) (u n) (v n) (N n) ω i j|} ≤
      (a n : ℝ≥0∞) * b n * ENNReal.ofReal (productConfidenceFailure cx cy (poetProductTailExponent ru rf) c rm (y n)) := by
  have hg := prefactor_poet_block_gate (c := c) (ct := productTailCoefficient cx cy (poetProductTailExponent ru rf))
    hru hrf hrm hN hy hy1
  filter_upwards [hg, hy1, hN.eventually (eventually_ge_atTop 1)] with n hgate hy' hn
  exact sampleProductError_uniform_confidence (μ n) (hs n) (hZ n) (hu n) (hv n) hcx hcy
    (poetProductTailExponent_pos hru hrf) hpx hpy hc hrm (htu n) (htv n) (hmix n) hn hy' hgate

end
end PoetFormal
