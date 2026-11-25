import PoetFormal.ProductPrefactorTail
import PoetFormal.PrefactorConfidence
import PoetFormal.PrefactorGrowth

/-! # Actual centered coordinate-product concentration from joint source data

Both coordinates are observed on the same stationary mixing process. Their
product tail, centering, stationarity and mixing are all derived here.
-/

open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology
namespace PoetFormal
noncomputable section

def productTailCoefficient (cx cy p : ℝ) : ℝ := min cx cy / 2 ^ p
def productTailPrefactor (cx cy p : ℝ) : ℝ :=
  (4 * Real.exp (min cx cy) + 1) * Real.exp (min cx cy * (prefactorTailL4 (4 * Real.exp (min cx cy)) (min cx cy) p) ^ p)

theorem productTailCoefficient_pos {cx cy : ℝ} (hx : 0 < cx) (hy : 0 < cy) (p : ℝ) :
    0 < productTailCoefficient cx cy p := div_pos (lt_min hx hy) (Real.rpow_pos_of_pos (by norm_num) _)

theorem productTailPrefactor_pos (cx cy p : ℝ) : 0 < productTailPrefactor cx cy p := by
  unfold productTailPrefactor
  positivity

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

def centeredProductProcess (Z : ℤ → Ω → E) (u v : E → ℝ) : ℤ → Ω → ℝ :=
  fun z ω => u (Z z ω) * v (Z z ω) - ∫ w, u (Z 0 w) * v (Z 0 w) ∂μ

omit [IsProbabilityMeasure μ] in
theorem product_process_mean_shift {Z : ℤ → Ω → E} {u v : E → ℝ}
    (hs : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ z, Measurable (Z z))
    (hu : Measurable u) (hv : Measurable v) (z : ℤ) :
    (∫ w, u (Z z w) * v (Z z w) ∂μ) = ∫ w, u (Z 0 w) * v (Z 0 w) ∂μ := by
  have h := (hs.comp hZ (hu.mul hv)).integral_shift (fun z => (hu.mul hv).comp (hZ z)) 0 z
  simpa only [zero_add, Pi.mul_apply] using h

theorem centered_product_process_tail {Z : ℤ → Ω → E} {u v : E → ℝ}
    (hs : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ z, Measurable (Z z))
    (hu : Measurable u) (hv : Measurable v)
    {cx cy rx ry p : ℝ} (hcx : 0 < cx) (hcy : 0 < cy) (hp : 0 < p)
    (hpx : 2 * p ≤ rx) (hpy : 2 * p ≤ ry)
    (htu : ∀ z s, 0 < s → μ {ω | s < |u (Z z ω)|} ≤ ENNReal.ofReal (Real.exp (-cx * s ^ rx)))
    (htv : ∀ z s, 0 < s → μ {ω | s < |v (Z z ω)|} ≤ ENNReal.ofReal (Real.exp (-cy * s ^ ry))) :
    ∀ z s, 0 < s → μ {ω | s < |centeredProductProcess μ Z u v z ω|} ≤
      ENNReal.ofReal (productTailPrefactor cx cy p * Real.exp (-productTailCoefficient cx cy p * s ^ p)) := by
  intro z s hs'
  have h := centered_product_from_marginal_tails (hu.comp (hZ z)) (hv.comp (hZ z))
    hcx hcy hp hpx hpy (htu z) (htv z) s hs'
  simp only [Function.comp_def] at h
  rw [product_process_mean_shift μ hs hZ hu hv z] at h
  exact h

theorem centered_product_sum_confidence {Z : ℤ → Ω → E} {u v : E → ℝ}
    (hs : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ z, Measurable (Z z))
    (hu : Measurable u) (hv : Measurable v)
    {cx cy rx ry p c r : ℝ} (hcx : 0 < cx) (hcy : 0 < cy) (hp : 0 < p)
    (hpx : 2 * p ≤ rx) (hpy : 2 * p ≤ ry) (hc : 0 < c) (hr : 0 < r)
    (htu : ∀ z s, 0 < s → μ {ω | s < |u (Z z ω)|} ≤ ENNReal.ofReal (Real.exp (-cx * s ^ rx)))
    (htv : ∀ z s, 0 < s → μ {ω | s < |v (Z z ω)|} ≤ ENNReal.ofReal (Real.exp (-cy * s ^ ry)))
    (hmix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma Z 0) (Mixing.futureSigma Z k) ≤
      Real.exp (-c * (k : ℝ) ^ r))
    {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 1 ≤ y)
    (hsize : 2 * (prefactorBlockLength c r (productTailCoefficient cx cy p) N y : ℝ) ^ (1 + r / p + r) ≤ Real.sqrt N) :
    let K := productTailPrefactor cx cy p
    let ct := productTailCoefficient cx cy p
    μ {ω | (6 + 2 * prefactorTailL4 K ct p * Real.sqrt K) * outerGaussianRadius N y <
      |∑ k ∈ Finset.range N, centeredProductProcess μ Z u v k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-y / (8 * prefactorVarianceBudget K c r ct p + 8)) +
        (40 + K) * Real.exp (-y)) := by
  let f : E → ℝ := fun z => u z * v z - ∫ w, u (Z 0 w) * v (Z 0 w) ∂μ
  have hf : Measurable f := (hu.mul hv).sub_const _
  have hstat : Mixing.IsStrictlyStationary (centeredProductProcess μ Z u v) μ := hs.comp hZ hf
  have hmeas : ∀ z, Measurable (centeredProductProcess μ Z u v z) := fun z => hf.comp (hZ z)
  have hzero : ∀ z, (∫ ω, centeredProductProcess μ Z u v z ω ∂μ) = 0 := by
    intro z
    have hx := (memLp_four_of_exp_tail (hu.comp (hZ z)) hcx (by linarith : 0 < rx) (htu z)).1
    have hy' := (memLp_four_of_exp_tail (hv.comp (hZ z)) hcy (by linarith : 0 < ry) (htv z)).1
    have hi := (hx.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
      (hy'.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
    change Integrable (fun ω => u (Z z ω) * v (Z z ω)) μ at hi
    unfold centeredProductProcess
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      product_process_mean_shift μ hs hZ hu hv z, sub_self]
  exact prefactor_confidence_tail hstat hmeas hzero (productTailPrefactor_pos cx cy p).le hc hr
    (productTailCoefficient_pos hcx hcy p) hp
    (centered_product_process_tail μ hs hZ hu hv hcx hcy hp hpx hpy htu htv)
    (fun k hk => (Mixing.alpha_process_comp_le Z hf k).trans (hmix k hk)) hN hy hsize

end
end PoetFormal
