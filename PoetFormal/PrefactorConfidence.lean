import PoetFormal.PrefactorOuterEnvelope
import PoetFormal.OuterGaussianWindow

/-! # Gaussian-scale confidence for general stretched-exponential prefactors -/

open MeasureTheory
namespace PoetFormal
noncomputable section

def prefactorBlockLength (c r ct : ℝ) (N : ℕ) (y : ℝ) : ℕ :=
  outerLogBlock r (outerBlockMultiplier c ct) (y + Real.log N)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem prefactor_confidence_at_block {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hz : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {K c r ct rt : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (K * Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
      Real.exp (-c * (k : ℝ) ^ r))
    {A N : ℕ} (hA : 0 < A) (hN : 1 ≤ N) {y : ℝ} (hy : 1 ≤ y)
    (hsize : 2 * (A : ℝ) ^ (1 + r / rt + r) ≤ Real.sqrt N)
    (hY : y ≤ (A : ℝ) ^ r)
    (hmixBudget : 4 * (y + Real.log N) ≤ c * (A : ℝ) ^ r)
    (hclipBudget : 2 * (y + Real.log N) ≤ ct * (A : ℝ) ^ r) :
    μ {ω | (6 + 2 * prefactorTailL4 K ct rt * Real.sqrt K) * outerGaussianRadius N y <
      |∑ k ∈ Finset.range N, X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-y / (8 * prefactorVarianceBudget K c r ct rt + 8)) +
        (40 + K) * Real.exp (-y)) := by
  let M := (A : ℝ) ^ (r / rt)
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hM : 0 < M := Real.rpow_pos_of_pos hA0 _
  have hD := prefactorTailL4_nonneg hK ct rt
  have hbase : (A : ℝ) ^ (1 + r / rt) = A * M := by
    rw [Real.rpow_add hA0, Real.rpow_one]
  have hMt : M ^ rt = (A : ℝ) ^ r := by
    dsimp only [M]
    rw [← Real.rpow_mul hA0.le, div_mul_cancel₀ r hrt.ne']
  have hsize' : (A : ℝ) ^ (1 + r / rt + r) ≤ Real.sqrt N := by
    have := Real.rpow_nonneg hA0.le (1 + r / rt + r)
    linarith
  have hsmall : (A : ℝ) ^ (1 + r / rt) ≤ Real.sqrt N :=
    (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : 1 + r / rt ≤ 1 + r / rt + r)).trans hsize'
  have hNA := outer_sample_gate hA (show 1 ≤ 1 + r / rt + r by have := div_pos hr hrt; linarith) hsize
  have hx : 0 < outerGaussianRadius N y := lt_of_lt_of_le (by norm_num) (outerGaussianRadius_one_le hN hy)
  have hb := outer_remainder_bias_le (K := 1) hN hy (by norm_num)
    (show 0 ≤ prefactorTailL4 K ct rt * Real.sqrt K by positivity) hsmall hclipBudget
  rw [hbase] at hb
  have hsub : {ω | (6 + 2 * prefactorTailL4 K ct rt * Real.sqrt K) * outerGaussianRadius N y <
      |∑ k ∈ Finset.range N, X k ω|} ⊆
      {ω | 2 * outerGaussianRadius N y + 4 * A * M +
        N * (2 * prefactorTailL4 K ct rt * Real.sqrt K * Real.exp (-ct * M ^ rt / 2)) <
        |∑ k ∈ Finset.range N, X k ω|} := by
    intro ω hω
    change _ < |∑ k ∈ Finset.range N, X k ω| at hω ⊢
    rw [hMt]
    nlinarith only [hb, hω]
  have h := (measure_mono hsub).trans
    (prefactor_outer_envelope hs hX hz hK hc hr hct hrt hM htail hmix hA hNA hx)
  have hgauss := outer_gaussian_exponent_le (m := 1 + r / rt + r) hA hN hy
    (prefactorVarianceBudget_pos K c r ct rt) (by norm_num : (0 : ℝ) ≤ 2) hY hsize'
  rw [show 1 + r / rt + r - r = 1 + r / rt by ring, hbase] at hgauss
  have hgauss' : Real.exp (-outerGaussianRadius N y ^ 2 /
      (8 * prefactorVarianceBudget K c r ct rt * N + 8 * A * M * outerGaussianRadius N y)) ≤
      Real.exp (-y / (8 * prefactorVarianceBudget K c r ct rt + 8)) := by
    convert hgauss using 1 <;> congr 3 <;> ring
  have hpoly := outer_polynomial_loss_le (K := 1) hN hy (by norm_num) hsmall
  rw [hbase] at hpoly
  have hmix' := outer_mixing_loss_absorbed hN (show 0 ≤ y by linarith) hmixBudget
  have hcomb : (32 * (N : ℝ) ^ 2 * A * M / outerGaussianRadius N y + 8 * N) *
      Real.exp (-c * (A : ℝ) ^ r) ≤ 40 * Real.exp (-y) := by
    have h := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-c * (A : ℝ) ^ r)).le
    have h' := mul_le_mul_of_nonneg_left hmix' (by norm_num : (0 : ℝ) ≤ 40)
    have hh : (32 * (N : ℝ) ^ 2 * A * M / outerGaussianRadius N y + 8 * N) *
        Real.exp (-c * (A : ℝ) ^ r) ≤ 40 * (N : ℝ) ^ 3 * Real.exp (-c * (A : ℝ) ^ r) := by
      convert h using 1 <;> ring
    exact hh.trans (by simpa only [mul_assoc] using h')
  have hcl := (outer_clipping_losses_absorbed hN (show 0 ≤ y by linarith) hclipBudget).2
  have hcl' : (N : ℝ) * (K * Real.exp (-ct * M ^ rt)) ≤ K * Real.exp (-y) := by
    rw [hMt]
    have hh := mul_le_mul_of_nonneg_left hcl hK
    nlinarith only [hh]
  apply h.trans
  calc
    _ ≤ ENNReal.ofReal (4 * Real.exp (-y / (8 * prefactorVarianceBudget K c r ct rt + 8)) +
        40 * Real.exp (-y)) + ENNReal.ofReal (K * Real.exp (-y)) := by
      apply add_le_add
      · exact ENNReal.ofReal_le_ofReal (add_le_add
          (mul_le_mul_of_nonneg_left hgauss' (by norm_num : (0 : ℝ) ≤ 4)) hcomb)
      · simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast] using
          ENNReal.ofReal_le_ofReal hcl'
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem prefactor_confidence_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hz : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {K c r ct rt : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (K * Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
      Real.exp (-c * (k : ℝ) ^ r))
    {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 1 ≤ y)
    (hsize : 2 * (prefactorBlockLength c r ct N y : ℝ) ^ (1 + r / rt + r) ≤ Real.sqrt N) :
    μ {ω | (6 + 2 * prefactorTailL4 K ct rt * Real.sqrt K) * outerGaussianRadius N y <
      |∑ k ∈ Finset.range N, X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-y / (8 * prefactorVarianceBudget K c r ct rt + 8)) +
        (40 + K) * Real.exp (-y)) := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hA := outerLogBlock_pos hr (outerBlockMultiplier_one_le c ct) (show 1 ≤ y + Real.log N by linarith)
  obtain ⟨hY, hm, ht⟩ := outerLogBlock_budgets hc hct hr hN hy
  exact prefactor_confidence_at_block hs hX hz hK hc hr hct hrt htail hmix hA hN hy hsize hY hm ht

end
end PoetFormal
