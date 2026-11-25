import PoetFormal.PrefactorBlockTail
import PoetFormal.OuterSourceEnvelope

/-! # Direct prefactor-source outer tail with explicit N, A and clipping level -/

open MeasureTheory
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem prefactor_outer_envelope {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hz : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {K c r ct rt M : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hM : 0 < M)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (K * Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
      Real.exp (-c * (k : ℝ) ^ r))
    {A N : ℕ} (hA : 0 < A) (hN : 2 * A ≤ N) {x : ℝ} (hx : 0 < x) :
    μ {ω | 2 * x + 4 * A * M +
      N * (2 * prefactorTailL4 K ct rt * Real.sqrt K * Real.exp (-ct * M ^ rt / 2)) <
      |∑ k ∈ Finset.range N, X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-x ^ 2 /
        (8 * prefactorVarianceBudget K c r ct rt * N + 8 * A * M * x)) +
        (32 * (N : ℝ) ^ 2 * A * M / x + 8 * N) * Real.exp (-c * (A : ℝ) ^ r)) +
      N * ENNReal.ofReal (K * Real.exp (-ct * M ^ rt)) := by
  let n := N / (2 * A)
  let R := N % (2 * A)
  obtain ⟨hn, hna, hR⟩ := outer_block_count_bounds (N := N) hA
  have hrem : (R : ℝ) * (2 * M) ≤ 4 * A * M := by
    have h := mul_le_mul_of_nonneg_right hR (show 0 ≤ 2 * M by positivity)
    nlinarith only [h]
  have hsub : {ω | 2 * x + 4 * A * M +
      N * (2 * prefactorTailL4 K ct rt * Real.sqrt K * Real.exp (-ct * M ^ rt / 2)) <
      |∑ k ∈ Finset.range N, X k ω|} ⊆
      {ω | 2 * x + R * (2 * M) +
      N * (2 * prefactorTailL4 K ct rt * Real.sqrt K * Real.exp (-ct * M ^ rt / 2)) <
      |∑ k ∈ Finset.range N, X k ω|} := by
    intro ω hω
    change _ < |∑ k ∈ Finset.range N, X k ω| at hω ⊢
    linarith only [hω, hrem]
  apply (measure_mono hsub).trans
  apply (prefactor_original_outer_tail hs hX hz hK hc hr hct hrt hM htail hmix hA hN hx).trans
  apply add_le_add _ (le_refl _)
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add
  · have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.div_pos hN (by omega : 0 < 2 * A)
    have hV := prefactorVarianceBudget_pos K c r ct rt
    have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
    have hvm : 4 * (n : ℝ) * (A * prefactorVarianceBudget K c r ct rt) ≤
        2 * prefactorVarianceBudget K c r ct rt * N := by
      have h := mul_le_mul_of_nonneg_left hna hV.le
      nlinarith only [h]
    have hh := bernstein_exp_mono
      (show 0 < 4 * (n : ℝ) * (A * prefactorVarianceBudget K c r ct rt) by positivity)
      (show 0 ≤ 2 * (A * (2 * M)) by positivity) hx.le hvm le_rfl
    have h' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)
    convert h' using 1 <;> congr 3 <;> ring
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply add_le_add _ (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 8))
    apply div_le_div_of_nonneg_right _ hx.le
    have hns := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
    have h := mul_le_mul_of_nonneg_right hns (show 0 ≤ 32 * A * M by positivity)
    nlinarith only [h]

end
end PoetFormal
