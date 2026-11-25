import PoetFormal.FinitePartitionTails
import PoetFormal.BoundedQuantization
import PoetFormal.BernsteinTail

/-! # Outer tail comparison for actual dependent bounded blocks

Quantization transfers a tail to a finite alphabet. Alpha errors add, while
the main term is the product of the original marginal Laplace transforms.
No independent copies, coupling theorem, or exponential error factor is used.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem quantized_blocks_upper_tail
    (m₁ m₂ : ℕ → MeasurableSpace Ω) (hm₂ : ∀ i, m₂ i ≤ mΩ)
    (Y : ℕ → Ω → ℝ)
    (hPast : ∀ i j, j < i → Measurable[m₁ i] (Y j))
    (hFuture : ∀ i, Measurable[m₂ i] (Y i))
    {H ε : ℝ} (hε : 0 < ε) (hbound : ∀ i ω, |Y i ω| ≤ H)
    (a : ℕ → ℝ) (ha : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ a i)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    μ.real {ω | x + n * ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-t * x) * (∏ i ∈ Finset.range n, blockLaplace μ (Y i) t) +
        boundedQuantizationBins H ε * ∑ i ∈ Finset.range n, a i := by
  let J : ℕ → Ω → Fin (boundedQuantizationBins H ε) := fun i ω => boundedQuantizationIndex H ε (Y i ω)
  let v : ℕ → Fin (boundedQuantizationBins H ε) → ℝ := fun _ => boundedQuantizationValue H ε
  have hU (i : ℕ) : Measurable[m₁ i] (finitePartitionPartialSum J v i) := by
    apply Finset.measurable_fun_sum (Finset.range i)
    intro j hj
    exact (quantizeDown_measurable H ε).comp (hPast i j (Finset.mem_range.mp hj))
  have hJ (i : ℕ) (j : Fin (boundedQuantizationBins H ε)) : MeasurableSet[m₂ i] {ω | J i ω = j} := by
    exact (hFuture i) (boundedQuantizationIndex_fiber H ε j)
  have h := finitePartition_sum_tail m₁ m₂ hm₂ J v hU hJ a ha ht n x
  have hprod : (∏ i ∈ Finset.range n, finitePartitionLaplace μ (J i) (v i) t) ≤
      ∏ i ∈ Finset.range n, blockLaplace μ (Y i) t := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact finitePartitionLaplace_nonneg _ _ _
    · intro i _
      rw [finitePartitionLaplace_eq (fun j => hm₂ i _ (hJ i j))]
      exact quantizeDown_laplace_le μ ((hFuture i).mono (hm₂ i) le_rfl) hε (.of_forall (hbound i)) ht
  have hsub : {ω | x + n * ε ≤ ∑ i ∈ Finset.range n, Y i ω} ⊆
      {ω | x ≤ finitePartitionPartialSum J v n ω} := by
    intro ω hω
    have hb := (quantizeDown_sum_error (Finset.range n) hε (fun i _ => hbound i ω)).2
    simp only [Finset.card_range] at hb
    change x + n * ε ≤ ∑ i ∈ Finset.range n, Y i ω at hω
    change x ≤ ∑ i ∈ Finset.range n, quantizeDown H ε (Y i ω)
    linarith
  apply ((measureReal_mono hsub).trans h).trans
  have hmain := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg (-t * x))
  simpa only [Fintype.card_fin, ← Finset.mul_sum] using add_le_add hmain
    (le_refl (∑ i ∈ Finset.range n, (boundedQuantizationBins H ε : ℝ) * a i))

theorem bounded_blocks_product_laplace_le
    (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) {H : ℝ}
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ H)
    (hzero : ∀ i, (∫ ω, Y i ω ∂μ) = 0)
    (v : ℕ → ℝ) (n : ℕ) {C t : ℝ}
    (hL : ∀ i < n, blockLogLaplace μ (Y i) t ≤ v i * t ^ 2 / (1 - t * C)) :
    (∏ i ∈ Finset.range n, blockLaplace μ (Y i) t) ≤
      Real.exp ((∑ i ∈ Finset.range n, v i) * t ^ 2 / (1 - t * C)) := by
  have hp : ∀ i, 0 < blockLaplace μ (Y i) t := fun i =>
    lt_of_lt_of_le zero_lt_one (one_le_blockLaplace μ (hY i) (hbound i) (hzero i) t)
  calc
    _ ≤ ∏ i ∈ Finset.range n, Real.exp (v i * t ^ 2 / (1 - t * C)) := by
      apply Finset.prod_le_prod₀ (fun i _ => (hp i).le)
      intro i hi
      have h := Real.exp_le_exp.mpr (hL i (Finset.mem_range.mp hi))
      simpa only [blockLogLaplace, Real.exp_log (hp i)] using h
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_div, ← Finset.sum_mul]

theorem quantized_blocks_bernstein_upper_tail
    (m₁ m₂ : ℕ → MeasurableSpace Ω) (hm₂ : ∀ i, m₂ i ≤ mΩ)
    (Y : ℕ → Ω → ℝ)
    (hPast : ∀ i j, j < i → Measurable[m₁ i] (Y j))
    (hFuture : ∀ i, Measurable[m₂ i] (Y i))
    {H ε : ℝ} (hε : 0 < ε) (hbound : ∀ i ω, |Y i ω| ≤ H)
    (hzero : ∀ i, (∫ ω, Y i ω ∂μ) = 0)
    (a v : ℕ → ℝ) (ha : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ a i)
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C) (hV : 0 < ∑ i ∈ Finset.range n, v i)
    (hL : ∀ i < n, ∀ t, |t| * C < 1 →
      blockLogLaplace μ (Y i) t ≤ v i * t ^ 2 / (1 - |t| * C))
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x + n * ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-x ^ 2 / (4 * (∑ i ∈ Finset.range n, v i) + 2 * C * x)) +
        boundedQuantizationBins H ε * ∑ i ∈ Finset.range n, a i := by
  let V := ∑ i ∈ Finset.range n, v i
  let t := bernsteinChernoffParameter V C x
  have ht : 0 < t := bernsteinChernoffParameter_pos hV hC hx
  have hw : |t| * C < 1 := bernsteinChernoffParameter_window hV hC hx
  have h := quantized_blocks_upper_tail m₁ m₂ hm₂ Y hPast hFuture hε hbound a ha ht.le n x
  have hp := bounded_blocks_product_laplace_le Y (fun i => (hFuture i).mono (hm₂ i) le_rfl)
    (fun i => .of_forall (hbound i)) hzero v n (C := C) (t := t)
    (fun i hi => by simpa only [abs_of_pos ht] using hL i hi t hw)
  have hp' := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (-t * x))
  rw [← Real.exp_add] at hp'
  have he := bernsteinChernoff_exponent hV hC hx
  change -t * x + V * t ^ 2 / (1 - t * C) = -x ^ 2 / (4 * V + 2 * C * x) at he
  change Real.exp (-t * x) * (∏ i ∈ Finset.range n, blockLaplace μ (Y i) t) ≤
    Real.exp (-t * x + V * t ^ 2 / (1 - t * C)) at hp'
  rw [he] at hp'
  exact h.trans (add_le_add hp' (le_refl _))

theorem quantized_blocks_bernstein_abs_tail
    (m₁ m₂ : ℕ → MeasurableSpace Ω) (hm₂ : ∀ i, m₂ i ≤ mΩ)
    (Y : ℕ → Ω → ℝ)
    (hPast : ∀ i j, j < i → Measurable[m₁ i] (Y j))
    (hFuture : ∀ i, Measurable[m₂ i] (Y i))
    {H ε : ℝ} (hε : 0 < ε) (hbound : ∀ i ω, |Y i ω| ≤ H)
    (hzero : ∀ i, (∫ ω, Y i ω ∂μ) = 0)
    (a v : ℕ → ℝ) (ha : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ a i)
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C) (hV : 0 < ∑ i ∈ Finset.range n, v i)
    (hL : ∀ i < n, ∀ t, |t| * C < 1 →
      blockLogLaplace μ (Y i) t ≤ v i * t ^ 2 / (1 - |t| * C))
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x + n * ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * Real.exp (-x ^ 2 / (4 * (∑ i ∈ Finset.range n, v i) + 2 * C * x)) +
        2 * boundedQuantizationBins H ε * ∑ i ∈ Finset.range n, a i := by
  have hnL (i : ℕ) (hi : i < n) (t : ℝ) (ht : |t| * C < 1) :
      blockLogLaplace μ (fun ω => -Y i ω) t ≤ v i * t ^ 2 / (1 - |t| * C) := by
    have h := hL i hi (-t) (by simpa only [abs_neg] using ht)
    simpa only [blockLogLaplace, blockLaplace, neg_mul, mul_neg, abs_neg, neg_sq] using h
  have hp := quantized_blocks_bernstein_upper_tail m₁ m₂ hm₂ Y hPast hFuture hε hbound hzero a v ha n hC hV hL hx
  have hn := quantized_blocks_bernstein_upper_tail m₁ m₂ hm₂ (fun i ω => -Y i ω)
    (fun i j hij => (hPast i j hij).neg) (fun i => (hFuture i).neg) hε
    (fun i ω => by simpa only [abs_neg] using hbound i ω)
    (fun i => by simp only [integral_neg, hzero i, neg_zero]) a v ha n hC hV hnL hx
  have he : {ω | x + n * ε ≤ |∑ i ∈ Finset.range n, Y i ω|} =
      {ω | x + n * ε ≤ ∑ i ∈ Finset.range n, Y i ω} ∪
      {ω | x + n * ε ≤ ∑ i ∈ Finset.range n, -Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib, le_abs]
  rw [he]
  exact (measureReal_union_le _ _).trans ((add_le_add hp hn).trans_eq (by ring))

end
end PoetFormal
