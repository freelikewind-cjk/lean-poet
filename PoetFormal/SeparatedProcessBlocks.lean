import PoetFormal.QuantizedBlockTail
import PoetFormal.StationaryMixingShift

/-! # Actual equal-length blocks separated by one omitted block

All blocks are taken from the same stationary source process. Their
past/future measurability and mixing budgets follow from the original
anchored coefficient, and their transforms from a single block law.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

def separatedBlockIndex (A : ℕ) (offset : ℤ) (j : ℕ) (k : Fin A) : ℤ :=
  2 * (j : ℤ) * A + offset + k

def separatedBlockCut (A : ℕ) (offset : ℤ) (i : ℕ) : ℤ :=
  offset + 2 * (i : ℤ) * A - A

theorem separatedBlockIndex_past (A : ℕ) (offset : ℤ) {i j : ℕ} (hj : j < i) (k : Fin A) :
    separatedBlockIndex A offset j k ≤ separatedBlockCut A offset i := by
  have hij : 2 * (j : ℤ) + 1 ≤ 2 * (i : ℤ) - 1 := by omega
  have hh := mul_le_mul_of_nonneg_right hij (show (0 : ℤ) ≤ A by omega)
  have hk : (k : ℤ) ≤ A := by exact_mod_cast k.isLt.le
  unfold separatedBlockIndex separatedBlockCut
  nlinarith only [hh, hk]

theorem separatedBlockIndex_future (A : ℕ) (offset : ℤ) (i : ℕ) (k : Fin A) :
    separatedBlockCut A offset i + A ≤ separatedBlockIndex A offset i k := by
  have hk : (0 : ℤ) ≤ k := by omega
  unfold separatedBlockIndex separatedBlockCut
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem separatedBlock_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (A : ℕ) (offset : ℤ) (j : ℕ) (t : ℝ) :
    blockLogLaplace μ (processBlock X (separatedBlockIndex A offset j)) t =
      blockLogLaplace μ (processBlock X (fun k : Fin A => (k : ℤ))) t := by
  have he : separatedBlockIndex A offset j =
      fun k : Fin A => (k : ℤ) + (offset + 2 * (j : ℤ) * A) := by
    funext k
    unfold separatedBlockIndex
    ring
  unfold blockLogLaplace
  rw [he, processBlock_laplace_shift hs hX]

theorem separated_blocks_tail_with_grid {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {M : ℝ} (hbound : ∀ z ω, |X z ω| ≤ M)
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {c r : ℝ} (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-c * (k : ℝ) ^ r))
    {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (offset : ℤ)
    {V C ε x : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (hε : 0 < ε) (hx : 0 < x)
    (hL : ∀ t, |t| * C < 1 →
      blockLogLaplace μ (processBlock X (fun k : Fin A => (k : ℤ))) t ≤ V * t ^ 2 / (1 - |t| * C)) :
    μ.real {ω | x + n * ε ≤ |∑ j ∈ Finset.range n, processBlock X (separatedBlockIndex A offset j) ω|} ≤
      2 * Real.exp (-x ^ 2 / (4 * (n : ℝ) * V + 2 * C * x)) +
        2 * boundedQuantizationBins (A * M) ε * n * Real.exp (-c * (A : ℝ) ^ r) := by
  let Y := fun j => processBlock X (separatedBlockIndex A offset j)
  let m₁ := fun i => Mixing.pastSigma X (separatedBlockCut A offset i)
  let m₂ := fun i => Mixing.futureSigma X (separatedBlockCut A offset i + A)
  have hm₂ (i : ℕ) : m₂ i ≤ ‹MeasurableSpace Ω› := Mixing.futureSigma_le hX _
  have hP (i j : ℕ) (hji : j < i) : Measurable[m₁ i] (Y j) :=
    processBlock_measurable_past X _ (separatedBlockIndex_past A offset hji)
  have hF (i : ℕ) : Measurable[m₂ i] (Y i) :=
    processBlock_measurable_future X _ (separatedBlockIndex_future A offset i)
  have hb (i : ℕ) (ω : Ω) : |Y i ω| ≤ A * M := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hbound (separatedBlockIndex A offset i k) ω)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hz (i : ℕ) : (∫ ω, Y i ω ∂μ) = 0 :=
    processBlock_integral_zero hX (fun z => .of_forall (hbound z)) hzero _
  have ha (i : ℕ) : Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ Real.exp (-c * (A : ℝ) ^ r) := by
    rw [show Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) =
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X A) from
        hs.alphaMixCoeff_shift hX (separatedBlockCut A offset i) A]
    exact hmix A hA
  have hv : 0 < ∑ _i ∈ Finset.range n, V := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast hn) hV
  have h := quantized_blocks_bernstein_abs_tail m₁ m₂ hm₂ Y hP hF hε hb hz
    (fun _ => Real.exp (-c * (A : ℝ) ^ r)) (fun _ => V) ha n hC hv
    (fun i _ t ht => by rw [show blockLogLaplace μ (Y i) t =
      blockLogLaplace μ (processBlock X (fun k : Fin A => (k : ℤ))) t from separatedBlock_logLaplace hs hX A offset i t]; exact hL t ht) hx
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] using h

theorem separated_blocks_bernstein_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ω, |X z ω| ≤ M)
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {c r : ℝ} (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-c * (k : ℝ) ^ r))
    {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (offset : ℤ)
    {V C x : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (hx : 0 < x)
    (hL : ∀ t, |t| * C < 1 →
      blockLogLaplace μ (processBlock X (fun k : Fin A => (k : ℤ))) t ≤ V * t ^ 2 / (1 - |t| * C)) :
    μ.real {ω | x ≤ |∑ j ∈ Finset.range n, processBlock X (separatedBlockIndex A offset j) ω|} ≤
      2 * Real.exp (-x ^ 2 / (16 * (n : ℝ) * V + 4 * C * x)) +
        (8 * (n : ℝ) ^ 2 * A * M / x + 4 * n) * Real.exp (-c * (A : ℝ) ^ r) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let ε := x / (2 * n)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have h := separated_blocks_tail_with_grid hs hX hbound hzero hmix hA hn offset hV hC hε
    (show 0 < x / 2 by positivity) hL
  have he : x / 2 + n * ε = x := by dsimp only [ε]; field_simp; ring
  have hexp : -(x / 2) ^ 2 / (4 * (n : ℝ) * V + 2 * C * (x / 2)) =
      -x ^ 2 / (16 * (n : ℝ) * V + 4 * C * x) := by
    have hd : 0 < 4 * (n : ℝ) * V + C * x := by positivity
    field_simp
    ring
  rw [he, hexp] at h
  have hbins := boundedQuantizationBins_upper (show 0 ≤ (A : ℝ) * M by positivity) hε
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbins (show (0 : ℝ) ≤ 2 by norm_num))
    (show 0 ≤ (n : ℝ) * Real.exp (-c * (A : ℝ) ^ r) by positivity)
  have hcoeff : 2 * (2 * ((A : ℝ) * M) / ε + 2) *
      ((n : ℝ) * Real.exp (-c * (A : ℝ) ^ r)) =
      (8 * (n : ℝ) ^ 2 * A * M / x + 4 * n) * Real.exp (-c * (A : ℝ) ^ r) := by
    dsimp only [ε]
    field_simp
    ring
  rw [hcoeff] at hb
  apply h.trans
  apply add_le_add (le_refl _)
  simpa only [mul_assoc] using hb

end
end PoetFormal
