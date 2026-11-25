import PoetFormal.FinitePartitionMixing

/-! # Iterated finite-partition Chernoff comparison

The probability error is additive across blocks. Exponential moments appear
only through the product of marginal transforms, not in the error budget.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_finitePartition {ι : Type*} [Fintype ι] {J : Ω → ι}
    (hJ : ∀ j, MeasurableSet {ω | J ω = j}) (f : ι → ℝ) :
    (∫ ω, f (J ω) ∂μ) = ∑ j, f j * finitePartitionWeight μ J j := by
  classical
  have he : (fun ω => f (J ω)) =
      fun ω => ∑ j, ({ω | J ω = j}).indicator (fun _ => f j) ω := by
    funext ω
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum _ (fun j _ => (integrable_const (f j)).indicator (hJ j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator (hJ j), setIntegral_const]
  simp only [smul_eq_mul, finitePartitionWeight, measureReal_def]
  ring

theorem finitePartitionLaplace_eq {ι : Type*} [Fintype ι] {J : Ω → ι}
    (hJ : ∀ j, MeasurableSet {ω | J ω = j}) (v : ι → ℝ) (t : ℝ) :
    finitePartitionLaplace μ J v t = blockLaplace μ (fun ω => v (J ω)) t := by
  exact (integral_finitePartition hJ (fun j => Real.exp (t * v j))).symm

def finitePartitionPartialSum {ι : Type*} (J : ℕ → Ω → ι) (v : ℕ → ι → ℝ)
    (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, v i (J i ω)

end

section Iteration
variable {Ω : Type*} {ι : Type*} [Fintype ι]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finitePartition_sum_tail
    (m₁ m₂ : ℕ → MeasurableSpace Ω) (hm₂ : ∀ i, m₂ i ≤ mΩ)
    (J : ℕ → Ω → ι) (v : ℕ → ι → ℝ)
    (hU : ∀ i, Measurable[m₁ i] (finitePartitionPartialSum J v i))
    (hJ : ∀ i j, MeasurableSet[m₂ i] {ω | J i ω = j})
    (a : ℕ → ℝ) (ha : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ a i)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    μ.real {ω | x ≤ finitePartitionPartialSum J v n ω} ≤
      Real.exp (-t * x) * (∏ i ∈ Finset.range n, finitePartitionLaplace μ (J i) (v i) t) +
        ∑ i ∈ Finset.range n, Fintype.card ι * a i := by
  induction n generalizing x with
  | zero =>
      simpa only [finitePartitionPartialSum, Finset.range_zero, Finset.sum_empty,
        Finset.prod_empty, mul_one, add_zero] using finitePartition_zero_tail (μ := μ) ht x
  | succ n ih =>
      have h := finitePartition_chernoff_step (hm₂ n) (hU n) (hJ n) (v n) (ha n) ih x
      simpa only [finitePartitionPartialSum, Finset.sum_range_succ,
        Finset.prod_range_succ, add_assoc] using h

end Iteration
end PoetFormal
