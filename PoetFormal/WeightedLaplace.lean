import PoetFormal.LaplaceBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Weighted log-Laplace combination without independence

Normalize each exponential by its own expectation and apply finite Jensen.
The weights remain free for variance-sensitive geometric block assembly.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem bounded_sum_abs {X : ι → Ω → ℝ} {M : ι → ℝ}
    (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M i) :
    ∀ᵐ ω ∂μ, |∑ i, X i ω| ≤ ∑ i, M i := by
  filter_upwards [ae_all_iff.mpr hM] with ω hω
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hω i))

theorem bounded_sum_integral_zero {X : ι → Ω → ℝ} {M : ι → ℝ}
    (hX : ∀ i, Measurable (X i)) (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M i)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0) :
    (∫ ω, ∑ i, X i ω ∂μ) = 0 := by
  rw [integral_finsetSum _ (fun i _ => (bounded_memLp μ (hX i) (hM i) 1).integrable le_rfl)]
  simp only [hzero, Finset.sum_const_zero]

theorem weighted_block_logLaplace_le {X : ι → Ω → ℝ} {M w : ι → ℝ}
    (hX : ∀ i, Measurable (X i)) (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M i)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (t : ℝ) :
    blockLogLaplace μ (fun ω => ∑ i, X i ω) t ≤
      ∑ i, w i * blockLogLaplace μ (X i) (t / w i) := by
  let b i := blockLogLaplace μ (X i) (t / w i)
  let C := ∑ i, w i * b i
  have hmeas : Measurable (fun ω => ∑ i, X i ω) :=
    Finset.measurable_fun_sum Finset.univ (fun i _ => hX i)
  have hb := bounded_sum_abs μ hM
  have hsum0 := bounded_sum_integral_zero μ hX hM hzero
  have hLpos i : 0 < blockLaplace μ (X i) (t / w i) :=
    lt_of_lt_of_le zero_lt_one (one_le_blockLaplace μ (hX i) (hM i) (hzero i) _)
  have he i := (bounded_exp_memLp μ (hX i) (hM i) (t / w i) 1).integrable le_rfl
  have heSum := (bounded_exp_memLp μ hmeas hb t 1).integrable le_rfl
  have hnorm i : blockLaplace μ (X i) (t / w i) * Real.exp (-b i) = 1 := by
    rw [Real.exp_neg, show Real.exp (b i) = blockLaplace μ (X i) (t / w i) from
      Real.exp_log (hLpos i), mul_inv_cancel₀ (hLpos i).ne']
  have harg (ω : Ω) : (∑ i, w i * ((t / w i) * X i ω - b i)) = t * (∑ i, X i ω) - C := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(hw i).ne']
  have hpoint (ω : Ω) :
      Real.exp (t * ∑ i, X i ω) * Real.exp (-C) ≤
        ∑ i, w i * (Real.exp ((t / w i) * X i ω) * Real.exp (-b i)) := by
    have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := w)
      (p := fun i => (t / w i) * X i ω - b i)
      (fun i _ => (hw i).le) hsum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    rw [harg] at h
    simpa only [sub_eq_add_neg, Real.exp_add] using h
  have hInt := integral_mono_ae (heSum.mul_const (Real.exp (-C)))
    (integrable_finsetSum Finset.univ (fun i _ => ((he i).mul_const (Real.exp (-b i))).const_mul (w i)))
    (.of_forall hpoint)
  rw [integral_mul_const, integral_finsetSum _ (fun i _ =>
    ((he i).mul_const (Real.exp (-b i))).const_mul (w i))] at hInt
  simp only [integral_const_mul, integral_mul_const] at hInt
  change blockLaplace μ (fun ω => ∑ i, X i ω) t * Real.exp (-C) ≤
    ∑ i, w i * (blockLaplace μ (X i) (t / w i) * Real.exp (-b i)) at hInt
  simp only [hnorm, mul_one, hsum] at hInt
  have hFinal : blockLaplace μ (fun ω => ∑ i, X i ω) t ≤ Real.exp C := by
    have h := mul_le_mul_of_nonneg_right hInt (Real.exp_nonneg C)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h
    exact h
  exact (Real.log_le_iff_le_exp
    (lt_of_lt_of_le zero_lt_one (one_le_blockLaplace μ hmeas hb hsum0 t))).mpr hFinal

theorem weighted_block_logLaplace_bound {X : ι → Ω → ℝ} {M w B : ι → ℝ}
    (hX : ∀ i, Measurable (X i)) (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M i)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (t : ℝ)
    (hB : ∀ i, blockLogLaplace μ (X i) (t / w i) ≤ B i) :
    blockLogLaplace μ (fun ω => ∑ i, X i ω) t ≤ ∑ i, w i * B i :=
  (weighted_block_logLaplace_le μ hX hM hzero hw hsum t).trans
    (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hB i) (hw i).le))

end
end PoetFormal
