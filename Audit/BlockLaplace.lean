import PoetFormal.BlockLaplaceProcess

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal

#print axioms exp_sub_exp_le_tangent
#print axioms abs_exp_sub_exp_le_on
#print axioms abs_exp_sub_one_le_global
#print axioms abs_log_sub_log_le_above_one
#print axioms bounded_memLp
#print axioms bounded_exp_memLp
#print axioms one_le_blockLaplace
#print axioms bounded_block_logLaplace_le_variance
#print axioms exp_sub_one_bound
#print axioms block_laplace_mixing_error
#print axioms block_logLaplace_mixing_error
#print axioms block_laplace_change_bound
#print axioms block_logLaplace_change_bound
#print axioms Mixing.IsStrictlyStationary.integral_observable_shift
#print axioms processBlock_measurable
#print axioms processBlock_measurable_past
#print axioms processBlock_measurable_future
#print axioms processBlock_abs_le
#print axioms processBlock_integral_zero
#print axioms processBlock_laplace_shift
#print axioms processBlock_pair_laplace_shift
#print axioms stationary_block_logLaplace_mixing_error

namespace BlockLaplaceExample
noncomputable section

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
instance : IsProbabilityMeasure law := ⟨by norm_num [law, ← two_mul, ENNReal.mul_inv_cancel]⟩

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = (f 0 + f 1) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, smul_eq_mul]
  norm_num
  ring

def coin (ω : ℝ) : ℝ := if ω ≤ 0 then -1 else 1
theorem coin_measurable : Measurable coin := by
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
theorem coin_bound : ∀ᵐ ω ∂law, |coin ω| ≤ 1 := by
  exact .of_forall fun ω => by unfold coin; split <;> norm_num
theorem coin_zero : (∫ ω, coin ω ∂law) = 0 := by rw [integral_law]; norm_num [coin]

-- The two blocks use the SAME coin. The Laplace factorization error is
-- strictly positive: replacing dependence by independence would be false.
theorem dependent_laplace_error :
    |blockLaplace law (fun ω => coin ω + coin ω) (Real.log 2) -
      blockLaplace law coin (Real.log 2) * blockLaplace law coin (Real.log 2)| = 9 / 16 := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hn : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h2]; norm_num
  have hp : Real.exp (Real.log 2 * 2) = 4 := by
    rw [show Real.log 2 * 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add, h2]
    norm_num
  have hm : Real.exp (Real.log 2 * (-2)) = 1 / 4 := by
    rw [show Real.log 2 * (-2) = -(Real.log 2 * 2) by ring, Real.exp_neg, hp]
    norm_num
  simp only [blockLaplace, integral_law]
  norm_num [coin, h2, hn, hp, hm, Real.exp_neg]

-- Stationary but not mixing at infinity. The theorem correctly uses a
-- nonzero alpha upper bound even though the time gap is positive.
theorem dependent_blocks_bound (t : ℝ) :
    |blockLogLaplace law (fun ω => coin ω + coin ω) t -
      (blockLogLaplace law coin t + blockLogLaplace law coin t)| ≤
      4 * t ^ 2 * Real.exp (|t| * 2) := by
  let X : ℤ → ℝ → ℝ := fun _ => coin
  have hs : Mixing.IsStrictlyStationary X law := by intro n idx k; rfl
  have h := stationary_block_logLaplace_mixing_error hs (fun _ => coin_measurable)
    (fun _ => coin_bound) (fun _ => coin_zero)
    (fun _ : Fin 1 => (10 : ℤ)) (fun _ : Fin 1 => (15 : ℤ)) 10 5
    (fun _ => le_rfl) (fun _ => by norm_num)
    (Mixing.alphaMixCoeff_le_one (μ := law)) t
  have hblock (s : ℤ) : processBlock X (fun _ : Fin 1 => s) = coin := by
    funext ω
    simp only [processBlock, Fin.sum_univ_one, X]
  rw [hblock 10, hblock 15] at h
  simpa only [Nat.cast_one, one_mul, mul_one,
    show (1 : ℝ) + 1 = 2 by norm_num] using h

theorem coin_logLaplace_bound {t : ℝ} (ht : |t| ≤ 1) :
    blockLogLaplace law coin t ≤ t ^ 2 := by
  have h := bounded_block_logLaplace_le_variance law coin_measurable coin_bound coin_zero
    (t := t) (by simpa using ht)
  norm_num [integral_law, coin] at h
  exact h

theorem coin_zero_comparison (t : ℝ) :
    |blockLogLaplace law coin t| ≤ |t| * Real.exp |t| := by
  have h := block_logLaplace_change_bound law coin_measurable
    (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))) coin_bound
    (.of_forall fun _ => by norm_num) coin_zero (by simp) t
  simpa [blockLogLaplace, blockLaplace, integral_law, coin,
    show ¬ (1 : ℝ) ≤ 0 by norm_num] using h

#print axioms dependent_laplace_error
#print axioms dependent_blocks_bound
#print axioms coin_logLaplace_bound
#print axioms coin_zero_comparison

example (X : ℤ → ℝ → ℝ) (idx : Fin 0 → ℤ) (t : ℝ) :
    blockLogLaplace law (processBlock X idx) t = 0 := by
  simp [blockLogLaplace, blockLaplace, processBlock]

end
end BlockLaplaceExample
