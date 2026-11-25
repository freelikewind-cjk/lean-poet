import PoetFormal.ProductSampling

open MeasureTheory ProbabilityTheory PoetFormal
open scoped BigOperators ProbabilityTheory ENNReal

#print axioms square_exp_tail
#print axioms eighth_moment_of_source_tail
#print axioms product_fourth_moment
#print axioms memLp_four_of_moment
#print axioms Mixing.IsStrictlyStationary.covariance_shift
#print axioms Mixing.stationary_covariance_le
#print axioms centeredAverage_square_integral
#print axioms centeredAverage_mean_square_of_mixing
#print axioms matrix_euclidean_norm_sq_le_entries
#print axioms matrix_entry_square_integral_le
#print axioms matrix_entry_square_tail
#print axioms matrix_euclidean_norm_scaled_tail
#print axioms product_centered_average_of_source
#print axioms sampleProductError_eq
#print axioms sampleProductError_moments_of_source
#print axioms sampleProductError_entry_tail_of_source
#print axioms sample_second_moment_norm_tail_of_source

namespace ProductSamplingExample
noncomputable section

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure law := ⟨by
  norm_num [law, ← two_mul, ENNReal.mul_inv_cancel]⟩

theorem integrable_law (f : ℝ → ℝ) : Integrable f law := by
  apply Integrable.smul_measure
  · exact (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  · norm_num

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = (f 0 + f 1) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, smul_eq_mul]
  norm_num
  ring

-- Both times share one Bernoulli variable. The variance remains 1/4,
-- rather than the 1/8 one would incorrectly get by assuming independence.
theorem dependent_time_variance :
    (∫ ω, centeredAverage law (fun _t : Fin 2 => fun ω : ℝ => ω) ω ^ 2 ∂law) = 1 / 4 := by
  have h4 := memLp_four_of_moment (μ := law) measurable_id (integrable_law (fun ω => ω ^ 4))
    (M := 1 / 2) (by rw [integral_law]; norm_num)
  rw [centeredAverage_square_integral law (fun _t : Fin 2 => fun ω : ℝ => ω)
    (fun _ => h4.1.mono_exponent (by norm_num))]
  norm_num [Fin.sum_univ_two, covariance, integral_law]

#print axioms dependent_time_variance

-- Every matrix entry is the same random variable. This tests the matrix
-- tail aggregation without any spatial-independence assumption.
def A (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => ω

theorem dependent_matrix_tail : law.real {ω | 3 < matrixEntrySquareSum (A ω)} ≤ 2 / 3 := by
  have h := matrix_entry_square_tail law A (by omega) (by omega) (T := 2) (by omega)
    (a := 3 / 4) (by norm_num) (fun _ _ => integrable_law _) (L := 1)
    (fun _ _ => by rw [integral_law]; norm_num [A])
  norm_num at h ⊢
  exact h

#print axioms dependent_matrix_tail

-- A fully correlated matrix reaches the Frobenius-square scale p².
example : matrixEntrySquareSum (A 1) = 4 := by
  norm_num [matrixEntrySquareSum, A, Fin.sum_univ_two]

end
end ProductSamplingExample

-- Empty windows and empty matrices are handled algebraically; the rate
-- theorems explicitly require positive sample and dimension denominators.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin 0 → Ω → ℝ) (ω : Ω) :
    centeredAverage μ X ω = 0 := by simp [centeredAverage]

example {q : ℕ} (A : Matrix (Fin 0) (Fin q) ℝ) : matrixEntrySquareSum A = 0 := by
  simp [matrixEntrySquareSum]
