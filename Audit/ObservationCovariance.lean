import PoetFormal.SampleCovarianceSpectrum
import Mathlib.Tactic.FinCases

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal Matrix

#print axioms measurable_centeredAverage
#print axioms centeredAverage_add
#print axioms centeredAverage_const_mul
#print axioms centeredAverage_sum
#print axioms finite_weighted_square_moment
#print axioms four_square_moment
#print axioms centeredAverage_pair_expansion
#print axioms observed_product_error_expansion
#print axioms measurable_factorObservation
#print axioms observed_product_error_moment
#print axioms observed_product_error_moment_of_source
#print axioms observed_second_moment_norm_tail_of_source
#print axioms factorObservation_window
#print axioms spatialSampleSecondMoment_eq_sampleSecondMoment
#print axioms sampleProductError_eq_matrix_difference
#print axioms spatialSampleSecondMoment_isHermitian
#print axioms processPopulationSecondMoment_isHermitian
#print axioms orderedMatrixEigenvalues_sub_le_norm
#print axioms spatial_bad_spectrum_subset
#print axioms observed_spatial_bad_spectrum_tail

namespace ObservationCovarianceExample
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

def Z (_s : ℤ) (ω : ℝ) := ω
def B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 2
def f (_k : Fin 1) (ω : ℝ) := ω
def u (i : Fin 2) (ω : ℝ) := (if i = 0 then 3 else 4) * ω
def obs := factorObservation B f u

-- Y=(4ω,6ω): every factor and residual uses the same Bernoulli variable.
-- This tests finite identities and moments, not the final mixing model.
theorem actual_off_diagonal_error : sampleProductError law Z obs obs 1 1 0 1 = 12 := by
  norm_num [sampleProductError, centeredAverage, obs, factorObservation, B, f, u, Z,
    integral_law, Fin.sum_univ_one]

#print axioms actual_off_diagonal_error

-- The two differently oriented cross contributions are 2 and 3.
example :
    (B 0 0 * B 1 0 * sampleProductError law Z f f 1 1 0 0,
     B 0 0 * sampleProductError law Z f u 1 1 0 1,
     B 1 0 * sampleProductError law Z u f 1 1 0 0,
     sampleProductError law Z u u 1 1 0 1) = (1, 2, 3, 6) := by
  norm_num [sampleProductError, centeredAverage, B, f, u, Z, integral_law, Fin.sum_univ_one]

-- Instantiate the actual four-term moment aggregation, including its
-- loading coefficient and both cross-product budgets.
theorem assembled_moment_bound :
    (∫ ω, sampleProductError law Z obs obs 1 ω 0 1 ^ 2 ∂law) ≤ 400 := by
  have hf : ∀ k, Measurable (f k) := fun _ => measurable_id
  have hu : ∀ i, Measurable (u i) := fun _ => measurable_const.mul measurable_id
  have hB : ∀ i k, |B i k| ≤ (2 : ℝ) := by
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [B]
  have hFF : ∀ k l, Integrable (fun ω => sampleProductError law Z f f 1 ω k l ^ 2) law ∧
      (∫ ω, sampleProductError law Z f f 1 ω k l ^ 2 ∂law) ≤ (1 / 4 : ℝ) / 1 := by
    intro k l
    refine ⟨integrable_law _, ?_⟩
    norm_num [integral_law, sampleProductError, centeredAverage, f, Z, Fin.sum_univ_one]
  have hFU : ∀ k j, Integrable (fun ω => sampleProductError law Z f u 1 ω k j ^ 2) law ∧
      (∫ ω, sampleProductError law Z f u 1 ω k j ^ 2 ∂law) ≤ (4 : ℝ) / 1 := by
    intro k j
    refine ⟨integrable_law _, ?_⟩
    fin_cases j <;>
      norm_num [integral_law, sampleProductError, centeredAverage, f, u, Z, Fin.sum_univ_one]
  have hUF : ∀ i k, Integrable (fun ω => sampleProductError law Z u f 1 ω i k ^ 2) law ∧
      (∫ ω, sampleProductError law Z u f 1 ω i k ^ 2 ∂law) ≤ (4 : ℝ) / 1 := by
    intro i k
    refine ⟨integrable_law _, ?_⟩
    fin_cases i <;>
      norm_num [integral_law, sampleProductError, centeredAverage, f, u, Z, Fin.sum_univ_one]
  have hUU : ∀ i j, Integrable (fun ω => sampleProductError law Z u u 1 ω i j ^ 2) law ∧
      (∫ ω, sampleProductError law Z u u 1 ω i j ^ 2 ∂law) ≤ (64 : ℝ) / 1 := by
    intro i j
    refine ⟨integrable_law _, ?_⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [integral_law, sampleProductError, centeredAverage, u, Z, Fin.sum_univ_one]
  have h := observed_product_error_moment law Z B f u (fun _ => measurable_id) hf hu
    (T := 1) (LF := 1 / 4) (LFU := 4) (LUF := 4) (LU := 64)
    (by norm_num : (0 : ℝ) ≤ 2) hB
    (fun _ _ _ => integrable_law _) (fun _ _ _ => integrable_law _)
    (fun _ _ _ => integrable_law _) (fun _ _ _ => integrable_law _)
    (by simpa only [Nat.cast_one] using hFF) (by simpa only [Nat.cast_one] using hFU)
    (by simpa only [Nat.cast_one] using hUF) (by simpa only [Nat.cast_one] using hUU) 0 1
  norm_num [observationSamplingBudget] at h
  exact h.2

#print axioms assembled_moment_bound

-- Actual observed data, sample matrix and population matrix are nonzero.
example : matrixEntrySquareSum
    (spatialSampleSecondMoment (processWindow (fun i s ω => obs i (Z s ω)) 1 1) -
      processPopulationSecondMoment law Z obs) = 676 := by
  norm_num [matrixEntrySquareSum, spatialSampleSecondMoment, processPopulationSecondMoment, processWindow,
    obs, factorObservation, B, f, u, Z, integral_law, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_one, Fin.sum_univ_two]

end
end ObservationCovarianceExample

example {E : Type*} {p : ℕ} (B : Matrix (Fin p) (Fin 0) ℝ)
    (f : Fin 0 → E → ℝ) (u : Fin p → E → ℝ) : factorObservation B f u = u := by
  funext i z
  simp [factorObservation]
