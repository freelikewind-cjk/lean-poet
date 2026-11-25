import PoetFormal.FactorRecoveryClosed
import Mathlib.Tactic.FinCases

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal Matrix

#print axioms factor_pair_expansion
#print axioms orderedMatrixEigenvalues_roots
#print axioms orderedMatrixEigenvalues_nonneg
#print axioms ordered_eigenvalues_padded_eq
#print axioms ordered_eigenvalues_eq_of_padded_charpoly
#print axioms scaled_spatial_gram_posSemidef
#print axioms scaled_time_gram_posSemidef
#print axioms scaled_gram_ordered_eigenvalues_eq
#print axioms spatial_eigenvalue_eq_pcaEigenvalue
#print axioms factor_population_decomposition
#print axioms strong_factor_population_eigenvalue_lower
#print axioms observed_pca_bad_spectrum_tail_of_source
#print axioms pca_factor_mean_error_closed_source

namespace FactorSpectrumExample
noncomputable section

def Y : Matrix (Fin 3) (Fin 2) ℝ := !![2, 0; 0, 2; 0, 0]

-- Repeated positive eigenvalues, unequal matrix sizes, and 1/T normalization.
example : spatialSampleSecondMoment Y = Matrix.diagonal ![2, 2, 0] ∧
    timeGram Y = Matrix.diagonal ![2, 2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spatialSampleSecondMoment, timeGram, Y, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply]

example (k : Fin 2) : orderedMatrixEigenvalues (spatialSampleSecondMoment Y)
    (spatialSampleSecondMoment_isHermitian Y) (Fin.castLE (by decide : 2 ≤ 3) k) =
    pcaEigenvalues Y le_rfl k := spatial_eigenvalue_eq_pcaEigenvalue Y (by decide) le_rfl k

-- Transposition changes T to 3; the scale must become 1/3, not remain 1/2.
example : spatialSampleSecondMoment Yᵀ = Matrix.diagonal ![(4 / 3 : ℝ), 4 / 3] ∧
    timeGram Yᵀ = Matrix.diagonal ![(4 / 3 : ℝ), 4 / 3, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spatialSampleSecondMoment, timeGram, Y, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply]

example (k : Fin 2) : orderedMatrixEigenvalues (spatialSampleSecondMoment Yᵀ)
    (spatialSampleSecondMoment_isHermitian Yᵀ) k =
    pcaEigenvalues Yᵀ (by decide : 2 ≤ 3) k :=
  spatial_eigenvalue_eq_pcaEigenvalue Yᵀ le_rfl (by decide) k

-- A zero scaling is included in the spectrum theorem, with no positivity or rank hypothesis.
example (k : Fin 2) : orderedMatrixEigenvalues (0 • (Y * Yᵀ))
    (scaled_spatial_gram_posSemidef Y (show (0 : ℝ) ≤ 0 from le_rfl)).isHermitian
      (Fin.castLE (by decide : 2 ≤ 3) k) =
    orderedMatrixEigenvalues (0 • (Yᵀ * Y))
      (scaled_time_gram_posSemidef Y (show (0 : ℝ) ≤ 0 from le_rfl)).isHermitian k :=
  scaled_gram_ordered_eigenvalues_eq Y le_rfl (by decide) le_rfl k

-- Four atoms give centered, normalized factors and centered orthogonal noise.
-- This tests the population identity, not a full stationary mixing process.
def law : Measure ℝ := (1 / 4 : ℝ≥0∞) •
  ((Measure.dirac 0 + Measure.dirac 1) + (Measure.dirac 2 + Measure.dirac 3))

theorem integrable_law (g : ℝ → ℝ) : Integrable g law := by
  apply Integrable.smul_measure
  · exact ((integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))).add_measure
      ((integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness)))
  · norm_num

theorem integral_law (g : ℝ → ℝ) : ∫ ω, g ω ∂law = (g 0 + g 1 + g 2 + g 3) / 4 := by
  rw [law, integral_smul_measure]
  rw [integral_add_measure
    ((integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness)))
    ((integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness)))]
  rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, smul_eq_mul]
  norm_num
  ring

def Z (_s : ℤ) (ω : ℝ) := ω
def B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]
def f (_k : Fin 1) (ω : ℝ) : ℝ := if ω < 2 then 1 else -1
def noise (ω : ℝ) : ℝ := if ω = 0 ∨ ω = 2 then 1 else -1
def u (i : Fin 2) (ω : ℝ) := (if i = 0 then 1 else -1) * noise ω

theorem population_matrix : processPopulationSecondMoment law Z (factorObservation B f u) =
    !![2, 1; 1, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [processPopulationSecondMoment, factorObservation, B, f, u, noise, Z,
      integral_law, Fin.sum_univ_one]

theorem population_decomposition : processPopulationSecondMoment law Z (factorObservation B f u) =
    B * Bᵀ + processPopulationSecondMoment law Z u := by
  apply factor_population_decomposition law Z B f u
    (fun _ _ => integrable_law _) (fun _ _ => integrable_law _) (fun _ _ => integrable_law _)
  · intro k l
    fin_cases k <;> fin_cases l <;> norm_num [integral_law, Z, f]
  · intro k j
    fin_cases k <;> fin_cases j <;> norm_num [integral_law, Z, f, u, noise]

#print axioms population_matrix
#print axioms population_decomposition

end
end FactorSpectrumExample
