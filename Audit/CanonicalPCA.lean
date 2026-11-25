import PoetFormal.PCAMeasurable
import Mathlib.Tactic.FinCases

open PoetFormal MeasureTheory InnerProductSpace
open scoped Matrix BigOperators Matrix.Norms.Elementwise

local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi
local instance {p T : ℕ} : BorelSpace (Matrix (Fin p) (Fin T) ℝ) :=
  inferInstanceAs (BorelSpace (Fin p → Fin T → ℝ))

#print axioms gramSchmidt_measurable
#print axioms gramSchmidtNormed_measurable
#print axioms nonzeroGS_card
#print axioms orderedGSBasis_apply
#print axioms orderedGSBasis_measurable
#print axioms spectralProjector_apply_eigen
#print axioms spectralProjector_eigen
#print axioms spectralProjector_idempotent
#print axioms spectralProjector_measurable
#print axioms gramSchmidt_eigen
#print axioms gramSchmidtNormed_eigen
#print axioms eigenvalues_eq_of_ordered_basis
#print axioms spectralColumns_span
#print axioms canonicalEigenbasis_eigen
#print axioms canonicalEigenbasis_measurable
#print axioms pcaFactors_gram
#print axioms pcaFactors_eigen_equation
#print axioms timeEigenbasis_measurable
#print axioms pcaFactors_measurable
#print axioms pcaLoadings_measurable
#print axioms pcaResidual_measurable
#print axioms selectedPcaFactors_sigma_measurable
#print axioms selectedPcaLoadings_sigma_measurable
#print axioms selectedPcaResidual_measurable
#print axioms pcaRectangularAlignment_measurable
#print axioms pcaFactorMaxErrorAt_measurable
#print axioms pcaLoadingMaxErrorAt_measurable
#print axioms selectedFactorMaxError_measurable
#print axioms selectedLoadingMaxError_measurable
#print axioms FixedFactorSource.selectedFactorError_measurable
#print axioms FixedFactorSource.selectedLoadingError_measurable
#print axioms FixedFactorSource.selectedResidualRowError_measurable
#print axioms FixedFactorSource.selected_recovery_events_measurable
#print axioms FixedFactorSource.selected_joint_recovery_original_rates
#print axioms FixedFactorSource.selected_residual_rows_mean_square_isBigO
#print axioms FixedFactorSource.selected_count_correct_probability_tendsto_one

namespace CanonicalPCAExample
noncomputable section

theorem repeated_zero_projector (i : Fin 3) :
    spectralProjector (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (fun _ => 0) i = 1 := by
  simp [spectralProjector, spectralFactor]

def A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
    (Matrix.of fun i j => if i = j then 2 else 1)

def plus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
def minus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]

theorem plus_eigen : A plus = (3 : ℝ) • plus := by
  ext i
  fin_cases i <;> norm_num [A, plus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.vecHead, Matrix.vecTail]

theorem minus_eigen : A minus = (1 : ℝ) • minus := by
  ext i
  fin_cases i <;> norm_num [A, minus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.vecHead, Matrix.vecTail]

theorem non_diagonal_projection :
    spectralProjector A (![3, 1] : Fin 2 → ℝ) 0 plus = plus ∧
    spectralProjector A (![3, 1] : Fin 2 → ℝ) 0 minus = 0 := by
  constructor
  · simpa using spectralProjector_apply_eigen A (![3, 1] : Fin 2 → ℝ) 0 0 plus (by simpa using plus_eigen)
  · simpa using spectralProjector_apply_eigen A (![3, 1] : Fin 2 → ℝ) 0 1 minus (by simpa using minus_eigen)

theorem repeated_nonzero_projection :
    spectralProjector A (![3, 3, 1] : Fin 3 → ℝ) 1 plus = plus ∧
    spectralProjector A (![3, 3, 1] : Fin 3 → ℝ) 1 minus = 0 := by
  constructor
  · simpa using spectralProjector_apply_eigen A (![3, 3, 1] : Fin 3 → ℝ) 1 0 plus (by simpa using plus_eigen)
  · simpa using spectralProjector_apply_eigen A (![3, 3, 1] : Fin 3 → ℝ) 1 2 minus (by simpa using minus_eigen)

theorem zero_prefix_measurable :
    Measurable (fun x : ℝ => gramSchmidtNormed ℝ (![x, 1] : Fin 2 → ℝ) 1) := by
  apply gramSchmidtNormed_measurable
  intro i
  fin_cases i
  · exact measurable_id
  · exact measurable_const

theorem dependent_family_dimension :
    (nonzeroSupport (gramSchmidtNormed ℝ (![0, 1, 1] : Fin 3 → ℝ))).card = 1 := by
  have hs : Submodule.span ℝ (Set.range (![0, 1, 1] : Fin 3 → ℝ)) = ⊤ := by
    apply top_unique
    intro x _
    have h1 : (1 : ℝ) ∈ Submodule.span ℝ (Set.range (![0, 1, 1] : Fin 3 → ℝ)) :=
      Submodule.subset_span ⟨1, rfl⟩
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ x h1
  simpa using nonzeroGS_card (![0, 1, 1] : Fin 3 → ℝ) hs

theorem empty_pca_basis :
    (timeEigenbasis (0 : Matrix (Fin 2) (Fin 0) ℝ)).toBasis =
      (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis := by
  ext i
  exact Fin.elim0 i

def crossingData (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, x]

theorem crossingData_continuous : Continuous crossingData := by
  unfold crossingData
  fun_prop

-- The Gram eigenvalues meet at x=±1, and the data lose rank at x=0.
theorem crossing_basis_measurable (i : Fin 2) :
    Measurable (fun x : ℝ => timeEigenbasis (crossingData x) i) :=
  (timeEigenbasis_measurable i).comp crossingData_continuous.measurable

theorem crossing_selected_factors_measurable (g : ℝ) :
    Measurable (fun x : ℝ =>
      (⟨pcaSelectedCount (crossingData x) (by decide : 2 ≤ 2) g,
        selectedPcaFactors (crossingData x) (by decide : 2 ≤ 2) g⟩ :
        (j : Fin 3) × Matrix (Fin 2) (Fin j.val) ℝ)) :=
  (selectedPcaFactors_sigma_measurable (by decide : 2 ≤ 2) (by decide) g).comp
    crossingData_continuous.measurable

#print axioms repeated_zero_projector
#print axioms plus_eigen
#print axioms minus_eigen
#print axioms non_diagonal_projection
#print axioms repeated_nonzero_projection
#print axioms zero_prefix_measurable
#print axioms dependent_family_dimension
#print axioms empty_pca_basis
#print axioms crossingData_continuous
#print axioms crossing_basis_measurable
#print axioms crossing_selected_factors_measurable

end
end CanonicalPCAExample
