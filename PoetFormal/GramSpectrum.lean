import PoetFormal.SampleCovarianceSpectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Ordered spectra of rectangular Gram matrices

Zero padding is essential: the two matrices have different dimensions.
The proof uses the characteristic-polynomial identity from mathlib and
nonnegativity to put every padding zero after the ordered eigenvalues.
-/

open scoped Matrix
open Polynomial
namespace PoetFormal
noncomputable section

variable {p q T K : ℕ}

theorem orderedMatrixEigenvalues_roots (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.IsHermitian) :
    A.charpoly.roots = (List.ofFn (orderedMatrixEigenvalues A hA) : Multiset ℝ) := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).roots_charpoly_eq_eigenvalues
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p)
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin,
    orderedMatrixEigenvalues, Fin.univ_val_map, Function.comp_def] using h

theorem orderedMatrixEigenvalues_nonneg (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.PosSemidef) (i : Fin p) :
    0 ≤ orderedMatrixEigenvalues A hA.isHermitian i :=
  (Matrix.isPositive_toEuclideanLin_iff.mpr hA).nonneg_eigenvalues (by simp) i

private theorem sorted_padded_eigenvalues (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.PosSemidef) (n : ℕ) :
    (List.ofFn (orderedMatrixEigenvalues A hA.isHermitian) ++ List.replicate n 0).SortedGE := by
  apply List.sortedGE_append.mpr
  refine ⟨(Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvalues_antitone
    (by simp) |>.sortedGE_ofFn, ?_, ?_⟩
  · exact (List.pairwise_replicate.mpr (Or.inr (show (0 : ℝ) ≥ 0 from le_rfl))).sortedGE
  · intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hb0 : b = 0 := (List.mem_replicate.mp hb).2
    subst b
    exact orderedMatrixEigenvalues_nonneg A hA i

/-- Equal characteristic polynomials after zero padding imply equality
of the complete padded, decreasingly ordered eigenvalue lists. -/
theorem ordered_eigenvalues_padded_eq
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hpoly : X ^ q * A.charpoly = X ^ p * B.charpoly) :
    List.ofFn (orderedMatrixEigenvalues A hA.isHermitian) ++ List.replicate q 0 =
      List.ofFn (orderedMatrixEigenvalues B hB.isHermitian) ++ List.replicate p 0 := by
  have hr := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic A).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic B).ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow,
    orderedMatrixEigenvalues_roots A hA.isHermitian,
    orderedMatrixEigenvalues_roots B hB.isHermitian,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton] at hr
  apply List.Perm.eq_of_sortedGE (sorted_padded_eigenvalues A hA q)
    (sorted_padded_eigenvalues B hB p)
  apply Multiset.coe_eq_coe.mp
  simpa only [← Multiset.coe_add, Multiset.coe_replicate, add_comm] using hr

theorem ordered_eigenvalues_eq_of_padded_charpoly
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hpoly : X ^ q * A.charpoly = X ^ p * B.charpoly)
    (hKp : K ≤ p) (hKq : K ≤ q) (i : Fin K) :
    orderedMatrixEigenvalues A hA.isHermitian (Fin.castLE hKp i) =
      orderedMatrixEigenvalues B hB.isHermitian (Fin.castLE hKq i) := by
  have h := ordered_eigenvalues_padded_eq A B hA hB hpoly
  have hiA : i.val < (List.ofFn (orderedMatrixEigenvalues A hA.isHermitian)).length := by
    simpa using (Fin.castLE hKp i).isLt
  have hiB : i.val < (List.ofFn (orderedMatrixEigenvalues B hB.isHermitian)).length := by
    simpa using (Fin.castLE hKq i).isLt
  have he := congrArg (fun l : List ℝ => l[i.val]?) h
  rw [List.getElem?_append_left hiA, List.getElem?_append_left hiB] at he
  have hip : i.val < p := lt_of_lt_of_le i.isLt hKp
  have hiq : i.val < q := lt_of_lt_of_le i.isLt hKq
  simpa [List.getElem?_ofFn, hip, hiq, Fin.castLE] using he

theorem scaled_spatial_gram_posSemidef (Y : Matrix (Fin p) (Fin q) ℝ)
    {c : ℝ} (hc : 0 ≤ c) : (c • (Y * Yᵀ)).PosSemidef := by
  have h : (Y * Yᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose Y
  exact h.smul hc

theorem scaled_time_gram_posSemidef (Y : Matrix (Fin p) (Fin q) ℝ)
    {c : ℝ} (hc : 0 ≤ c) : (c • (Yᵀ * Y)).PosSemidef := by
  have h : (Yᵀ * Y).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self Y
  exact h.smul hc

/-- The first K ordered eigenvalues agree even when either Gram matrix
has repeated eigenvalues or rank below K. No full-rank assumption is used. -/
theorem scaled_gram_ordered_eigenvalues_eq (Y : Matrix (Fin p) (Fin q) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hKp : K ≤ p) (hKq : K ≤ q) (i : Fin K) :
    orderedMatrixEigenvalues (c • (Y * Yᵀ)) (scaled_spatial_gram_posSemidef Y hc).isHermitian
        (Fin.castLE hKp i) =
      orderedMatrixEigenvalues (c • (Yᵀ * Y)) (scaled_time_gram_posSemidef Y hc).isHermitian
        (Fin.castLE hKq i) := by
  apply ordered_eigenvalues_eq_of_padded_charpoly _ _
    (scaled_spatial_gram_posSemidef Y hc) (scaled_time_gram_posSemidef Y hc) ?_ hKp hKq i
  simpa only [Fintype.card_fin, Matrix.mul_smul, Matrix.smul_mul] using
    Matrix.charpoly_mul_comm' Y (c • Yᵀ)

/-- The ordered spatial sample spectrum is the spectrum used by the
actual PCA estimator defined in FactorPCA, with its original normalization. -/
theorem spatial_eigenvalue_eq_pcaEigenvalue (Y : Matrix (Fin p) (Fin T) ℝ)
    (hKp : K ≤ p) (hKT : K ≤ T) (i : Fin K) :
    orderedMatrixEigenvalues (spatialSampleSecondMoment Y)
      (spatialSampleSecondMoment_isHermitian Y) (Fin.castLE hKp i) =
      pcaEigenvalues Y hKT i := by
  exact scaled_gram_ordered_eigenvalues_eq Y (inv_nonneg.mpr (Nat.cast_nonneg T)) hKp hKT i

end
end PoetFormal
