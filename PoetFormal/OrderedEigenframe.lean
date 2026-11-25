import PoetFormal.MeasurableOrthonormalFrame
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Gram--Schmidt preserves eigenspaces of a symmetric operator

Inputs may be zero or repeated. Subtractions from another eigenspace vanish;
subtractions within the same eigenspace remain in it.
-/

open InnerProductSpace
open scoped BigOperators

namespace PoetFormal
noncomputable section

variable {E : Type*} {m n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_eq_zero_of_distinct_eigenvalues (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    {a b : ℝ} {v w : E} (hv : A v = a • v) (hw : A w = b • w) (hab : a ≠ b) :
    inner ℝ v w = 0 := by
  have h := hA v w
  rw [hv, hw, real_inner_smul_left, real_inner_smul_right] at h
  by_contra hn
  exact hab (mul_right_cancel₀ hn h)

theorem gramSchmidt_eigen (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    (f : Fin m → E) (ev : Fin m → ℝ) (hf : ∀ i, A (f i) = ev i • f i) (i : Fin m) :
    A (gramSchmidt ℝ f i) = ev i • gramSchmidt ℝ f i := by
  induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin m → Fin m → Prop)).induction with
  | h i ih =>
    have heq : gramSchmidt ℝ f i = f i - ∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ f j) (f i) / ‖gramSchmidt ℝ f j‖ ^ 2) •
          gramSchmidt ℝ f j :=
      eq_sub_of_add_eq (gramSchmidt_def'' ℝ f i).symm
    rw [heq, map_sub, map_sum, hf i, smul_sub, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjA := ih j (Finset.mem_Iio.mp hj)
    by_cases h : ev j = ev i
    · rw [map_smul, hjA, h, smul_comm]
    · rw [inner_eq_zero_of_distinct_eigenvalues A hA hjA (hf i) h]
      simp

theorem gramSchmidtNormed_eigen (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    (f : Fin m → E) (ev : Fin m → ℝ) (hf : ∀ i, A (f i) = ev i • f i) (i : Fin m) :
    A (gramSchmidtNormed ℝ f i) = ev i • gramSchmidtNormed ℝ f i := by
  rw [gramSchmidtNormed, map_smul, gramSchmidt_eigen A hA f ev hf i, smul_comm]

def orderedGSIndex (f : Fin m → E) (hs : Submodule.span ℝ (Set.range f) = ⊤)
    (hd : Module.finrank ℝ E = n) : Fin n ↪o Fin m :=
  (nonzeroSupport (gramSchmidtNormed ℝ f)).orderEmbOfFin ((nonzeroGS_card f hs).trans hd)

theorem orderedGSBasis_apply_index (f : Fin m → E)
    (hs : Submodule.span ℝ (Set.range f) = ⊤) (hd : Module.finrank ℝ E = n) (i : Fin n) :
    orderedGSBasis f hs hd i = gramSchmidtNormed ℝ f (orderedGSIndex f hs hd i) := by
  simp only [orderedGSBasis, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
    nonzeroGSBasis, OrthonormalBasis.coe_mk, orderedGSIndex]
  rfl

theorem orderedGSBasis_eigen (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    (f : Fin m → E) (ev : Fin m → ℝ) (hf : ∀ i, A (f i) = ev i • f i)
    (hs : Submodule.span ℝ (Set.range f) = ⊤) (hd : Module.finrank ℝ E = n) (i : Fin n) :
    A (orderedGSBasis f hs hd i) =
      ev (orderedGSIndex f hs hd i) • orderedGSBasis f hs hd i := by
  rw [orderedGSBasis_apply_index]
  exact gramSchmidtNormed_eigen A hA f ev hf _

theorem orderedGS_eigenvalues_antitone (f : Fin m → E) (ev : Fin m → ℝ)
    (he : Antitone ev) (hs : Submodule.span ℝ (Set.range f) = ⊤)
    (hd : Module.finrank ℝ E = n) :
    Antitone fun i => ev (orderedGSIndex f hs hd i) :=
  he.comp_monotone (orderedGSIndex f hs hd).monotone

/-- Any ordered eigenbasis has exactly the library's sorted eigenvalue list,
including algebraic multiplicities. -/
theorem eigenvalues_eq_of_ordered_basis [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (hd : Module.finrank ℝ E = n)
    (b : OrthonormalBasis (Fin n) ℝ E) (ev : Fin n → ℝ)
    (he : Antitone ev) (hb : ∀ i, A (b i) = ev i • b i) :
    hA.eigenvalues hd = ev := by
  classical
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal ev := by
    ext i j
    simp [LinearMap.toMatrix_apply, hb, Matrix.diagonal_apply]
    grind
  have hr : A.charpoly.roots = (List.ofFn ev : Multiset ℝ) := by
    rw [← A.charpoly_toMatrix b.toBasis, hmat, Matrix.charpoly_diagonal,
      Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have hr' := hA.roots_charpoly_eq_eigenvalues hd
  have heq : (List.ofFn (hA.eigenvalues hd) : Multiset ℝ) = (List.ofFn ev : Multiset ℝ) := by
    rw [hr] at hr'
    simpa [Fin.univ_val_map, Function.comp_def] using hr'.symm
  apply List.ofFn_inj.mp
  exact (Multiset.coe_eq_coe.mp heq).eq_of_sortedGE
    (hA.eigenvalues_antitone hd).sortedGE_ofFn he.sortedGE_ofFn

end
end PoetFormal
