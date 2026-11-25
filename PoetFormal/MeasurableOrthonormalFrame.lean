import PoetFormal.MeasurableGramSchmidt
import Mathlib.Data.Finset.Sort

/-!
# Ordered measurable orthonormal bases from finite spanning families

Remove zero Gram--Schmidt outputs in their original order. The selection
depends on a finite measurable support, so its coordinates are measurable
even when the rank of input prefixes changes.
-/

open MeasureTheory InnerProductSpace

namespace PoetFormal
noncomputable section

variable {E Ω : Type*} {m n : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def nonzeroSupport (v : Fin m → E) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => v i ≠ 0

omit [InnerProductSpace ℝ E] in
@[simp] theorem mem_nonzeroSupport (v : Fin m → E) (i : Fin m) :
    i ∈ nonzeroSupport v ↔ v i ≠ 0 := by
  classical
  simp [nonzeroSupport]

theorem span_nonzeroSupport (v : Fin m → E) :
    Submodule.span ℝ (Set.range fun i : nonzeroSupport v => v i) =
      Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro x ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    by_cases hi : v i = 0
    · rw [hi]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, (mem_nonzeroSupport v i).mpr hi⟩, rfl⟩

theorem nonzeroGS_orthonormal (f : Fin m → E) :
    Orthonormal ℝ (fun i : nonzeroSupport (gramSchmidtNormed ℝ f) =>
      gramSchmidtNormed ℝ f i) := by
  exact (gramSchmidtNormed_orthonormal' (𝕜 := ℝ) f).comp
    (fun i : nonzeroSupport (gramSchmidtNormed ℝ f) =>
      ⟨i.val, (mem_nonzeroSupport _ _).mp i.prop⟩)
    (fun i j hij => Subtype.ext
      (congrArg (fun x : {i : Fin m | gramSchmidtNormed ℝ f i ≠ 0} => x.val) hij))

def nonzeroGSBasis (f : Fin m → E)
    (hf : Submodule.span ℝ (Set.range f) = ⊤) :
    OrthonormalBasis (nonzeroSupport (gramSchmidtNormed ℝ f)) ℝ E :=
  OrthonormalBasis.mk (nonzeroGS_orthonormal f) (by
    rw [span_nonzeroSupport, span_gramSchmidtNormed_range, span_gramSchmidt, hf])

theorem nonzeroGS_card (f : Fin m → E)
    (hf : Submodule.span ℝ (Set.range f) = ⊤) :
    (nonzeroSupport (gramSchmidtNormed ℝ f)).card = Module.finrank ℝ E := by
  simpa using (Module.finrank_eq_card_basis (nonzeroGSBasis f hf).toBasis).symm

def orderedGSBasis (f : Fin m → E)
    (hf : Submodule.span ℝ (Set.range f) = ⊤) (hd : Module.finrank ℝ E = n) :
    OrthonormalBasis (Fin n) ℝ E :=
  (nonzeroGSBasis f hf).reindex
    ((nonzeroSupport (gramSchmidtNormed ℝ f)).orderIsoOfFin
      ((nonzeroGS_card f hf).trans hd)).toEquiv.symm

def pickFromSupport (s : Finset (Fin m)) (v : Fin m → E) (k : ℕ) : E :=
  if h : k < s.card then v (s.orderEmbOfFin rfl ⟨k, h⟩) else 0

def orderedNonzero (v : Fin m → E) (k : ℕ) : E :=
  pickFromSupport (nonzeroSupport v) v k

theorem orderedGSBasis_apply (f : Fin m → E)
    (hf : Submodule.span ℝ (Set.range f) = ⊤) (hd : Module.finrank ℝ E = n)
    (k : Fin n) :
    orderedGSBasis f hf hd k = orderedNonzero (gramSchmidtNormed ℝ f) k.val := by
  have hc := (nonzeroGS_card f hf).trans hd
  have hk : k.val < (nonzeroSupport (gramSchmidtNormed ℝ f)).card := by
    rw [hc]; exact k.isLt
  simp only [orderedGSBasis, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
    nonzeroGSBasis, OrthonormalBasis.coe_mk,
    orderedNonzero, pickFromSupport, dite_eq_left hk]
  congr 1

section Measurable
variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] in
theorem nonzeroSupport_measurable (v : Ω → Fin m → E)
    (hv : ∀ i, Measurable fun ω => v ω i) :
    Measurable fun ω => nonzeroSupport (v ω) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_nonzeroSupport]
  exact measurableSet_setOfPred.mp ((hv i) (measurableSet_singleton 0)).compl

omit [InnerProductSpace ℝ E] in
theorem orderedNonzero_measurable (v : Ω → Fin m → E)
    (hv : ∀ i, Measurable fun ω => v ω i) (k : ℕ) :
    Measurable fun ω => orderedNonzero (v ω) k := by
  have hp : Measurable (fun z : Ω × Finset (Fin m) => pickFromSupport z.2 (v z.1) k) := by
    apply measurable_from_prod_countable_left
    intro s
    dsimp only [pickFromSupport]
    split_ifs
    · exact hv (s.orderEmbOfFin rfl ⟨k, ‹k < s.card›⟩)
    · exact measurable_const
  exact hp.comp (measurable_id.prodMk (nonzeroSupport_measurable v hv))

theorem orderedGSBasis_measurable (f : Ω → Fin m → E)
    (hf : ∀ i, Measurable fun ω => f ω i)
    (hs : ∀ ω, Submodule.span ℝ (Set.range (f ω)) = ⊤)
    (hd : Module.finrank ℝ E = n) (k : Fin n) :
    Measurable fun ω => orderedGSBasis (f ω) (hs ω) hd k := by
  simp_rw [orderedGSBasis_apply]
  exact orderedNonzero_measurable _ (gramSchmidtNormed_measurable f hf) _

end Measurable
end
end PoetFormal
