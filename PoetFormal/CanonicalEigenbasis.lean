import PoetFormal.MeasurableSpectralProjector
import PoetFormal.OrderedEigenframe

/-!
# A measurable ordered eigenbasis without a simple-spectrum assumption

Project a fixed coordinate basis onto each ordered eigenspace, in blocks.
Ordered Gram--Schmidt removes the redundant columns. Its remaining vectors
are eigenvectors in decreasing eigenvalue order. The spectrum is matched
with multiplicity to mathlib's sorted eigenvalues by the characteristic
polynomial, rather than by any arbitrary eigenvector choice.
-/

open MeasureTheory InnerProductSpace
open scoped BigOperators

namespace PoetFormal
noncomputable section

variable {E Ω : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spectralColumns (A : E →L[ℝ] E) (ev : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) ℝ E) (k : Fin (n * n)) : E :=
  spectralProjector A ev k.divNat (e k.modNat)

theorem spectralColumns_pair (A : E →L[ℝ] E) (ev : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) ℝ E) (i j : Fin n) :
    spectralColumns A ev e (finProdFinEquiv (i, j)) = spectralProjector A ev i (e j) := by
  change spectralProjector A ev (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (e (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = _
  rw [Equiv.symm_apply_apply]

theorem spectralColumns_span (A : E →L[ℝ] E) (ev : Fin n → ℝ)
    (e b : OrthonormalBasis (Fin n) ℝ E) (hb : ∀ i, A (b i) = ev i • b i) :
    Submodule.span ℝ (Set.range (spectralColumns A ev e)) = ⊤ := by
  apply top_unique
  rw [← b.toBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  change b i ∈ Submodule.span ℝ (Set.range (spectralColumns A ev e))
  have hi : spectralProjector A ev i (b i) = b i := by
    simpa using spectralProjector_apply_basis A ev b hb i i
  rw [← hi, ← e.sum_repr (b i), map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨finProdFinEquiv (i, j), spectralColumns_pair A ev e i j⟩

theorem spectralColumns_eigen (A : E →L[ℝ] E) (ev : Fin n → ℝ)
    (e b : OrthonormalBasis (Fin n) ℝ E) (hb : ∀ i, A (b i) = ev i • b i)
    (k : Fin (n * n)) :
    A (spectralColumns A ev e k) = ev k.divNat • spectralColumns A ev e k :=
  spectralProjector_eigen A ev b hb k.divNat (e k.modNat)

theorem spectralColumns_values_antitone (ev : Fin n → ℝ) (he : Antitone ev) :
    Antitone (fun k : Fin (n * n) => ev k.divNat) := by
  intro i j hij
  apply he
  change i.val / n ≤ j.val / n
  exact Nat.div_le_div_right hij

variable [FiniteDimensional ℝ E]

def canonicalEigenbasis (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (hd : Module.finrank ℝ E = n) (e : OrthonormalBasis (Fin n) ℝ E) :
    OrthonormalBasis (Fin n) ℝ E :=
  orderedGSBasis (spectralColumns A (hA.eigenvalues hd) e)
    (spectralColumns_span A _ e (hA.eigenvectorBasis hd) (hA.apply_eigenvectorBasis hd)) hd

theorem canonicalEigenbasis_eigen (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (hd : Module.finrank ℝ E = n) (e : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) :
    A (canonicalEigenbasis A hA hd e i) =
      hA.eigenvalues hd i • canonicalEigenbasis A hA hd e i := by
  let f := spectralColumns A (hA.eigenvalues hd) e
  let v := fun k : Fin (n * n) => hA.eigenvalues hd k.divNat
  have hf : ∀ k, A.toLinearMap (f k) = v k • f k :=
    spectralColumns_eigen A _ e (hA.eigenvectorBasis hd) (hA.apply_eigenvectorBasis hd)
  have hs := spectralColumns_span A (hA.eigenvalues hd) e
    (hA.eigenvectorBasis hd) (hA.apply_eigenvectorBasis hd)
  have ho := orderedGSBasis_eigen A.toLinearMap hA f v hf hs hd
  have he := eigenvalues_eq_of_ordered_basis A.toLinearMap hA hd (orderedGSBasis f hs hd)
    (fun k => v (orderedGSIndex f hs hd k))
    (orderedGS_eigenvalues_antitone f v
      (spectralColumns_values_antitone _ (hA.eigenvalues_antitone hd)) hs hd) ho
  change A.toLinearMap (orderedGSBasis f hs hd i) =
    hA.eigenvalues hd i • orderedGSBasis f hs hd i
  rw [congrFun he i]
  exact ho i

section Measurable
variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
theorem spectralColumns_measurable (A : Ω → E →L[ℝ] E) (ev : Ω → Fin n → ℝ)
    (hA : Measurable A) (he : ∀ j, Measurable fun ω => ev ω j)
    (e : OrthonormalBasis (Fin n) ℝ E) (k : Fin (n * n)) :
    Measurable fun ω => spectralColumns (A ω) (ev ω) e k :=
  (spectralProjector_measurable A ev hA he k.divNat).apply_continuousLinearMap (e k.modNat)

theorem canonicalEigenbasis_measurable (A : Ω → E →L[ℝ] E)
    (hA : ∀ ω, (A ω).toLinearMap.IsSymmetric) (hd : Module.finrank ℝ E = n)
    (hAm : Measurable A) (hev : ∀ j, Measurable fun ω => (hA ω).eigenvalues hd j)
    (e : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) :
    Measurable fun ω => canonicalEigenbasis (A ω) (hA ω) hd e i := by
  apply orderedGSBasis_measurable
  exact spectralColumns_measurable A _ hAm hev e

end Measurable
end
end PoetFormal
