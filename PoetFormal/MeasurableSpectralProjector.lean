import PoetFormal.MeasurableOrthonormalFrame
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Explicit measurable spectral projections with eigenvalue collisions

The product omits factors with the target eigenvalue. Repeated eigenvalues
are allowed: on the target eigenspace every factor acts as one, and on any
other eigenspace at least one factor acts as zero. No eigenvector choice
enters the definition or its measurability proof.
-/

open MeasureTheory
open scoped BigOperators

namespace PoetFormal
noncomputable section

variable {E Ω : Type*} {n : ℕ} [NormedAddCommGroup E]

section Operators
variable [NormedSpace ℝ E]

def spectralFactor (A : E →L[ℝ] E) (a b : ℝ) : E →L[ℝ] E :=
  if b = a then 1 else (a - b)⁻¹ • (A - b • 1)

def spectralCoefficient (a b t : ℝ) : ℝ :=
  if b = a then 1 else (a - b)⁻¹ * (t - b)

def spectralProjector (A : E →L[ℝ] E) (ev : Fin n → ℝ) (i : Fin n) : E →L[ℝ] E :=
  ((List.finRange n).map fun j => spectralFactor A (ev i) (ev j)).prod

theorem spectralFactor_apply_eigen (A : E →L[ℝ] E) (a b t : ℝ) (v : E)
    (hv : A v = t • v) :
    spectralFactor A a b v = spectralCoefficient a b t • v := by
  classical
  by_cases h : b = a
  · simp [spectralFactor, spectralCoefficient, h]
  · simp only [spectralFactor, spectralCoefficient, ite_eq_right h,
      smul_apply, sub_apply,
      one_apply_eq_self, hv, ← sub_smul, smul_smul]

theorem spectralProduct_apply_eigen (A : E →L[ℝ] E) (ev : Fin n → ℝ)
    (a t : ℝ) (v : E) (hv : A v = t • v) (l : List (Fin n)) :
    (l.map (fun j => spectralFactor A a (ev j))).prod v =
      (l.map (fun j => spectralCoefficient a (ev j) t)).prod • v := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih,
      map_smul, spectralFactor_apply_eigen A a (ev j) t v hv, smul_smul]
    rw [mul_comm]

theorem spectralCoefficient_self (a b : ℝ) : spectralCoefficient a b a = 1 := by
  classical
  by_cases h : b = a
  · simp [spectralCoefficient, h]
  · simp [spectralCoefficient, h, sub_ne_zero.mpr (Ne.symm h)]

theorem spectralProjector_apply_eigen (A : E →L[ℝ] E) (ev : Fin n → ℝ)
    (i j : Fin n) (v : E) (hv : A v = ev j • v) :
    spectralProjector A ev i v = if ev j = ev i then v else 0 := by
  classical
  rw [spectralProjector, spectralProduct_apply_eigen A ev (ev i) (ev j) v hv]
  by_cases h : ev j = ev i
  · simp [h, spectralCoefficient_self]
  · rw [ite_eq_right h]
    have hz : (List.map (fun k => spectralCoefficient (ev i) (ev k) (ev j))
        (List.finRange n)).prod = 0 := by
      apply List.prod_eq_zero_iff.mpr
      apply List.mem_map.mpr
      exact ⟨j, List.mem_finRange j, by simp [spectralCoefficient, h]⟩
    rw [hz, zero_smul]

end Operators

section Basis
variable [InnerProductSpace ℝ E]

theorem spectralProjector_apply_basis (A : E →L[ℝ] E) (ev : Fin n → ℝ)
    (b : OrthonormalBasis (Fin n) ℝ E) (hb : ∀ j, A (b j) = ev j • b j)
    (i j : Fin n) :
    spectralProjector A ev i (b j) = if ev j = ev i then b j else 0 :=
  spectralProjector_apply_eigen A ev i j (b j) (hb j)

theorem spectralProjector_eigen (A : E →L[ℝ] E) (ev : Fin n → ℝ)
    (b : OrthonormalBasis (Fin n) ℝ E) (hb : ∀ j, A (b j) = ev j • b j)
    (i : Fin n) (v : E) :
    A (spectralProjector A ev i v) = ev i • spectralProjector A ev i v := by
  classical
  have he : (A * spectralProjector A ev i).toLinearMap =
      (ev i • spectralProjector A ev i).toLinearMap := by
    apply b.toBasis.ext
    intro j
    change A (spectralProjector A ev i (b j)) = ev i • spectralProjector A ev i (b j)
    rw [spectralProjector_apply_basis A ev b hb]
    split_ifs with h
    · rw [hb j, h]
    · simp
  exact LinearMap.congr_fun he v

theorem spectralProjector_idempotent (A : E →L[ℝ] E) (ev : Fin n → ℝ)
    (b : OrthonormalBasis (Fin n) ℝ E) (hb : ∀ j, A (b j) = ev j • b j)
    (i : Fin n) (v : E) :
    spectralProjector A ev i (spectralProjector A ev i v) = spectralProjector A ev i v := by
  simpa using spectralProjector_apply_eigen A ev i i _ (spectralProjector_eigen A ev b hb i v)

end Basis

section Measurable
variable [NormedSpace ℝ E] [MeasurableSpace Ω] [FiniteDimensional ℝ E]

theorem spectralFactor_measurable (A : Ω → E →L[ℝ] E) (a b : Ω → ℝ)
    (hA : Measurable A) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun ω => spectralFactor (A ω) (a ω) (b ω) := by
  apply Measurable.ite (measurableSet_eq_fun hb ha) measurable_const
  exact (ha.sub hb).inv.smul (hA.sub (hb.smul measurable_const))

theorem spectralProjector_measurable (A : Ω → E →L[ℝ] E) (ev : Ω → Fin n → ℝ)
    (hA : Measurable A) (hev : ∀ j, Measurable fun ω => ev ω j) (i : Fin n) :
    Measurable fun ω => spectralProjector (A ω) (ev ω) i := by
  have hm : ∀ l : List (Fin n),
      Measurable fun ω => (l.map fun j => spectralFactor (A ω) (ev ω i) (ev ω j)).prod := by
    intro l
    induction l with
    | nil => exact measurable_const
    | cons j l ih =>
      exact (spectralFactor_measurable A _ _ hA (hev i) (hev j)).mul ih
  exact hm (List.finRange n)

end Measurable
end
end PoetFormal
