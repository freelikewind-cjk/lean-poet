import PoetFormal.GoldbergDispersion
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import PoetFormal.GramSpectrum

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ENNReal Matrix BigOperators

namespace PoetFormal.Goldberg
noncomputable section
variable {p : ℕ}
abbrev Rot (p : ℕ) := Asset p ≃ₗᵢ[ℝ] Asset p
def col (y : Flat p) (t : Fin 6) : Asset p := WithLp.toLp 2 fun i => y (i,t)
def rotate (U : Rot p) (y : Flat p) : Flat p := fun j => U (col y j.2) j.1

@[simp] theorem col_rotate (U : Rot p) (y : Flat p) (t : Fin 6) :
    col (rotate U y) t = U (col y t) := rfl

private def flatRot (U : Rot p) : EuclideanSpace ℝ (Fin p × Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p × Fin 6) where
  toFun y := WithLp.toLp 2 (rotate U y)
  invFun y := WithLp.toLp 2 (rotate U.symm y)
  left_inv y := by ext j; exact congrFun (congrArg WithLp.ofLp (U.symm_apply_apply (col y j.2))) j.1
  right_inv y := by ext j; exact congrFun (congrArg WithLp.ofLp (U.apply_symm_apply (col y j.2))) j.1
  map_add' x y := by
    ext j
    exact congrFun (congrArg WithLp.ofLp (U.map_add (col x j.2) (col y j.2))) j.1
  map_smul' r y := by
    ext j
    exact congrFun (congrArg WithLp.ofLp (U.map_smul r (col y j.2))) j.1
  norm_map' y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (Fin p))) (t := Finset.univ)]
    apply Finset.sum_congr rfl
    intro t _
    have h := congrArg (fun r : ℝ => r^2) (U.norm_map (col y t))
    change ‖U (col y t)‖^2 = ‖col y t‖^2 at h
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h
    change (∑ i, (rotate U y (i,t))^2) = ∑ i, y (i,t)^2
    exact h

/-- Rotating every observed day by the same orthogonal map preserves the full raw white data law. -/
theorem rotate_preserving (U : Rot p) : MeasurePreserving (rotate U) (white (Fin p × Fin 6)) (white _) := by
  let e := MeasurableEquiv.toLp 2 ((Fin p × Fin 6) → ℝ)
  have hc : MeasurePreserving e (white (Fin p × Fin 6)) (stdGaussian (EuclideanSpace ℝ (Fin p × Fin 6))) :=
    ⟨e.measurable, map_pi_eq_stdGaussian⟩
  have hU : MeasurePreserving (flatRot U) (stdGaussian _) (stdGaussian _) :=
    ⟨(flatRot U).continuous.measurable,stdGaussian_map _⟩
  have hb : MeasurePreserving e.symm (stdGaussian _) (white (Fin p × Fin 6)) := hc.symm
  exact hb.comp (hU.comp hc)

private def S (y : Flat p) := spatialSampleSecondMoment (toPanel y)
def covOp (y : Flat p) := Matrix.toEuclideanCLM (𝕜 := ℝ) (S y)
def spec (y : Flat p) := orderedMatrixEigenvalues (S y) (spatialSampleSecondMoment_isHermitian _)

theorem covOp_sum (y : Flat p) (v : Asset p) :
    covOp y v = (6:ℝ)⁻¹ • ∑ t : Fin 6, ⟪col y t,v⟫ • col y t := by
  ext i
  change ((S y) *ᵥ WithLp.ofLp v) i = _
  rw [show S y = (6:ℝ)⁻¹ • (toPanel y * (toPanel y)ᵀ) by rfl,Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec]
  simp only [Pi.smul_apply,WithLp.ofLp_smul,WithLp.ofLp_sum, Finset.sum_apply,smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  simp [dotProduct,EuclideanSpace.inner_eq_star_dotProduct,col,toPanel,mul_comm]

theorem covOp_rotate (U : Rot p) (y : Flat p) (v : Asset p) :
    covOp (rotate U y) (U v) = U (covOp y v) := by
  rw [covOp_sum,covOp_sum,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp [col_rotate]

theorem spec_rotate (U : Rot p) (y : Flat p) : spec (rotate U y) = spec y := by
  let H := Matrix.isSymmetric_toEuclideanLin_iff.mpr (spatialSampleSecondMoment_isHermitian (toPanel y))
  let b := H.eigenvectorBasis (show Module.finrank ℝ (Asset p) = p by simp)
  let A := (covOp (rotate U y)).toLinearMap
  have HA := Matrix.isSymmetric_toEuclideanLin_iff.mpr (spatialSampleSecondMoment_isHermitian (toPanel (rotate U y)))
  apply eigenvalues_eq_of_ordered_basis A HA (by simp) (b.map U) (spec y)
    (H.eigenvalues_antitone (by simp))
  intro i
  change covOp (rotate U y) (U (b i)) = _ • U (b i)
  rw [covOp_rotate,← map_smul]
  exact congrArg U (H.apply_eigenvectorBasis (by simp) i)

theorem gap_rotate (hp : 0 < p) (U : Rot p) (y : Flat p) :
    relativeGap hp (toPanel (rotate U y)) = relativeGap hp (toPanel y) := by
  change (let ev := spec (rotate U y); _) = _
  unfold relativeGap
  rw [show orderedMatrixEigenvalues _ (spatialSampleSecondMoment_isHermitian (toPanel (rotate U y))) =
    orderedMatrixEigenvalues _ (spatialSampleSecondMoment_isHermitian (toPanel y)) from spec_rotate U y]

variable {k : ℕ}

private theorem unit_eigen_sign {y : Flat (k+2)} (hs : ∀ i, i ≠ 0 → spec y i ≠ spec y 0)
    {v : Asset (k+2)} (hv : ‖v‖ = 1) (he : covOp y v = spec y 0 • v) :
    let H := Matrix.isSymmetric_toEuclideanLin_iff.mpr (spatialSampleSecondMoment_isHermitian (toPanel y))
    let u := H.eigenvectorBasis (by simp : Module.finrank ℝ (Asset (k+2)) = k+2) 0
    v = u ∨ v = -u := by
  let H := Matrix.isSymmetric_toEuclideanLin_iff.mpr (spatialSampleSecondMoment_isHermitian (toPanel y))
  let b := H.eigenvectorBasis (by simp : Module.finrank ℝ (Asset (k+2)) = k+2)
  have hc : ∀ i : Fin (k+2), i ≠ 0 → b.repr v i = 0 := by
    intro i hi
    have hh := H.eigenvectorBasis_apply_self_apply (by simp : Module.finrank ℝ (Asset (k+2)) = k+2) v i
    change b.repr (covOp y v) i = spec y i * b.repr v i at hh
    rw [he,map_smul] at hh
    change spec y 0 * b.repr v i = spec y i * b.repr v i at hh
    exact (mul_eq_mul_right_iff.mp hh).resolve_left (Ne.symm (hs i hi))
  have hv' : v = b.repr v 0 • b 0 := by
    calc
      v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
      _ = _ := Finset.sum_eq_single 0 (fun i _ hi => by rw [hc i hi,zero_smul]) (by simp)
  have hnorm := congrArg norm hv'
  rw [hv,norm_smul,b.norm_eq_one, mul_one,Real.norm_eq_abs] at hnorm
  have hsign : b.repr v 0 = 1 ∨ b.repr v 0 = -1 := by
    rcases le_total 0 (b.repr v 0) with h|h
    · exact Or.inl (by rwa [abs_of_nonneg h,eq_comm] at hnorm)
    · exact Or.inr (by rw [abs_of_nonpos h] at hnorm; linarith)
  rcases hsign with hh|hh
  · exact Or.inl (by simpa [hh] using hv')
  · exact Or.inr (by simpa [hh] using hv')

/-- With simple spectrum, rotating the raw panel rotates its selected principal line. -/
theorem leading_rotate_sign (U : Rot (k+2)) (y : Flat (k+2)) (hs : ∀ i, i ≠ 0 → spec y i ≠ spec y 0) :
    let H := fun v : Flat (k+2) => leadingDirection (by omega : 0 < k+2) (toPanel v)
    H (rotate U y) = U (H y) ∨ H (rotate U y) = -U (H y) := by
  let H := fun v : Flat (k+2) => leadingDirection (by omega : 0 < k+2) (toPanel v)
  have hE (v : Flat (k+2)) : covOp v (H v) = spec v 0 • H v := leading_eq _ _
  have hn (v : Flat (k+2)) : ‖H v‖ = 1 := leading_unit _ _
  have hs' : ∀ i, i ≠ 0 → spec (rotate U y) i ≠ spec (rotate U y) 0 := by rwa [spec_rotate]
  have a := unit_eigen_sign hs' (hn _) (hE (rotate U y))
  have he : covOp (rotate U y) (U (H y)) = spec (rotate U y) 0 • U (H y) := by
    rw [covOp_rotate,hE,map_smul,spec_rotate]
  have b := unit_eigen_sign hs' (by simpa using hn y) he
  change H (rotate U y) = U (H y) ∨ H (rotate U y) = -U (H y)
  rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> simp

end
end PoetFormal.Goldberg
