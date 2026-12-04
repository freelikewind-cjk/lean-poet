import PoetFormal.GoldbergRotation
import PoetFormal.GoldbergSphere

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ENNReal
namespace PoetFormal.Goldberg
noncomputable section

variable (k : ℕ)
private def budgetVector : Asset (k+2) := normalizedBudget (k+2)
private def populationVector : Asset (k+2) := trueDirection (k+2)
def budgetCosine : ℝ := ⟪(populationVector k),(budgetVector k)⟫
private def axis (i : Fin (k+2)) : Asset (k+2) := EuclideanSpace.basisFun (Fin (k+2)) ℝ i
private theorem axis_norm (i : Fin (k+2)) : ‖axis k i‖ = 1 := OrthonormalBasis.norm_eq_one _ _
private theorem axis_perp : ⟪axis k 0,axis k 1⟫ = 0 := by
  simp [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

/-- Build the required deterministic frame by two reflections. -/
theorem witness_frame : ∃ (U : Rot (k+2)) (q : ℝ),
    q ≠ 0 ∧ q^2 = 1-(budgetCosine k)^2 ∧
    U (axis k 0) = (budgetVector k) ∧ (populationVector k) = (budgetCosine k) • (budgetVector k) + q • U (axis k 1) := by
  let d := (populationVector k) - (budgetCosine k) • (budgetVector k)
  let q := ‖d‖
  have hz : ‖(budgetVector k)‖ = 1 := normalizedBudget_norm (by omega)
  have hb : ‖(populationVector k)‖ = 1 := trueDirection_unit (by omega)
  have hsq : q^2 = 1-(budgetCosine k)^2 := by
    dsimp only [q,d]
    rw [norm_sub_sq_real,hb,norm_smul,hz,real_inner_smul_right,Real.norm_eq_abs,mul_one,sq_abs]
    change 1^2 - 2*((budgetCosine k)*(budgetCosine k))+(budgetCosine k)^2 = 1-(budgetCosine k)^2
    ring
  have hq : q ≠ 0 := by
    have hpos : 0 < 1-(budgetCosine k)^2 := witness_transverse (by omega : 1 < (k+2))
    intro he
    rw [he] at hsq
    linarith
  let u := q⁻¹ • d
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp hq)
  have hzu : ⟪(budgetVector k),u⟫ = 0 := by
    simp [u,d,inner_sub_right,real_inner_smul_right,hz,
      real_inner_comm (budgetVector k) (populationVector k),budgetCosine]
  let R := (ℝ ∙ (axis k 0-(budgetVector k)))ᗮ.reflection
  have hr : R (axis k 0) = (budgetVector k) := Submodule.reflection_sub ((axis_norm k 0).trans hz.symm)
  let W := (ℝ ∙ (R (axis k 1)-u))ᗮ.reflection
  have hw : W (R (axis k 1)) = u := Submodule.reflection_sub (by rw [R.norm_map,(axis_norm k),hu])
  have hwz : W (budgetVector k) = (budgetVector k) := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right,hzu,← hr,R.inner_map_map,(axis_perp k),sub_zero]
  refine ⟨R.trans W,q,hq,hsq,by simpa [R.trans_apply,hr] using hwz,?_⟩
  change (populationVector k) = (budgetCosine k) • (budgetVector k) + q • W (R (axis k 1))
  rw [hw]
  simp [u,smul_smul,mul_inv_cancel₀ hq,d,add_sub_cancel]

def refVector (v : SphereSeed k) : Asset (k+2) := WithLp.toLp 2 (Fin.cons v.2 v.1)
theorem refVector_law : MeasurePreserving (refVector k) (sphereLaw k) (stdGaussian (Asset (k+2))) := by
  let σ := gaussianReal 0 1
  let splitCoords := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) => ℝ) 0
  have hp : MeasurePreserving splitCoords (white (Fin (k+2))) (σ.prod (white (Fin (k+1)))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k+2) => σ) 0
  let toE := MeasurableEquiv.toLp 2 (Fin (k+2) → ℝ)
  have htop : MeasurePreserving toE (white (Fin (k+2))) (stdGaussian (Asset (k+2))) :=
    ⟨toE.measurable,map_pi_eq_stdGaussian⟩
  have hc := htop.comp (hp.symm.comp (Measure.measurePreserving_swap (μ := white (Fin (k+1))) (ν := σ)))
  have heq : (refVector k) = toE ∘ splitCoords.symm ∘ Prod.swap := by
    funext v
    change toE (Fin.cons v.2 v.1) = toE (splitCoords.symm (v.2,v.1))
    congr 1
    apply splitCoords.injective
    rw [splitCoords.apply_symm_apply]
    apply Prod.ext
    · simp [splitCoords,MeasurableEquiv.piFinSuccAbove]
    · ext i
      simp [splitCoords,MeasurableEquiv.piFinSuccAbove]
  rw [heq]
  exact hc

def referenceSphere : Measure (Asset (k+2)) := (stdGaussian (Asset (k+2))).map unitDirection
theorem unit_meas : Measurable (unitDirection (E := (Asset (k+2)))) := by unfold unitDirection; fun_prop
instance : IsProbabilityMeasure (referenceSphere k) := by unfold referenceSphere; infer_instance

theorem referenceSphere_invariant : RotationInvariant (referenceSphere k) := by
  intro U
  unfold referenceSphere
  rw [Measure.map_map U.continuous.measurable (unit_meas k)]
  have hh : U ∘ unitDirection = unitDirection ∘ U := by
    ext x i
    simp [unitDirection]
  rw [hh,← Measure.map_map (unit_meas k) U.continuous.measurable,stdGaussian_map]

theorem referenceSphere_unit : ∀ᵐ u ∂(referenceSphere k), ‖u‖ = 1 := by
  have hr : ∀ᵐ v ∂sphereLaw k, v.2 ≠ 0 :=
    (measurePreserving_snd (μ := white (Fin (k+1))) (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae
      (by have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
          exact compl_mem_ae_iff.mpr (measure_singleton 0))
  have ha : ∀ᵐ u ∂stdGaussian (Asset (k+2)), u ≠ 0 := by
    rw [← (refVector_law k).map_eq]
    apply (ae_map_iff (refVector_law k).measurable.aemeasurable (measurableSet_singleton (0:(Asset (k+2)))).compl).mpr
    filter_upwards [hr] with v hv
    intro h
    have hh := congrArg (fun u : (Asset (k+2)) => u 0) h
    exact hv hh
  apply (ae_map_iff (unit_meas k).aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).mpr
  filter_upwards [ha] with u hu
  exact norm_smul_inv_norm (𝕜 := ℝ) hu

def directionStats (v : ℝ × (Asset (k+2))) : SpectralStats :=
  (v.1, ⟪v.2,(budgetVector k)⟫^2, ⟪v.2,(budgetVector k)⟫ * ⟪(populationVector k),v.2⟫)
theorem directionStats_meas : Measurable (directionStats k) := by unfold directionStats; fun_prop

theorem oriented_reference (U : Rot (k+2)) :
    MeasurePreserving (fun v => U (unitDirection (refVector k v))) (sphereLaw k) (referenceSphere k) := by
  have h := ((unit_meas k).measurePreserving (stdGaussian (Asset (k+2)))).comp (refVector_law k)
  exact (show MeasurePreserving U (referenceSphere k) (referenceSphere k) from ⟨U.continuous.measurable,(referenceSphere_invariant k) U⟩).comp h

theorem reference_stats (U : Rot (k+2)) (q : ℝ) (hu : U (axis k 0) = (budgetVector k))
    (hb : (populationVector k) = (budgetCosine k) • (budgetVector k) + q • U (axis k 1)) (s : ℝ) (v : SphereSeed k) :
    directionStats k (s,U (unitDirection (refVector k v))) = sphereStats (budgetCosine k) q (s,v) := by
  let L := Real.sqrt (v.2^2 + ∑ i, v.1 i ^ 2)
  have hL : ‖refVector k v‖ = L := by
    rw [← Real.sqrt_sq (norm_nonneg (refVector k v)),EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    simp [refVector,L]
  let u := unitDirection (refVector k v)
  have hcoord (i : Fin (k+2)) : ⟪axis k i,u⟫ = refVector k v i / L := by
    change ⟪EuclideanSpace.basisFun (Fin (k+2)) ℝ i, ‖refVector k v‖⁻¹ • refVector k v⟫ = _
    rw [real_inner_smul_right,EuclideanSpace.basisFun_inner,hL,div_eq_mul_inv,mul_comm]
  have hx : ⟪U u,(budgetVector k)⟫ = v.2/L := by
    rw [← hu,U.inner_map_map,real_inner_comm]
    exact hcoord 0
  have hm : ⟪(populationVector k),U u⟫ = ((budgetCosine k)*v.2+q*v.1 0)/L := by
    conv_lhs => rw [hb]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,show ⟪(budgetVector k),U u⟫ = ⟪U u,(budgetVector k)⟫ from real_inner_comm _ _,hx,U.inner_map_map,hcoord]
    change (budgetCosine k) * (v.2/L) + q * (v.1 0/L) = _
    ring
  change (s,⟪U u,(budgetVector k)⟫^2,⟪U u,(budgetVector k)⟫ * ⟪(populationVector k),U u⟫) = _
  rw [hx,hm]
  rfl

end
end PoetFormal.Goldberg
