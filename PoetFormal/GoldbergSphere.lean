import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal Topology

namespace PoetFormal.Goldberg
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Orthogonal invariance of a finite measure, as a property of the measure itself. -/
def RotationInvariant (μ : Measure E) : Prop :=
  ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U = μ

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem radial_charFun {μ : Measure E} (hi : RotationInvariant μ)
    {v w : E} (h : ‖v‖ = ‖w‖) : charFun μ v = charFun μ w := by
  let U := (ℝ ∙ (v-w))ᗮ.reflection
  have hU : U v = w := Submodule.reflection_sub h
  have hmp : MeasurePreserving U μ μ := ⟨U.continuous.measurable,hi U⟩
  have hp := hmp.integral_comp U.toHomeomorph.measurableEmbedding
    (fun x : E => Complex.exp ((⟪x,w⟫ : ℝ) * Complex.I))
  rw [charFun_apply,charFun_apply]
  convert hp using 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [← hU,U.inner_map_map]

/-- The rotation-invariant probability on the unit sphere is unique.
Test at two independent unit directions and swap the integrals. -/
theorem sphere_probability_unique {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : RotationInvariant μ) (hν : RotationInvariant ν)
    (hμ₁ : ∀ᵐ x ∂μ, ‖x‖ = 1) (hν₁ : ∀ᵐ x ∂ν, ‖x‖ = 1) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  let K := fun x y : E => Complex.exp ((⟪x,‖t‖ • y⟫ : ℝ) * Complex.I)
  have hK : Integrable (Function.uncurry K) (μ.prod ν) := by
    apply (integrable_const (μ := μ.prod ν) (1:ℝ)).mono'
    · dsimp [Function.uncurry,K]
      fun_prop
    · exact .of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have hleft : (∫ y, ∫ x, K x y ∂μ ∂ν) = charFun μ t := by
    calc
      _ = ∫ _, charFun μ t ∂ν := by
        apply integral_congr_ae
        filter_upwards [hν₁] with y hy
        exact radial_charFun hμ (by simp [norm_smul,hy] : ‖‖t‖ • y‖ = ‖t‖)
      _ = _ := by simp
  have hright : (∫ x, ∫ y, K x y ∂ν ∂μ) = charFun ν t := by
    calc
      _ = ∫ _, charFun ν t ∂μ := by
        apply integral_congr_ae
        filter_upwards [hμ₁] with x hx
        apply Eq.trans _ (radial_charFun hν (by simp [norm_smul,hx] : ‖‖t‖ • x‖ = ‖t‖))
        apply integral_congr_ae
        filter_upwards with y
        simp only [K,real_inner_smul_right,real_inner_comm y x]
      _ = _ := by simp
  exact hleft.symm.trans ((integral_integral_swap hK).symm.trans hright)

theorem sphere_finite_eq {μ ν : Measure E} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hμ : RotationInvariant μ) (hν : RotationInvariant ν)
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1) (ht : ∀ᵐ x ∂ν, ‖x‖ = 1) :
    μ = μ univ • ν := by
  by_cases h0 : μ univ = 0
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [hμ0]
  let c := μ univ
  have hc : c ≠ ∞ := measure_ne_top _ _
  let ρ := c⁻¹ • μ
  have : IsProbabilityMeasure ρ := ⟨by
    change c⁻¹ * c = 1
    exact ENNReal.inv_mul_cancel h0 hc⟩
  have hρ : RotationInvariant ρ := by
    intro U
    change (c⁻¹ • μ).map U = c⁻¹ • μ
    rw [Measure.map_smul _ U.continuous.aemeasurable,hμ U]
  have hsρ : ∀ᵐ x ∂ρ, ‖x‖ = 1 :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hc)).mpr hs
  have he := sphere_probability_unique hρ hν hsρ ht
  have himp := congrArg (fun Q : Measure E => c • Q) he
  change c • (c⁻¹ • μ) = c • ν at himp
  rw [smul_smul,ENNReal.mul_inv_cancel (show c ≠ 0 from h0) hc,one_smul] at himp
  exact himp

/-- Conditioning on any measurable set of spectral gaps leaves the angular law uniform. -/
theorem joint_sphere_product {A : Type*} [MeasurableSpace A] (P : Measure (A × E))
    [IsProbabilityMeasure P] (σ : Measure E) [IsProbabilityMeasure σ] (hσ : RotationInvariant σ)
    (hs : ∀ᵐ v ∂P, ‖v.2‖ = 1) (ht : ∀ᵐ x ∂σ, ‖x‖ = 1)
    (hP : ∀ U : E ≃ₗᵢ[ℝ] E, P.map (Prod.map id U) = P) :
    P = (P.map Prod.fst).prod σ := by
  symm
  apply Measure.prod_eq
  intro s t hS hT
  let θ := (P.restrict (Prod.fst ⁻¹' s)).map Prod.snd
  have hθ (b : Set E) (hb : MeasurableSet b) : θ b = P (s ×ˢ b) := by
    rw [show θ b = _ from Measure.map_apply measurable_snd hb,
      Measure.restrict_apply (measurable_snd hb)]
    congr 1
    ext v
    exact and_comm
  have hInv : RotationInvariant θ := by
    intro U
    ext b hb
    rw [Measure.map_apply U.continuous.measurable hb,hθ _ (U.continuous.measurable hb),hθ _ hb]
    have hm : Measurable (Prod.map (id : A → A) U) := measurable_id.prodMap U.continuous.measurable
    have he := Measure.map_apply (μ := P) hm (hS.prod hb)
    rw [hP U] at he
    exact he.symm
  have ha : ∀ᵐ x ∂θ, ‖x‖ = 1 := by
    apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).mpr
    exact ae_restrict_of_ae hs
  have hfu : θ univ = (P.map Prod.fst) s := by
    rw [hθ _ MeasurableSet.univ,Measure.map_apply measurable_fst hS]
    congr 1
    ext v
    simp
  rw [← hθ _ hT, sphere_finite_eq hInv hσ ha ht, Measure.smul_apply, hfu, smul_eq_mul]

end
end PoetFormal.Goldberg
