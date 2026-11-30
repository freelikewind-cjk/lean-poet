import PoetFormal.DCCJointTransition
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Moments.Variance

/-! A stationary distribution for the full finite-support DCC transition. -/

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped BigOperators ENNReal BoundedContinuousFunction Matrix

namespace PoetFormal.DCC

noncomputable section

/-- Every update takes values in this state space, even from an unbounded start. -/
abbrev FullBiasCompactState (d : ℕ) :=
  BiasInnovationSeed × (Fin d → Set.Icc (-fullBiasStateRadius) fullBiasStateRadius)

private def compactStart (d : ℕ) : FullBiasCompactState d :=
  ((false, false, false), fun _ => ⟨0, neg_nonpos.mpr fullBiasStateRadius_nonneg,
    fullBiasStateRadius_nonneg⟩)

private abbrev FullBiasInnovation (d : ℕ) := BiasInnovationSeed × SignState (d+1)

private def compactAdvance {d : ℕ} (x : FullBiasCompactState d) (z : FullBiasInnovation d) :
    FullBiasCompactState d :=
  let state := (x.1, fun i => (x.2 i : ℝ))
  (z.1, fun i => ⟨(fullBiasAdvance state z.1 z.2).2 i,
    abs_le.mp (fullBiasAdvance_bounded state z.1 z.2 i)⟩)

private theorem compactAdvance_continuous {d : ℕ} (z : FullBiasInnovation d) :
    Continuous (fun x : FullBiasCompactState d => compactAdvance x z) := by
  apply continuous_prod_of_discrete_left.mpr
  intro last
  apply continuous_const.prodMk
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  refine (continuous_apply i).comp ((fullBiasAdvance_aux_continuous last z.1 z.2).comp ?_)
  exact continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)

private theorem compactAdvance_measurable (d : ℕ) :
    Measurable (fun p : FullBiasCompactState d × FullBiasInnovation d => compactAdvance p.1 p.2) := by
  apply (continuous_prod_of_discrete_right.mpr (compactAdvance_continuous (d := d))).measurable

private def compactInnovationKernel (d : ℕ) :
    Kernel (FullBiasCompactState d) (FullBiasInnovation d) where
  toFun x := fullBiasTransitionLaw d x.1
  measurable' := (Measurable.of_discrete : Measurable (fullBiasTransitionLaw d)).comp measurable_fst

private instance (d : ℕ) : IsMarkovKernel (compactInnovationKernel d) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (fullBiasTransitionLaw d x.1)
    infer_instance

/-- The bounded state transition uses exactly the previously constructed
innovation law and update. -/
def fullBiasCompactKernel (d : ℕ) : Kernel (FullBiasCompactState d) (FullBiasCompactState d) :=
  (Kernel.id.prod (compactInnovationKernel d)).map (fun p => compactAdvance p.1 p.2)

instance (d : ℕ) : IsMarkovKernel (fullBiasCompactKernel d) := by
  unfold fullBiasCompactKernel
  exact Kernel.IsMarkovKernel.map _ (compactAdvance_measurable d)

theorem fullBiasCompactKernel_integral {d : ℕ} (x : FullBiasCompactState d)
    (g : FullBiasCompactState d → ℝ) (hg : Measurable g) :
    (∫ y, g y ∂fullBiasCompactKernel d x) =
      fullBiasTransitionMean x.1 (fun s ξ => g (compactAdvance x (s,ξ))) := by
  rw [fullBiasCompactKernel, Kernel.map_apply _ (compactAdvance_measurable d),
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (compactAdvance_measurable d) measurable_prodMk_left,
    integral_map ((compactAdvance_measurable d).comp measurable_prodMk_left).aemeasurable
      hg.aestronglyMeasurable]
  exact fullBiasTransitionLaw_integral (d := d) x.1 (fun s ξ => g (compactAdvance x (s,ξ)))

theorem fullBiasCompactKernel_seed_integral {d : ℕ} (x : FullBiasCompactState d)
    (g : BiasInnovationSeed → ℝ) :
    (∫ y, g y.1 ∂fullBiasCompactKernel d x) = biasInnovationTransitionMean x.1.1 g := by
  rw [fullBiasCompactKernel_integral x (fun y => g y.1)
    (Measurable.of_discrete.comp measurable_fst)]
  exact fullBiasTransitionMean_pair x.1 g

/-- A successful transition keeps the protected packet positive and
applies the prescribed deterministic update to the selected auxiliary shock. -/
def fullBiasPositiveRunStep {d : ℕ} (i : Fin d) : Set (FullBiasCompactState d × FullBiasCompactState d) :=
  {p | p.2.1 = (true,true,false) ∧
    (p.2.2 i : ℝ) = fullBiasAuxPositiveRunMap (p.1.2 i : ℝ)}

theorem fullBiasPositiveRunStep_measurable {d : ℕ} (i : Fin d) :
    MeasurableSet (fullBiasPositiveRunStep i) := by
  have hAux : Measurable (fun x : FullBiasCompactState d => (x.2 i : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)
  have hF : Measurable fullBiasAuxPositiveRunMap :=
    fullBiasAuxPositiveRunMap_contracting.toLipschitzWith.continuous.measurable
  exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
    (measurableSet_eq_fun (hAux.comp measurable_snd) (hF.comp (hAux.comp measurable_fst)))

/-- The preparatory step sets the protected pair to the desired packet
regardless of the starting state. -/
theorem fullBiasCompactKernel_positiveSeed_lower {d : ℕ} (x : FullBiasCompactState d) :
    ENNReal.ofReal (1/8) ≤ fullBiasCompactKernel d x {y | y.1 = (true,true,false)} := by
  let s₀ : BiasInnovationSeed := (true,true,false)
  let E : Set (FullBiasCompactState d) := {y | y.1 = s₀}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_const
  have h := fullBiasCompactKernel_seed_integral x (fun s => if s = s₀ then 1 else 0)
  have hI : (fun y : FullBiasCompactState d => if y.1 = s₀ then (1 : ℝ) else 0) =
      E.indicator (1 : FullBiasCompactState d → ℝ) := by
    funext y
    by_cases hy : y.1 = s₀ <;> simp [E, hy]
  rw [hI,integral_indicator_one hE] at h
  have hM : (fullBiasCompactKernel d x).real E = biasInnovationTransitionWeight x.1.1 s₀ := by
    rw [h]
    simp [biasInnovationTransitionMean, mul_ite]
  change ENNReal.ofReal (1/8) ≤ fullBiasCompactKernel d x E
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ E)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (fullBiasCompactKernel d x E).toReal = (fullBiasCompactKernel d x).real E from rfl,hM]
  exact fullBiasPositiveRun_seed_weight x.1.1

theorem fullBiasCompactKernel_positiveRunStep_lower {d : ℕ} (x : FullBiasCompactState d) (i : Fin d)
    (hx : x.1 = (true,true,false)) :
    ENNReal.ofReal (1/32) ≤ fullBiasCompactKernel d x {y | (x,y) ∈ fullBiasPositiveRunStep i} := by
  let E : Set (FullBiasCompactState d) := {y | (x,y) ∈ fullBiasPositiveRunStep i}
  have hE : MeasurableSet E := (fullBiasPositiveRunStep_measurable i).preimage measurable_prodMk_left
  have hI := fullBiasCompactKernel_integral x (E.indicator (1 : FullBiasCompactState d → ℝ))
    (measurable_const.indicator hE)
  rw [integral_indicator_one hE] at hI
  have hP : (1/32 : ℝ) ≤ (fullBiasCompactKernel d x).real E := by
    rw [hI]
    refine (fullBiasTransition_positiveRun_weight x.1 i).trans (fullBiasTransitionMean_mono x.1 ?_)
    intro s ξ
    by_cases h : s = (true,true,false) ∧ ξ 0 = false ∧ ξ i.succ = true
    · obtain ⟨hs,h₀,h₁⟩ := h
      have hy : compactAdvance x (s,ξ) ∈ E := by
        change s = (true,true,false) ∧
          (fullBiasAdvance (x.1,fun j => (x.2 j : ℝ)) s ξ).2 i =
            fullBiasAuxPositiveRunMap (x.2 i : ℝ)
        refine ⟨hs,?_⟩
        rw [hx,hs]
        exact fullBiasAdvance_aux_positiveRun _ _ _ h₀ h₁
      rw [ite_eq_left ⟨hs,h₀,h₁⟩, Set.indicator_of_mem hy]
      exact le_rfl
    · rw [ite_eq_right h]
      exact Set.indicator_nonneg (fun _ => by norm_num) _
  change ENNReal.ofReal (1/32) ≤ fullBiasCompactKernel d x E
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ E)]
  exact ENNReal.ofReal_le_ofReal hP

/-- Reflect the auxiliary coordinates, retaining the protected pair. -/
def fullBiasReflectState {d : ℕ} (σ : SignState d) (x : FullBiasCompactState d) : FullBiasCompactState d :=
  (x.1, fun i => ⟨signVector σ i * (x.2 i : ℝ), by
    apply abs_le.mp
    rw [abs_mul, signVector_abs, one_mul]
    exact abs_le.mpr (x.2 i).2⟩)

theorem fullBiasReflectState_continuous {d : ℕ} (σ : SignState d) :
    Continuous (fullBiasReflectState σ) := by
  apply continuous_fst.prodMk
  apply continuous_pi
  intro i
  have hi : Continuous (fun x : FullBiasCompactState d => (x.2 i : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  exact (hi.const_mul (signVector σ i)).subtype_mk _

private theorem compactAdvance_reflect {d : ℕ} (σ : SignState d) (x : FullBiasCompactState d)
    (s : BiasInnovationSeed) (ξ : SignState (d+1)) :
    compactAdvance (fullBiasReflectState σ x) (s, fullBiasReflectFresh σ ξ) =
      fullBiasReflectState σ (compactAdvance x (s,ξ)) := by
  apply Prod.ext
  · rfl
  · funext i
    apply Subtype.ext
    exact congrFun (fullBiasAdvance_reflect x.1 s σ (fun i => (x.2 i : ℝ)) ξ) i

theorem fullBiasCompactKernel_reflect_integral {d : ℕ} (σ : SignState d)
    (x : FullBiasCompactState d) (g : FullBiasCompactState d → ℝ) (hg : Measurable g) :
    (∫ y, g (fullBiasReflectState σ y) ∂fullBiasCompactKernel d x) =
      ∫ y, g y ∂fullBiasCompactKernel d (fullBiasReflectState σ x) := by
  rw [fullBiasCompactKernel_integral x (fun y => g (fullBiasReflectState σ y))
    (hg.comp (fullBiasReflectState_continuous σ).measurable), fullBiasCompactKernel_integral _ g hg]
  have h := fullBiasTransitionMean_reflectFresh x.1 σ
    (fun s ξ => g (compactAdvance (fullBiasReflectState σ x) (s,ξ)))
  simp_rw [compactAdvance_reflect] at h
  exact h

/-- Reflecting a transition and transitioning a reflected state give the
same probability law. -/
theorem fullBiasCompactKernel_reflect {d : ℕ} (σ : SignState d) (x : FullBiasCompactState d) :
    (fullBiasCompactKernel d x).map (fullBiasReflectState σ) =
      fullBiasCompactKernel d (fullBiasReflectState σ x) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f := g.toBoundedContinuousFunction
  change (∫ y, f y ∂(fullBiasCompactKernel d x).map (fullBiasReflectState σ)) =
    ∫ y, f y ∂fullBiasCompactKernel d (fullBiasReflectState σ x)
  rw [integral_map (fullBiasReflectState_continuous σ).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact fullBiasCompactKernel_reflect_integral σ x f f.continuous.measurable

theorem fullBiasCompactKernel_continuous {d : ℕ} (g : FullBiasCompactState d →ᵇ ℝ) :
    Continuous (fun x => ∫ y, g y ∂fullBiasCompactKernel d x) := by
  simp_rw [fullBiasCompactKernel_integral _ g g.continuous.measurable]
  apply continuous_prod_of_discrete_left.mpr
  intro last
  unfold fullBiasTransitionMean biasInnovationTransitionMean uniformReset
  refine continuous_finsetSum _ fun s _ => ?_
  have h (ξ : SignState (d+1)) :
      Continuous (fun x : Fin d → Set.Icc (-fullBiasStateRadius) fullBiasStateRadius =>
        g (compactAdvance (last,x) (s,ξ))) :=
    g.continuous.comp ((compactAdvance_continuous (s,ξ)).comp (continuous_const.prodMk continuous_id))
  exact ((continuous_finsetSum Finset.univ fun ξ _ => h ξ).div_const _).const_mul
    (biasInnovationTransitionWeight last.1 s)

/-- One conditional averaging step on bounded continuous functions. -/
def fullBiasStepTest {d : ℕ} (g : FullBiasCompactState d →ᵇ ℝ) : FullBiasCompactState d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨_, fullBiasCompactKernel_continuous g⟩

theorem fullBiasStepTest_apply {d : ℕ} (g : FullBiasCompactState d →ᵇ ℝ) (x : FullBiasCompactState d) :
    fullBiasStepTest g x = ∫ y, g y ∂fullBiasCompactKernel d x := rfl

/-- Iterate the DCC transition on a test function. -/
def fullBiasTestIterate {d : ℕ} : ℕ → (FullBiasCompactState d →ᵇ ℝ) → (FullBiasCompactState d →ᵇ ℝ)
  | 0, g => g
  | n+1, g => fullBiasTestIterate n (fullBiasStepTest g)

private def auxiliaryValue {d : ℕ} (x : FullBiasCompactState d) (i : Fin d) : ℝ := (x.2 i : ℝ)

private def coordinateLipschitz {d : ℕ} (g : FullBiasCompactState d →ᵇ ℝ) (i : Fin d) (L : ℝ) : Prop :=
  ∀ x y : FullBiasCompactState d, x.1 = y.1 →
    (∀ j ≠ i, auxiliaryValue x j = auxiliaryValue y j) →
    |g x-g y| ≤ L * |auxiliaryValue x i-auxiliaryValue y i|

private theorem integral_abs_sq_le {S : Type*} [MeasurableSpace S] [Finite S] [DiscreteMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (g : S → ℝ) :
    (∫ s, |g s| ∂μ)^2 ≤ ∫ s, (g s)^2 ∂μ := by
  have hg : MemLp (fun s => |g s|) 2 μ := MemLp.of_discrete
  have h := variance_nonneg (fun s => |g s|) μ
  rw [variance_eq_sub hg] at h
  simpa only [Pi.pow_apply, sq_abs] using sub_nonneg.mp h

private theorem fullBiasStepTest_coordinateLipschitz {d : ℕ} {g : FullBiasCompactState d →ᵇ ℝ}
    {i : Fin d} {L : ℝ} (hL : 0 ≤ L) (hg : coordinateLipschitz g i L) :
    coordinateLipschitz (fullBiasStepTest g) i (L*(2/3)) := by
  intro x y hs hOther
  let ν := fullBiasTransitionLaw d x.1
  let F (w : FullBiasCompactState d) (u : FullBiasInnovation d) := g (compactAdvance w u)
  let Δ (u : FullBiasInnovation d) := auxiliaryValue (compactAdvance x u) i - auxiliaryValue (compactAdvance y u) i
  have hMean (w : FullBiasCompactState d) (hw : w.1 = x.1) :
      fullBiasStepTest g w = ∫ u, F w u ∂ν := by
    rw [fullBiasStepTest_apply, fullBiasCompactKernel_integral _ g g.continuous.measurable]
    rw [show ν = fullBiasTransitionLaw d x.1 from rfl, ← hw]
    exact (fullBiasTransitionLaw_integral (d := d) w.1 (fun s ξ => F w (s,ξ))).symm
  have hSq : (∫ u, (Δ u)^2 ∂ν) ≤ (7/17 : ℝ)*(auxiliaryValue x i-auxiliaryValue y i)^2 := by
    change (∫ u, (Δ u)^2 ∂fullBiasTransitionLaw d x.1) ≤ _
    rw [fullBiasTransitionLaw_integral (d := d) x.1 (fun s ξ => (Δ (s,ξ))^2)]
    have hΔ (s : BiasInnovationSeed) (ξ : SignState (d+1)) :
        Δ (s,ξ) = ((fullBiasAdvance (x.1,fun i => auxiliaryValue x i) s ξ).2 i -
          (fullBiasAdvance (x.1,fun i => auxiliaryValue y i) s ξ).2 i) := by
      dsimp only [Δ, auxiliaryValue, compactAdvance]
      rw [← hs]
    simp_rw [hΔ]
    exact fullBiasAdvance_coordinate_contraction (d := d) x.1
      (fun i => auxiliaryValue x i) (fun i => auxiliaryValue y i) i
  have hAbs : (∫ u, |Δ u| ∂ν) ≤ (2/3 : ℝ)*|auxiliaryValue x i-auxiliaryValue y i| := by
    have h := (integral_abs_sq_le ν Δ).trans hSq
    have hq : (7/17 : ℝ)*(auxiliaryValue x i-auxiliaryValue y i)^2 ≤
        ((2/3 : ℝ)*|auxiliaryValue x i-auxiliaryValue y i|)^2 := by
      rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact le_of_sq_le_sq (h.trans hq) (by positivity)
  rw [hMean x rfl, hMean y hs.symm, ← integral_sub Integrable.of_finite Integrable.of_finite]
  calc
    _ ≤ ∫ u, |F x u-F y u| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ u, L*|Δ u| ∂ν := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro u
      refine hg (compactAdvance x u) (compactAdvance y u) rfl (fun j hj => ?_)
      change (fullBiasAdvance (x.1,fun i => auxiliaryValue x i) u.1 u.2).2 j =
        (fullBiasAdvance (y.1,fun i => auxiliaryValue y i) u.1 u.2).2 j
      rw [hs]
      exact fullBiasAdvance_coordinate_congr y.1 u.1 u.2 (hOther j hj)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hAbs hL

private def reflectCoordinate {d : ℕ} (i : Fin d) (x : FullBiasCompactState d) : FullBiasCompactState d :=
  fullBiasReflectState (fun j => decide (j ≠ i)) x

private theorem reflectCoordinate_at {d : ℕ} (i : Fin d) (x : FullBiasCompactState d) :
    auxiliaryValue (reflectCoordinate i x) i = -auxiliaryValue x i := by
  simp [auxiliaryValue, reflectCoordinate, fullBiasReflectState, signVector]

private theorem reflectCoordinate_at_ne {d : ℕ} (x : FullBiasCompactState d) {i j : Fin d} (h : j ≠ i) :
    auxiliaryValue (reflectCoordinate i x) j = auxiliaryValue x j := by
  simp [auxiliaryValue, reflectCoordinate, fullBiasReflectState, signVector, h]

private theorem fullBiasStepTest_odd {d : ℕ} {g : FullBiasCompactState d →ᵇ ℝ} {i : Fin d}
    (hg : ∀ x, g (reflectCoordinate i x) = -g x) (x : FullBiasCompactState d) :
    fullBiasStepTest g (reflectCoordinate i x) = -fullBiasStepTest g x := by
  simp only [fullBiasStepTest_apply]
  have he := (fullBiasCompactKernel_reflect_integral (fun j => decide (j ≠ i)) x g g.continuous.measurable).symm
  change (∫ y, g y ∂fullBiasCompactKernel d (reflectCoordinate i x)) =
    (∫ y, g (reflectCoordinate i y) ∂fullBiasCompactKernel d x) at he
  rw [he]
  simp_rw [hg, integral_neg]

private theorem fullBiasTestIterate_coordinate_bound {d : ℕ} (m : ℕ)
    {g : FullBiasCompactState d →ᵇ ℝ} {i : Fin d} {L : ℝ} (hL : 0 ≤ L)
    (hLip : coordinateLipschitz g i L) (hOdd : ∀ x, g (reflectCoordinate i x) = -g x)
    (x : FullBiasCompactState d) :
    |fullBiasTestIterate m g x| ≤ L*fullBiasStateRadius*(2/3 : ℝ)^m := by
  induction m generalizing g L with
  | zero =>
    have h := hLip x (reflectCoordinate i x) rfl fun j hj => (reflectCoordinate_at_ne x hj).symm
    rw [hOdd, reflectCoordinate_at] at h
    have hh : |g x| ≤ L*|auxiliaryValue x i| := by
      simp only [sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
      nlinarith
    simpa only [fullBiasTestIterate, pow_zero, mul_one] using
      hh.trans (mul_le_mul_of_nonneg_left (abs_le.mpr (x.2 i).2) hL)
  | succ m ih =>
    change |fullBiasTestIterate m (fullBiasStepTest g) x| ≤ _
    refine (ih (mul_nonneg hL (by norm_num)) (fullBiasStepTest_coordinateLipschitz hL hLip)
      (fullBiasStepTest_odd hOdd)).trans_eq ?_
    rw [pow_succ]
    ring

/-- Read the standardized innovation in each coordinate from the state. -/
def fullBiasCompactShock {d : ℕ} (x : FullBiasCompactState d) : Fin 2 ⊕ Fin d → ℝ :=
  Sum.elim (biasInnovation x.1.1 x.1.2.1 x.1.2.2) (fun i => (x.2 i : ℝ))

theorem fullBiasCompactShock_continuous {d : ℕ} (i : Fin 2 ⊕ Fin d) :
    Continuous (fun x : FullBiasCompactState d => fullBiasCompactShock x i) := by
  cases i with
  | inl i =>
    exact (continuous_of_discreteTopology : Continuous (fun s : BiasInnovationSeed =>
      biasInnovation s.1 s.2.1 s.2.2 i)).comp continuous_fst
  | inr i => exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)

/-- A common absolute bound for protected and auxiliary standardized shocks. -/
def fullBiasShockRadius : ℝ := fullBiasStateRadius+2

theorem fullBiasShockRadius_nonneg : 0 ≤ fullBiasShockRadius :=
  add_nonneg fullBiasStateRadius_nonneg (by norm_num)

theorem fullBiasCompactShock_abs_le {d : ℕ} (x : FullBiasCompactState d) (i : Fin 2 ⊕ Fin d) :
    |fullBiasCompactShock x i| ≤ fullBiasShockRadius := by
  cases i with
  | inl i =>
    exact (biasInnovation_abs_le _ _ _ i).trans (by
      unfold fullBiasShockRadius
      linarith [fullBiasStateRadius_nonneg])
  | inr i =>
    exact (abs_le.mpr (x.2 i).2).trans (le_add_of_nonneg_right (by norm_num))

/-- The off-diagonal covariance observable involving one auxiliary coordinate. -/
def fullBiasCrossTest {d : ℕ} (i : Fin 2 ⊕ Fin d) (j : Fin d) : FullBiasCompactState d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => fullBiasCompactShock x i * fullBiasCompactShock x (Sum.inr j),
    (fullBiasCompactShock_continuous i).mul (fullBiasCompactShock_continuous (Sum.inr j))⟩

theorem fullBiasCrossTest_abs_le {d : ℕ} (i : Fin 2 ⊕ Fin d) (j : Fin d) (x : FullBiasCompactState d) :
    |fullBiasCrossTest i j x| ≤ fullBiasShockRadius^2 := by
  change |fullBiasCompactShock x i * fullBiasCompactShock x (Sum.inr j)| ≤ _
  rw [abs_mul, pow_two]
  exact mul_le_mul (fullBiasCompactShock_abs_le x i) (fullBiasCompactShock_abs_le x (Sum.inr j))
    (abs_nonneg _) fullBiasShockRadius_nonneg

private theorem fullBiasCompactShock_eq_of_ne {d : ℕ} {x y : FullBiasCompactState d} {j : Fin d}
    (hs : x.1 = y.1) (hv : ∀ k ≠ j, auxiliaryValue x k = auxiliaryValue y k) {i : Fin 2 ⊕ Fin d}
    (hij : i ≠ Sum.inr j) : fullBiasCompactShock x i = fullBiasCompactShock y i := by
  cases i with
  | inl i =>
    change biasInnovation x.1.1 x.1.2.1 x.1.2.2 i = biasInnovation y.1.1 y.1.2.1 y.1.2.2 i
    rw [hs]
  | inr i => exact hv i (fun hj => hij (congrArg Sum.inr hj))

/-- The expected off-diagonal covariance observable decays geometrically
when at least one of its two distinct coordinates is auxiliary. -/
theorem fullBiasTestIterate_cross_bound {d : ℕ} (m : ℕ) {i : Fin 2 ⊕ Fin d} {j : Fin d}
    (hij : i ≠ Sum.inr j) (x : FullBiasCompactState d) :
    |fullBiasTestIterate m (fullBiasCrossTest i j) x| ≤ fullBiasShockRadius*fullBiasStateRadius*(2/3 : ℝ)^m := by
  apply fullBiasTestIterate_coordinate_bound (i := j) m fullBiasShockRadius_nonneg _ _ x
  · intro u v hs hv
    have he := fullBiasCompactShock_eq_of_ne hs hv hij
    change |fullBiasCompactShock u i*auxiliaryValue u j-fullBiasCompactShock v i*auxiliaryValue v j| ≤ _
    rw [← he, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (fullBiasCompactShock_abs_le u i) (abs_nonneg _)
  · intro u
    have he := fullBiasCompactShock_eq_of_ne (x := reflectCoordinate j u) (y := u) rfl
      (fun _ hk => reflectCoordinate_at_ne u hk) hij
    change fullBiasCompactShock (reflectCoordinate j u) i * auxiliaryValue (reflectCoordinate j u) j =
      -(fullBiasCompactShock u i * auxiliaryValue u j)
    rw [he, reflectCoordinate_at, mul_neg]

private theorem fullBiasCompactShock_measurable {d : ℕ} (i : Fin 2 ⊕ Fin d) :
    Measurable (fun x : FullBiasCompactState d => fullBiasCompactShock x i) := by
  cases i with
  | inl i =>
    exact (Measurable.of_discrete (f := fun s : BiasInnovationSeed =>
      biasInnovation s.1 s.2.1 s.2.2 i)).comp measurable_fst
  | inr i =>
    exact measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)

private theorem fullBiasCompactShock_advance {d : ℕ} (x : FullBiasCompactState d)
    (s : BiasInnovationSeed) (ξ : SignState (d+1)) :
    fullBiasCompactShock (compactAdvance x (s,ξ)) =
      fullBiasShockDraw x.1 (fun i => (x.2 i : ℝ)) s ξ :=
  fullBiasAdvance_shock (x.1, fun i => (x.2 i : ℝ)) s ξ

/-- A state-dependent lower bound for the conditional variation of the
squared auxiliary shock, uniform across panel dimensions. -/
theorem fullBiasCompactKernel_aux_square_variation {d : ℕ} (x : FullBiasCompactState d)
    (i : Fin d) :
    fullBiasAuxSquareVariationConstant fullBiasShockRadius * (fullBiasCompactShock x (Sum.inr i))^2 ≤
      ∫ y, ((fullBiasCompactShock y (Sum.inr i))^2-1)^2 ∂fullBiasCompactKernel d x := by
  rw [fullBiasCompactKernel_integral x (fun y => ((fullBiasCompactShock y (Sum.inr i))^2-1)^2)
    ((((fullBiasCompactShock_measurable (Sum.inr i)).pow_const 2).sub measurable_const).pow_const 2)]
  simp_rw [fullBiasCompactShock_advance]
  exact fullBiasTransition_aux_square_variation x.1 (fun j => (x.2 j : ℝ)) i
    (fullBiasCompactShock_abs_le x (Sum.inr i))

/-- The transition out of a given state has mean zero and the full
normalized DCC covariance, including the cross-coordinate correlations. -/
theorem fullBiasCompactKernel_shock_moments {d : ℕ} (x : FullBiasCompactState d) :
    let Q := fullBiasRawState x.1 (fun i => (x.2 i : ℝ))
    (∀ i, (∫ y, fullBiasCompactShock y i ∂fullBiasCompactKernel d x) = 0) ∧
    (∀ i j, (∫ y, fullBiasCompactShock y i * fullBiasCompactShock y j ∂fullBiasCompactKernel d x) =
      Q i j / (Real.sqrt (Q i i) * Real.sqrt (Q j j))) := by
  dsimp only
  constructor
  · intro i
    rw [fullBiasCompactKernel_integral _ _ (fullBiasCompactShock_measurable i)]
    simp_rw [fullBiasCompactShock_advance]
    exact (fullBiasShockDraw_moments x.1 _).1 i
  · intro i j
    rw [fullBiasCompactKernel_integral x (fun y => fullBiasCompactShock y i * fullBiasCompactShock y j)
      ((fullBiasCompactShock_measurable i).mul (fullBiasCompactShock_measurable j))]
    simp_rw [fullBiasCompactShock_advance]
    exact (fullBiasShockDraw_moments x.1 _).2 i j

private theorem integral_against_transition {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X →ᵇ ℝ) :
    (∫ x, g x ∂(κ ∘ₘ μ)) = ∫ x, (∫ y, g y ∂κ x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · simp
  · exact g.integrable (μ := (κ ∘ₖ Kernel.const Unit μ) ())

private def transitionIterate {X : Type*} [MeasurableSpace X] (κ : Kernel X X)
    (x₀ : X) : ℕ → Measure X
  | 0 => Measure.dirac x₀
  | n+1 => κ ∘ₘ transitionIterate κ x₀ n

private instance {X : Type*} [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ]
    (x₀ : X) (n : ℕ) : IsProbabilityMeasure (transitionIterate κ x₀ n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    change IsProbabilityMeasure (κ ∘ₘ transitionIterate κ x₀ n)
    infer_instance

private def transitionAverage {X : Type*} [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ]
    (x₀ : X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨(↑(n+1) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n+1), transitionIterate κ x₀ k, ⟨by
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top (n+1))⟩⟩

private theorem integral_transitionAverage {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (x₀ : X) (n : ℕ) (g : X →ᵇ ℝ) :
    (∫ x, g x ∂(transitionAverage κ x₀ n : Measure X)) =
      (∑ k ∈ Finset.range (n+1), ∫ x, g x ∂transitionIterate κ x₀ k) / ((n : ℝ)+1) := by
  change (∫ x, g x ∂((↑(n+1) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n+1),
    transitionIterate κ x₀ k)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (μ := transitionIterate κ x₀)
    (fun k _ => g.integrable (μ := transitionIterate κ x₀ k))]
  simp only [ENNReal.toReal_inv, Nat.cast_add, Nat.cast_one, smul_eq_mul, div_eq_inv_mul,
    ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top, ENNReal.toReal_natCast,
    ENNReal.toReal_one]

private theorem exists_invariant_of_continuous_tests {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : ∀ g : X →ᵇ ℝ, Continuous (fun x => ∫ y, g y ∂κ x)) :
    ∃ μ : ProbabilityMeasure X, κ ∘ₘ (μ : Measure X) = μ := by
  obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_mapClusterPt
    (u := transitionAverage κ x₀) (f := atTop) (by simp)
  rcases mapClusterPt_iff_ultrafilter.mp hμ with ⟨U, hUl, hUμ⟩
  refine ⟨μ, Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_⟩
  let f := g.toBoundedContinuousFunction
  change (∫ y, f y ∂(κ ∘ₘ (μ : Measure X))) = ∫ y, f y ∂(μ : Measure X)
  rw [integral_against_transition]
  let P := BoundedContinuousFunction.mkOfCompact ⟨fun x => ∫ y, f y ∂κ x, hκ f⟩
  change (∫ x, P x ∂(μ : Measure X)) = ∫ x, f x ∂(μ : Measure X)
  let I (k : ℕ) := ∫ x, f x ∂transitionIterate κ x₀ k
  have hstep (k : ℕ) : (∫ x, P x ∂transitionIterate κ x₀ k) = I (k+1) := by
    exact (integral_against_transition κ (transitionIterate κ x₀ k) f).symm
  have hdiff (n : ℕ) :
      (∫ x, P x ∂(transitionAverage κ x₀ n : Measure X)) -
      (∫ x, f x ∂(transitionAverage κ x₀ n : Measure X)) = (I (n+1) - I 0) / ((n : ℝ)+1) := by
    rw [integral_transitionAverage, integral_transitionAverage, ← sub_div]
    simp_rw [hstep]
    congr 1
    simpa [I, Finset.sum_sub_distrib, Nat.succ_eq_add_one] using (Finset.sum_range_sub I (n+1))
  have hbound (k : ℕ) : ‖I k‖ ≤ ‖f‖ := by
    have h := integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg (f x))
      (integrable_const (‖f‖ : ℝ)) (ae_of_all (transitionIterate κ x₀ k) f.norm_coe_le_norm)
    change ‖∫ x, f x ∂transitionIterate κ x₀ k‖ ≤ ‖f‖
    exact (norm_integral_le_integral_norm _).trans (by simpa using h)
  have habs (n : ℕ) : |I (n+1) - I 0| ≤ 2 * ‖f‖ := by
    rw [← Real.norm_eq_abs, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hbound _) (hbound _))
  have hz : Tendsto (fun n => (I (n+1) - I 0) / ((n : ℝ)+1)) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun n => (abs_le.mp (habs n)).1)
      (Eventually.of_forall fun n => (abs_le.mp (habs n)).2)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (n : ℝ)) 1).mpr tendsto_natCast_atTop_atTop
  have hP := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUμ P
  have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUμ f
  have hzero := tendsto_nhds_unique (hP.sub hf) ((hz.congr fun n => (hdiff n).symm).mono_left hUl)
  exact sub_eq_zero.mp hzero

/-- The full DCC process admits an invariant probability law in every
finite dimension. Its one-step transition is the original joint update. -/
theorem fullBiasCompactKernel_exists_invariant (d : ℕ) :
    ∃ μ : ProbabilityMeasure (FullBiasCompactState d), fullBiasCompactKernel d ∘ₘ (μ : Measure _) = μ :=
  exists_invariant_of_continuous_tests (compactStart d) (fullBiasCompactKernel d)
    fullBiasCompactKernel_continuous

private theorem fullBiasCompactKernel_reflectMeasure {d : ℕ} (σ : SignState d)
    (μ : Measure (FullBiasCompactState d)) :
    fullBiasCompactKernel d ∘ₘ μ.map (fullBiasReflectState σ) =
      (fullBiasCompactKernel d ∘ₘ μ).map (fullBiasReflectState σ) := by
  have h := (fullBiasReflectState_continuous σ).measurable
  rw [Measure.bind_map h.aemeasurable (fullBiasCompactKernel d).aemeasurable,
    Measure.map_comp _ _ h]
  apply Measure.bind_congr_right
  filter_upwards with x
  rw [Kernel.map_apply _ h, fullBiasCompactKernel_reflect]

/-- Average an initial law over the uniformly chosen auxiliary coordinate reflections. -/
def fullBiasReflectAverage {d : ℕ} (μ : ProbabilityMeasure (FullBiasCompactState d)) :
    ProbabilityMeasure (FullBiasCompactState d) :=
  ⟨∑ σ : SignState d, (↑(Fintype.card (SignState d)) : ℝ≥0∞)⁻¹ •
      (μ : Measure _).map (fullBiasReflectState σ), ⟨by
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩⟩

theorem fullBiasReflectAverage_integral {d : ℕ} (μ : ProbabilityMeasure (FullBiasCompactState d))
    (g : FullBiasCompactState d →ᵇ ℝ) :
    (∫ x, g x ∂(fullBiasReflectAverage μ : Measure _)) =
      uniformReset (fun σ : SignState d => ∫ x, g (fullBiasReflectState σ x) ∂(μ : Measure _)) := by
  change (∫ x, g x ∂(∑ σ : SignState d, (↑(Fintype.card (SignState d)) : ℝ≥0∞)⁻¹ •
      (μ : Measure _).map (fullBiasReflectState σ))) = _
  have hC : (↑(Fintype.card (SignState d)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card (SignState d)))
  have hi (σ : SignState d) : Integrable g ((↑(Fintype.card (SignState d)) : ℝ≥0∞)⁻¹ •
      (μ : Measure _).map (fullBiasReflectState σ)) :=
    (g.integrable (μ := (μ : Measure _).map (fullBiasReflectState σ))).smul_measure (ENNReal.inv_ne_top.2 hC)
  rw [integral_finsetSum_measure (fun σ _ => hi σ)]
  unfold uniformReset
  simp_rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_map (fullBiasReflectState_continuous _).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
  rw [← Finset.mul_sum, div_eq_inv_mul]

private theorem comp_finsetSum {X I : Type*} [MeasurableSpace X] (κ : Kernel X X)
    (s : Finset I) (f : I → Measure X) :
    κ ∘ₘ (∑ i ∈ s, f i) = ∑ i ∈ s, κ ∘ₘ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, Measure.comp_add, ih]

theorem fullBiasReflectAverage_invariant {d : ℕ} (μ : ProbabilityMeasure (FullBiasCompactState d))
    (hμ : fullBiasCompactKernel d ∘ₘ (μ : Measure _) = μ) :
    fullBiasCompactKernel d ∘ₘ (fullBiasReflectAverage μ : Measure _) = fullBiasReflectAverage μ := by
  change fullBiasCompactKernel d ∘ₘ (∑ σ : SignState d, (↑(Fintype.card (SignState d)) : ℝ≥0∞)⁻¹ •
      (μ : Measure _).map (fullBiasReflectState σ)) = _
  rw [comp_finsetSum]
  simp only [Measure.comp_smul, fullBiasCompactKernel_reflectMeasure, hμ]
  rfl

private theorem uniformReset_mul_const {d : ℕ} (f : SignState d → ℝ) (a : ℝ) :
    uniformReset (fun σ => f σ * a) = uniformReset f * a := by
  unfold uniformReset
  rw [← Finset.sum_mul]
  simp only [div_eq_mul_inv]
  ring

/-- Averaging the reflections zeroes the cross moments between two
distinct auxiliary coordinates. -/
theorem fullBiasReflectAverage_extra_offDiag {d : ℕ} (μ : ProbabilityMeasure (FullBiasCompactState d))
    {i j : Fin d} (hij : i ≠ j) :
    (∫ x, fullBiasCompactShock x (Sum.inr i) * fullBiasCompactShock x (Sum.inr j)
      ∂(fullBiasReflectAverage μ : Measure _)) = 0 := by
  let f := BoundedContinuousFunction.mkOfCompact ⟨_, (fullBiasCompactShock_continuous (Sum.inr i)).mul
    (fullBiasCompactShock_continuous (Sum.inr j))⟩
  change (∫ x, f x ∂(fullBiasReflectAverage μ : Measure _)) = 0
  rw [fullBiasReflectAverage_integral]
  have h (σ : SignState d) :
      (∫ x, f (fullBiasReflectState σ x) ∂(μ : Measure _)) =
        (signVector σ i * signVector σ j) * ∫ x, f x ∂(μ : Measure _) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change (signVector σ i * (x.2 i : ℝ)) * (signVector σ j * (x.2 j : ℝ)) = _
    change _ = (signVector σ i * signVector σ j) * ((x.2 i : ℝ) * (x.2 j : ℝ))
    ring
  simp_rw [h]
  rw [uniformReset_mul_const, uniformReset_second, Matrix.one_apply_ne hij, zero_mul]

/-- Averaging the reflections also zeroes the cross moments between the
protected pair and every auxiliary coordinate. -/
theorem fullBiasReflectAverage_cross_second {d : ℕ} (μ : ProbabilityMeasure (FullBiasCompactState d))
    (i : Fin 2) (j : Fin d) :
    (∫ x, fullBiasCompactShock x (Sum.inl i) * fullBiasCompactShock x (Sum.inr j)
      ∂(fullBiasReflectAverage μ : Measure _)) = 0 := by
  let f := BoundedContinuousFunction.mkOfCompact ⟨_, (fullBiasCompactShock_continuous (Sum.inl i)).mul
    (fullBiasCompactShock_continuous (Sum.inr j))⟩
  change (∫ x, f x ∂(fullBiasReflectAverage μ : Measure _)) = 0
  rw [fullBiasReflectAverage_integral]
  have h (σ : SignState d) :
      (∫ x, f (fullBiasReflectState σ x) ∂(μ : Measure _)) =
        signVector σ j * ∫ x, f x ∂(μ : Measure _) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change (fullBiasCompactShock x (Sum.inl i))*(signVector σ j * (x.2 j : ℝ)) =
      signVector σ j * ((fullBiasCompactShock x (Sum.inl i))*(x.2 j : ℝ))
    ring
  simp_rw [h]
  rw [uniformReset_mul_const, uniformReset_mean, zero_mul]

theorem fullBiasCompactKernel_shock_unitSecond {d : ℕ} (x : FullBiasCompactState d) (i : Fin 2 ⊕ Fin d) :
    (∫ y, (fullBiasCompactShock y i)^2 ∂fullBiasCompactKernel d x) = 1 := by
  let Q := fullBiasRawState x.1 (fun j => (x.2 j : ℝ))
  have hi : 0 < Q i i := (fullBiasRawState_posDef _ _).diag_pos
  simp_rw [pow_two]
  rw [(fullBiasCompactKernel_shock_moments x).2 i i]
  change Q i i / (Real.sqrt (Q i i)*Real.sqrt (Q i i)) = 1
  rw [Real.mul_self_sqrt hi.le, div_self hi.ne']

/-- Any invariant law has unit marginal second moments by the one-step normalization. -/
theorem fullBiasKernel_invariant_shock_sq {d : ℕ} (μ : ProbabilityMeasure (FullBiasCompactState d))
    (hμ : fullBiasCompactKernel d ∘ₘ (μ : Measure _) = μ) (i : Fin 2 ⊕ Fin d) :
    (∫ x, (fullBiasCompactShock x i)^2 ∂(μ : Measure _)) = 1 := by
  let f := BoundedContinuousFunction.mkOfCompact ⟨_, (fullBiasCompactShock_continuous i).pow 2⟩
  change (∫ x, f x ∂(μ : Measure _)) = 1
  rw [← hμ, integral_against_transition]
  have h (x : FullBiasCompactState d) : (∫ y, f y ∂fullBiasCompactKernel d x) = 1 :=
    fullBiasCompactKernel_shock_unitSecond x i
  simp only [h, integral_const, probReal_univ, one_smul]

theorem fullBiasKernel_invariant_shock_mean {d : ℕ} (μ : ProbabilityMeasure (FullBiasCompactState d))
    (hμ : fullBiasCompactKernel d ∘ₘ (μ : Measure _) = μ) (i : Fin 2 ⊕ Fin d) :
    (∫ x, fullBiasCompactShock x i ∂(μ : Measure _)) = 0 := by
  let f := BoundedContinuousFunction.mkOfCompact ⟨_, fullBiasCompactShock_continuous i⟩
  change (∫ x, f x ∂(μ : Measure _)) = 0
  rw [← hμ, integral_against_transition]
  have h (x : FullBiasCompactState d) : (∫ y, f y ∂fullBiasCompactKernel d x) = 0 :=
    (fullBiasCompactKernel_shock_moments x).1 i
  simp only [h, integral_zero]

end
end PoetFormal.DCC
