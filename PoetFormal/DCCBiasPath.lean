import PoetFormal.DCCBiasKernel
import PoetFormal.DCCConditionalExpectation

/-! Strictly stationary two-sided realization of the exact targeting
bias example. A binary state copies yesterday with probability 175/576.
On reset it draws a fresh sign with mean 10625/22456. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MeasureTheory

namespace PoetFormal.DCC

noncomputable section

private abbrev SeedBits := Bool × Bool × Bool × Bool

private def biasSeedPoint (b : SeedBits) : CopySeed 3 :=
  (if b.1 then 1 else 0, false, ![b.2.1,b.2.2.1,b.2.2.2])

private def biasSeedMass (b : SeedBits) : ℝ :=
  (if b.1 then 175/576 else 401/576) * ((1+10625/22456*biasSign b.2.1)/2) / 4

private theorem biasSeedMass_nonneg (b : SeedBits) : 0 ≤ biasSeedMass b := by
  rcases b with ⟨a,h,u,w⟩
  cases a <;> cases h <;> norm_num [biasSeedMass,biasSign]

def biasSeedLaw : Measure (CopySeed 3) :=
  ∑ b : SeedBits, ENNReal.ofReal (biasSeedMass b) • Measure.dirac (biasSeedPoint b)

private theorem biasSeedLaw_apply (S : Set (CopySeed 3)) (hS : MeasurableSet S) :
    biasSeedLaw S = ENNReal.ofReal (∑ b : SeedBits, S.indicator (fun _ => biasSeedMass b) (biasSeedPoint b)) := by
  classical
  rw [biasSeedLaw,Measure.finsetSum_apply,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro b _
    rw [Measure.smul_apply,Measure.dirac_apply' _ hS,smul_eq_mul]
    by_cases hb : biasSeedPoint b ∈ S <;> simp [hb]
  · intro b _
    by_cases hb : biasSeedPoint b ∈ S <;> simp [hb,biasSeedMass_nonneg]

instance biasSeedLaw_probability : IsProbabilityMeasure biasSeedLaw where
  measure_univ := by
    rw [biasSeedLaw_apply _ MeasurableSet.univ]
    simp only [Set.indicator_univ]
    norm_num [SeedBits,Fintype.sum_prod_type,Fintype.sum_bool,biasSeedMass,biasSign]

private theorem biasSeedLaw_integral (f : CopySeed 3 → ℝ) :
    (∫ s, f s ∂biasSeedLaw) = ∑ b : SeedBits, biasSeedMass b*f (biasSeedPoint b) := by
  rw [biasSeedLaw,integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (biasSeedMass_nonneg _),
      smul_eq_mul]
  · intro b _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem biasSeedLaw_continues :
    biasSeedLaw (continueEvent 3) = ENNReal.ofReal (175/576) := by
  have hS : MeasurableSet (continueEvent 3) := (Set.to_countable _).measurableSet
  rw [biasSeedLaw_apply _ hS]
  congr 1
  norm_num [Set.indicator_apply,continueEvent,biasSeedPoint,biasSeedMass,biasSign,
    SeedBits,Fintype.sum_prod_type,Fintype.sum_bool]

def biasPathLaw : Measure (SeedPath 3) := IIDSourceProcess.law biasSeedLaw

instance biasPathLaw_probability : IsProbabilityMeasure biasPathLaw := by
  unfold biasPathLaw
  infer_instance

def biasState (t : ℤ) (ω : SeedPath 3) : ℝ := biasSign (copyPath t ω 0)

def biasShockPath (t : ℤ) (ω : SeedPath 3) : Fin 2 → ℝ :=
  biasInnovation (copyPath t ω 0) ((ω t).2.2 1) ((ω t).2.2 2)

theorem biasShockPath_measurable (t : ℤ) : Measurable (biasShockPath t) := by
  have hp : Measurable (fun ω : SeedPath 3 => (copyPath t ω,ω t)) :=
    (copyPath_measurable t).prodMk (measurable_pi_apply t)
  change Measurable (fun ω : SeedPath 3 =>
    biasInnovation (copyPath t ω 0) ((ω t).2.2 1) ((ω t).2.2 2))
  exact (measurable_of_countable (fun s : SignState 3 × CopySeed 3 =>
    biasInnovation (s.1 0) (s.2.2.2 1) (s.2.2.2 2))).comp hp

theorem biasState_measurable (t : ℤ) : Measurable (biasState t) :=
  (measurable_of_countable (fun s : SignState 3 => biasSign (s 0))).comp (copyPath_measurable t)

theorem biasShockPath_stationary : Mixing.IsStrictlyStationary biasShockPath biasPathLaw := by
  intro n t k
  have h := congrArg (Measure.map (fun (ω : SeedPath 3) (i : Fin n) => biasShockPath (t i) ω))
    (IIDSourceProcess.shift_law biasSeedLaw k)
  have hf : Measurable (fun (ω : SeedPath 3) (i : Fin n) => biasShockPath (t i) ω) :=
    Measurable.of_eval fun i => biasShockPath_measurable (t i)
  have hs : Measurable (fun (ω : SeedPath 3) j => ω (j+k)) := by fun_prop
  rw [Measure.map_map hf hs] at h
  change _ = _ at h
  simpa only [Function.comp_def,biasPathLaw,biasShockPath,copyPath_shift] using h

theorem biasSeedLaw_valid :
    ∀ᵐ s ∂biasSeedLaw, s.1 ≤ 1 ∧ s.2.1 = false := by
  rw [ae_iff, biasSeedLaw_apply _ (Set.to_countable _).measurableSet]
  suffices ∀ b : SeedBits, biasSeedPoint b ∉ {s : CopySeed 3 | ¬ (s.1 ≤ 1 ∧ s.2.1 = false)} by
    simp only [Set.indicator_of_notMem (this _),Finset.sum_const_zero,ENNReal.ofReal_zero]
  intro b
  cases h : b.1 <;> simp [biasSeedPoint,h]

private theorem biasPath_valid :
    ∀ᵐ ω ∂biasPathLaw, ∀ t : ℤ, (ω t).1 ≤ 1 ∧ (ω t).2.1 = false := by
  rw [ae_all_iff]
  intro t
  change ∀ᵐ ω ∂IIDSourceProcess.law biasSeedLaw, (ω t).1 ≤ 1 ∧ (ω t).2.1 = false
  have h : ∀ᵐ s ∂Measure.map (fun ω : SeedPath 3 => ω t) (IIDSourceProcess.law biasSeedLaw),
      s.1 ≤ 1 ∧ s.2.1 = false := by
    rw [IIDSourceProcess.eval_law]
    exact biasSeedLaw_valid
  exact (ae_map_iff (measurable_pi_apply t).aemeasurable (Set.to_countable _).measurableSet).1 h

private theorem biasPath_copy :
    ∀ᵐ ω ∂biasPathLaw, ∀ t : ℤ,
      biasState t ω = if (ω t).1 = 0 then biasSign ((ω t).2.2 0) else biasState (t-1) ω := by
  have hlt : biasSeedLaw (continueEvent 3) < 1 := by
    rw [biasSeedLaw_continues,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
  filter_upwards [traceSeeds_hits_ae biasSeedLaw hlt,biasPath_valid] with ω hHit hValid
  intro t
  have h := copyPath_recursion ω hHit t
  by_cases hz : (ω t).1 = 0
  · simp only [hz,ite_true] at h ⊢
    simp only [biasState,h]
  · have hone : (ω t).1 = 1 := by have hv := (hValid t).1; omega
    simp only [hz,ite_false] at h ⊢
    simp only [h,(hValid t).2,copySign,Bool.false_eq_true,ite_false,hone,Nat.cast_one,biasState]

private def resetSign (s : CopySeed 3) : ℝ := if s.1 = 0 then biasSign (s.2.2 0) else 0
private def copyIndicator (s : CopySeed 3) : ℝ := if s.1 = 0 then 0 else 1

private theorem resetSign_integral : (∫ s, resetSign s ∂biasSeedLaw) = 10625/32256 := by
  rw [biasSeedLaw_integral]
  norm_num [SeedBits,Fintype.sum_prod_type,Fintype.sum_bool,biasSeedPoint,biasSeedMass,resetSign,biasSign]

private theorem copyIndicator_integral : (∫ s, copyIndicator s ∂biasSeedLaw) = 175/576 := by
  rw [biasSeedLaw_integral]
  norm_num [SeedBits,Fintype.sum_prod_type,Fintype.sum_bool,biasSeedPoint,biasSeedMass,copyIndicator,biasSign]

/-- A fresh reset with a specified sign and the canonical amplitude order. -/
def biasResetPacket (positive : Bool) : CopySeed 3 :=
  biasSeedPoint (false,positive,true,false)

theorem biasResetPacket_mass_pos (positive : Bool) : 0 < biasSeedLaw {biasResetPacket positive} := by
  let a : SeedBits := (false,positive,true,false)
  let S : Set (CopySeed 3) := {biasResetPacket positive}
  change 0 < biasSeedLaw S
  rw [biasSeedLaw_apply _ (measurableSet_singleton _)]
  apply ENNReal.ofReal_pos.2
  have hle := Finset.single_le_sum (s := (Finset.univ : Finset SeedBits))
    (f := fun b => S.indicator (fun _ => biasSeedMass b) (biasSeedPoint b))
    (fun b _ => by
      classical
      by_cases hb : biasSeedPoint b ∈ S <;> simp [hb,biasSeedMass_nonneg]) (Finset.mem_univ a)
  have ha : biasSeedPoint a ∈ S := rfl
  rw [Set.indicator_of_mem ha] at hle
  exact (by cases positive <;> norm_num [a,biasSeedMass,biasSign] : 0 < biasSeedMass a).trans_le hle

theorem biasShock_at_resetPacket (ω : SeedPath 3) (t : ℤ) (positive : Bool)
    (h : ω t = biasResetPacket positive) :
    biasShockPath t ω = biasInnovation positive true false := by
  have he : traceSeeds ω 1 t = some (0,(ω t).2.2) := by
    simp [traceSeeds,h,biasResetPacket,biasSeedPoint]
  have hp := copyPath_eq_of_trace ω he
  simp [biasShockPath,hp,h,biasResetPacket,biasSeedPoint]

theorem biasState_abs (t : ℤ) (ω : SeedPath 3) : |biasState t ω| = 1 := biasSign_abs _

theorem biasState_integrable (t : ℤ) : Integrable (biasState t) biasPathLaw :=
  (integrable_const (1 : ℝ)).mono' (biasState_measurable t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simp [Real.norm_eq_abs,biasState_abs])

theorem biasState_stationary : Mixing.IsStrictlyStationary biasState biasPathLaw :=
  (copyPath_stationary biasSeedLaw).comp copyPath_measurable
    (measurable_of_countable (fun s : SignState 3 => biasSign (s 0)))

private theorem biasState_previous_measurable (t : ℤ) :
    Measurable[seedPast 3 t] (biasState (t-1)) :=
  (measurable_of_countable (fun s : SignState 3 => biasSign (s 0))).comp
    (copyPath_measurable_past (t-1) (t-1) le_rfl)

private theorem biasSeed_affine_condExp (t : ℤ) (f g : CopySeed 3 → ℝ) (R : ℝ)
    (hf : ∀ s, |f s| ≤ R) (hg : ∀ s, |g s| ≤ R) :
    biasPathLaw[(fun ω => f (ω t)+biasState (t-1) ω*g (ω t)) | seedPast 3 t] =ᵐ[biasPathLaw]
      fun ω => (∫ s, f s ∂biasSeedLaw) + biasState (t-1) ω*(∫ s, g s ∂biasSeedLaw) := by
  let U := fun ω : SeedPath 3 => f (ω t)
  let V := fun ω : SeedPath 3 => g (ω t)
  let H := biasState (t-1)
  have hU : Measurable U := (measurable_of_countable f).comp (measurable_pi_apply t)
  have hV : Measurable V := (measurable_of_countable g).comp (measurable_pi_apply t)
  have hI : Integrable U biasPathLaw := (integrable_const R).mono' hU.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simpa only [U,Real.norm_eq_abs] using hf (ω t))
  have hJ : Integrable V biasPathLaw := (integrable_const R).mono' hV.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simpa only [V,Real.norm_eq_abs] using hg (ω t))
  have hK : Integrable (H*V) biasPathLaw := (integrable_const R).mono'
    ((biasState_measurable _).mul hV).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      simpa only [H,V,Pi.mul_apply,Real.norm_eq_abs,abs_mul,biasState_abs,one_mul] using hg (ω t))
  have hadd := condExp_add hI hK (seedPast 3 t)
  have hp := condExp_mul_of_stronglyMeasurable_left (m := seedPast 3 t)
    (biasState_previous_measurable t).stronglyMeasurable hK hJ
  have h0 : biasPathLaw[U | seedPast 3 t] =ᵐ[biasPathLaw] fun _ => ∫ s, f s ∂biasSeedLaw :=
    condExp_currentSeed biasSeedLaw t f
  have h1 : biasPathLaw[V | seedPast 3 t] =ᵐ[biasPathLaw] fun _ => ∫ s, g s ∂biasSeedLaw :=
    condExp_currentSeed biasSeedLaw t g
  filter_upwards [hadd,hp,h0,h1] with ω he hm h0' h1'
  exact he.trans (by rw [Pi.add_apply,hm,Pi.mul_apply,h0',h1'])

theorem biasState_condMean_seedPast (t : ℤ) :
    biasPathLaw[biasState t | seedPast 3 t] =ᵐ[biasPathLaw]
      fun ω => 10625/32256+(175/576)*biasState (t-1) ω := by
  have hrec : biasState t =ᵐ[biasPathLaw]
      fun ω => resetSign (ω t) + biasState (t-1) ω * copyIndicator (ω t) := by
    filter_upwards [biasPath_copy] with ω hω
    rw [hω t]
    by_cases hz : (ω t).1 = 0 <;> simp [resetSign,copyIndicator,hz]
  have h := biasSeed_affine_condExp t resetSign copyIndicator 1
    (by intro s; by_cases hs : s.1=0 <;> simp [resetSign,hs,biasSign_abs])
    (by intro s; by_cases hs : s.1=0 <;> simp [copyIndicator,hs])
  rw [resetSign_integral,copyIndicator_integral] at h
  exact (condExp_congr_ae hrec).trans (h.mono fun ω hω => by simpa only [mul_comm] using hω)

theorem biasState_mean (t : ℤ) : (∫ ω, biasState t ω ∂biasPathLaw) = 10625/22456 := by
  have hstat := biasState_stationary.integral_shift biasState_measurable (t-1) 1
  have hShift : (∫ ω, biasState (t-1) ω ∂biasPathLaw) = ∫ ω, biasState t ω ∂biasPathLaw := by
    simpa only [sub_add_cancel] using hstat.symm
  have h := integral_congr_ae (biasState_condMean_seedPast t)
  change (∫ ω, biasPathLaw[biasState t | seedPast 3 t] ω ∂biasPathLaw) = _ at h
  rw [integral_condExp (seedPast_le 3 t)] at h
  rw [integral_add (integrable_const _) ((biasState_integrable (t-1)).const_mul _),
    integral_const_mul,integral_const,hShift] at h
  simp [measureReal_def] at h
  linarith only [h]

private def seedInnovation (s : CopySeed 3) : Fin 2 → ℝ :=
  biasInnovation true (s.2.2 1) (s.2.2 2)

private theorem seedInnovation_bound (s : CopySeed 3) (i : Fin 2) : |seedInnovation s i| ≤ 7/5 :=
  biasInnovation_abs_le _ _ _ _

private theorem seedInnovation_first_mean : (∫ s, seedInnovation s 0 ∂biasSeedLaw) = 0 := by
  rw [biasSeedLaw_integral]
  norm_num [SeedBits,Fintype.sum_prod_type,Fintype.sum_bool,biasSeedPoint,biasSeedMass,
    seedInnovation,biasInnovation,biasAmplitude,biasSign]

private theorem seedAmplitude_square_mean (i : Fin 2) :
    (∫ s, (biasAmplitude (s.2.2 2) i)^2 ∂biasSeedLaw) = 1 := by
  rw [biasSeedLaw_integral]
  fin_cases i <;> norm_num [SeedBits,Fintype.sum_prod_type,Fintype.sum_bool,biasSeedPoint,
    biasSeedMass,biasAmplitude,biasSign]

private theorem seedInnovation_reset_mean :
    (∫ s, seedInnovation s 1 * resetSign s ∂biasSeedLaw) = 0 := by
  rw [biasSeedLaw_integral]
  norm_num [SeedBits,Fintype.sum_prod_type,Fintype.sum_bool,biasSeedPoint,biasSeedMass,
    seedInnovation,biasInnovation,biasAmplitude,biasSign,resetSign]

private theorem seedInnovation_copy_mean :
    (∫ s, seedInnovation s 1 * copyIndicator s ∂biasSeedLaw) = 0 := by
  rw [biasSeedLaw_integral]
  norm_num [SeedBits,Fintype.sum_prod_type,Fintype.sum_bool,biasSeedPoint,biasSeedMass,
    seedInnovation,biasInnovation,biasAmplitude,biasSign,copyIndicator]

private theorem biasShock_first_eq (t : ℤ) (ω : SeedPath 3) :
    biasShockPath t ω 0 = seedInnovation (ω t) 0 := by
  simp [biasShockPath,seedInnovation,biasInnovation]

private theorem biasShock_second_eq (t : ℤ) (ω : SeedPath 3) :
    biasShockPath t ω 1 = seedInnovation (ω t) 1*biasState t ω := by
  simp [biasShockPath,seedInnovation,biasInnovation,biasState,biasSign]

theorem biasShockPath_condMean_seedPast (t : ℤ) (i : Fin 2) :
    biasPathLaw[(fun ω => biasShockPath t ω i) | seedPast 3 t] =ᵐ[biasPathLaw]
      fun _ => (0 : ℝ) := by
  fin_cases i
  · have h := condExp_currentSeed biasSeedLaw t (fun s => seedInnovation s 0)
    change biasPathLaw[(fun ω => biasShockPath t ω 0) | seedPast 3 t] =ᵐ[biasPathLaw] fun _ => 0
    simpa only [← biasShock_first_eq,seedInnovation_first_mean,biasPathLaw] using h
  · let f := fun s => seedInnovation s 1*resetSign s
    let g := fun s => seedInnovation s 1*copyIndicator s
    have hrec : (fun ω => biasShockPath t ω 1) =ᵐ[biasPathLaw]
        fun ω => f (ω t)+biasState (t-1) ω*g (ω t) := by
      filter_upwards [biasPath_copy] with ω hω
      rw [biasShock_second_eq,hω t]
      by_cases hz : (ω t).1 = 0 <;> simp [f,g,hz,resetSign,copyIndicator,mul_comm]
    have hf (s : CopySeed 3) : |f s| ≤ 7/5 := by
      by_cases hs : s.1 = 0 <;> norm_num [f,hs,resetSign,abs_mul,biasSign_abs,seedInnovation_bound]
    have hg (s : CopySeed 3) : |g s| ≤ 7/5 := by
      by_cases hs : s.1 = 0 <;> norm_num [g,hs,copyIndicator,seedInnovation_bound]
    have h := biasSeed_affine_condExp t f g (7/5) hf hg
    exact (condExp_congr_ae hrec).trans
      (by simpa only [f,g,seedInnovation_reset_mean,seedInnovation_copy_mean,mul_zero,add_zero] using h)

theorem biasShock_diagonal_condSecond (t : ℤ) (i : Fin 2) :
    biasPathLaw[(fun ω => biasShockPath t ω i*biasShockPath t ω i) | seedPast 3 t] =ᵐ[biasPathLaw]
      fun _ => (1 : ℝ) := by
  have he : (fun ω => biasShockPath t ω i*biasShockPath t ω i) =
      fun ω => (biasAmplitude ((ω t).2.2 2) i)^2 := by
    ext ω
    rw [← sq]
    exact biasInnovation_square _ _ _ _
  rw [he]
  have h := condExp_currentSeed biasSeedLaw t (fun s => (biasAmplitude (s.2.2 2) i)^2)
  simpa only [seedAmplitude_square_mean,biasPathLaw] using h

theorem biasShock_cross_condSecond (t : ℤ) :
    biasPathLaw[(fun ω => biasShockPath t ω 0*biasShockPath t ω 1) | seedPast 3 t]
      =ᵐ[biasPathLaw] fun ω => (7/25)*(10625/32256+(175/576)*biasState (t-1) ω) := by
  have he : (fun ω => biasShockPath t ω 0*biasShockPath t ω 1) =
      (7/25 : ℝ) • biasState t := by
    ext ω
    exact biasInnovation_cross _ _ _
  rw [he]
  exact (condExp_smul (7/25 : ℝ) (biasState t) (seedPast 3 t)).trans
    ((biasState_condMean_seedPast t).mono fun ω hω => by simp only [Pi.smul_apply,smul_eq_mul,hω])

theorem biasShock_cross_mean (t : ℤ) :
    (∫ ω, biasShockPath t ω 0*biasShockPath t ω 1 ∂biasPathLaw) = 425/3208 := by
  have he : (fun ω => biasShockPath t ω 0*biasShockPath t ω 1) =
      fun ω => (7/25)*biasState t ω := funext fun _ => biasInnovation_cross _ _ _
  rw [he]
  rw [integral_const_mul,biasState_mean]
  norm_num

end
end PoetFormal.DCC
