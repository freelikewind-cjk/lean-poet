import PoetFormal.DCCCorrelationProbability

/-! The stationary reference state is the operator-norm limit of filters
started progressively further in the past. The finite-sample initialization
error is controlled on the entire joint parameter set. -/

open MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

def biasReferenceRawInputs (p : CorrelationQmlParam) (start : ℤ) (ω : SeedPath 3) : DCCInputs 2 :=
  ⟨p.val.1,p.val.2,biasDccTarget (425/3208),fun k => biasShockPath (start+(k : ℤ)) ω,1⟩

def biasCorrelationRawWindow (p : CorrelationQmlParam) : ℕ → ℤ → SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0,_,_ => 1
  | n+1,t,ω =>
    let z := biasShockPath (t-1) ω
    (1-p.val.1-p.val.2) • biasDccTarget (425/3208)+p.val.1 • Matrix.vecMulVec z z+
      p.val.2 • biasCorrelationRawWindow p n (t-1) ω

theorem biasCorrelationRawWindow_eq_rawState (p : CorrelationQmlParam) (n : ℕ)
    (t : ℤ) (ω : SeedPath 3) :
    biasCorrelationRawWindow p n t ω = rawState (biasReferenceRawInputs p (t-(n : ℤ)) ω) n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [biasCorrelationRawWindow,rawState,ih]
    dsimp only [biasReferenceRawInputs]
    rw [show t-1-(n : ℤ) = t-((n+1 : ℕ) : ℤ) by omega,
      show t-((n+1 : ℕ) : ℤ)+(n : ℤ)=t-1 by omega]

theorem biasCorrelationShock_abs_le_four (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    |biasShockPath t ω i| ≤ 4 :=
  (biasInnovation_abs_le _ _ _ _).trans (by norm_num)

private theorem identity_pairQuadraticFloor :
    pairQuadraticFloor (1/2 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro x y
  norm_num [Matrix.one_apply]
  nlinarith only [sq_nonneg x,sq_nonneg y]

theorem biasCorrelationRawWindow_norm (p : CorrelationQmlParam) (n : ℕ) (t : ℤ) (ω : SeedPath 3) :
    ‖biasCorrelationRawWindow p n t ω‖ ≤ 32 := by
  rw [biasCorrelationRawWindow_eq_rawState]
  obtain ⟨ha,hb,hab,_⟩ := correlationQmlParam_bounds p
  let d := biasReferenceRawInputs p (t-(n : ℤ)) ω
  have ht : 0 ≤ 1-d.a-d.b := by change 0 ≤ 1-p.val.1-p.val.2; linarith only [hab]
  have hi : ‖d.initial‖ ≤ 32 := by change ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 32; norm_num
  have hz (k : ℕ) : ‖Matrix.vecMulVec (d.shock k) (d.shock k)‖ ≤ 32 :=
    shockOuter_norm_le_of_abs_le_four (d.shock k) (biasCorrelationShock_abs_le_four (t-(n : ℤ)+(k : ℤ)) ω)
  exact rawState_opNorm_le_32 d ha hb ht biasCorrelationReferenceTarget_opNorm_le hi hz n

theorem biasCorrelationRawWindow_floor (p : CorrelationQmlParam) (n : ℕ) (t : ℤ) (ω : SeedPath 3) :
    pairQuadraticFloor (1/8) (biasCorrelationRawWindow p n t ω) := by
  rw [biasCorrelationRawWindow_eq_rawState]
  obtain ⟨ha,hb,hab,_⟩ := correlationQmlParam_bounds p
  have h := rawState_pairQuadraticFloor (biasReferenceRawInputs p (t-(n : ℤ)) ω)
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num) (by norm_num) ha hb
    (by change (1/4 : ℝ) ≤ 1-p.val.1-p.val.2; linarith only [hab])
    biasCorrelationReferenceTarget_floor identity_pairQuadraticFloor n
  exact (show (1/4 : ℝ)*(1/2)=1/8 by norm_num) ▸ h

theorem biasCorrelationRawWindow_error (p : CorrelationQmlParam) (n m : ℕ) (hn : n ≤ m)
    (t : ℤ) (ω : SeedPath 3) :
    ‖biasCorrelationRawWindow p n t ω-biasCorrelationRawWindow p m t ω‖ ≤ 64*(3/4 : ℝ)^n := by
  obtain ⟨_,hb,_,hB⟩ := correlationQmlParam_bounds p
  induction n generalizing t m with
  | zero =>
    rw [pow_zero,mul_one]
    have h₁ := biasCorrelationRawWindow_norm p 0 t ω
    have h₂ := biasCorrelationRawWindow_norm p m t ω
    exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])
  | succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [biasCorrelationRawWindow,biasCorrelationRawWindow,add_sub_add_left_eq_sub,← smul_sub,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,pow_succ]
    exact (mul_le_mul (hB : p.val.2 ≤ 3/4) (ih m (by omega) (t-1)) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

def biasStationaryCorrelationRaw (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  limUnder atTop (fun n => biasCorrelationRawWindow p n t ω)

theorem biasStationaryCorrelationRaw_tendsto (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    Tendsto (fun n => biasCorrelationRawWindow p n t ω) atTop (𝓝 (biasStationaryCorrelationRaw p t ω)) := by
  apply CauchySeq.tendsto_limUnder
  apply cauchySeq_of_le_tendsto_0' (fun n => 64*(3/4 : ℝ)^n)
  · intro n m h
    rw [dist_eq_norm]
    exact biasCorrelationRawWindow_error p n m h t ω
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).const_mul (64 : ℝ)

theorem biasStationaryCorrelationRaw_init_error (p : CorrelationQmlParam) (n : ℕ) (t : ℤ)
    (ω : SeedPath 3) :
    ‖biasCorrelationRawWindow p n t ω-biasStationaryCorrelationRaw p t ω‖ ≤ 64*(3/4 : ℝ)^n := by
  have h := ((tendsto_const_nhds (x := biasCorrelationRawWindow p n t ω)).sub
    (biasStationaryCorrelationRaw_tendsto p t ω)).norm
  exact le_of_tendsto h ((eventually_ge_atTop n).mono fun m hm => biasCorrelationRawWindow_error p n m hm t ω)

theorem biasStationaryCorrelationRaw_norm (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    ‖biasStationaryCorrelationRaw p t ω‖ ≤ 32 :=
  le_of_tendsto (biasStationaryCorrelationRaw_tendsto p t ω).norm
    (Eventually.of_forall fun n => biasCorrelationRawWindow_norm p n t ω)

theorem biasStationaryCorrelationRaw_floor (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    pairQuadraticFloor (1/8) (biasStationaryCorrelationRaw p t ω) := by
  intro x y
  let f (A : Matrix (Fin 2) (Fin 2) ℝ) := A 0 0*x^2+2*A 0 1*x*y+A 1 1*y^2
  have hf : Continuous f := by unfold f; fun_prop
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((hf.tendsto _).comp (biasStationaryCorrelationRaw_tendsto p t ω))
    (fun n => biasCorrelationRawWindow_floor p n t ω x y)

theorem biasStationaryCorrelationRaw_recursion (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    biasStationaryCorrelationRaw p t ω =
      (1-p.val.1-p.val.2) • biasDccTarget (425/3208)+
        p.val.1 • Matrix.vecMulVec (biasShockPath (t-1) ω) (biasShockPath (t-1) ω)+
        p.val.2 • biasStationaryCorrelationRaw p (t-1) ω := by
  have h := (biasStationaryCorrelationRaw_tendsto p t ω).comp (tendsto_add_atTop_nat 1)
  have h' := (tendsto_const_nhds (x := (1-p.val.1-p.val.2) • biasDccTarget (425/3208)+
    p.val.1 • Matrix.vecMulVec (biasShockPath (t-1) ω) (biasShockPath (t-1) ω))).add
    ((tendsto_const_nhds (x := p.val.2)).smul (biasStationaryCorrelationRaw_tendsto p (t-1) ω))
  exact tendsto_nhds_unique h h'

theorem biasReferenceCorrelationRaw_initialization_error (p : CorrelationQmlParam) (n : ℕ)
    (ω : SeedPath 3) :
    ‖rawState (correlationQmlInputs (biasVaryingGarchInput ω) (biasDccTarget (425/3208)) p) n -
      biasStationaryCorrelationRaw p (n : ℤ) ω‖ ≤ 64*(3/4 : ℝ)^n := by
  have h := biasStationaryCorrelationRaw_init_error p n (n : ℤ) ω
  rw [biasCorrelationRawWindow_eq_rawState,sub_self] at h
  have hd : biasReferenceRawInputs p 0 ω =
      correlationQmlInputs (biasVaryingGarchInput ω) (biasDccTarget (425/3208)) p := by
    have he : (fun k : ℕ => biasShockPath (0+(k : ℤ)) ω) =
        (fun k : ℕ => standardizedMarginalShock (biasVaryingGarchInput ω) (k : ℤ)) := by
      funext k
      rw [zero_add,biasVaryingGarchInput_standardized]
    simp only [biasReferenceRawInputs,correlationQmlInputs,dccBlockFromGarch,he]
  rwa [hd] at h

end
end PoetFormal.DCC
