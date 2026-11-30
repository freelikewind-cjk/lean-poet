import PoetFormal.DCCForecastLowerBound
import PoetFormal.PrecisionPerturbation

/-! The DCC forecasting lower bound with observed and latent factors.
The test sees all residual coordinates and an independent auxiliary history.
A principal block on which the factor loadings vanish determines the bound. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

theorem principalBlock_opNorm_le {M N : ℕ} (select : Fin M → Fin N)
    (hselect : Function.Injective select) (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A.submatrix select select‖ ≤ ‖A‖ := by
  let P : Matrix (Fin M) (Fin N) ℝ := Matrix.of fun i j => if select i = j then 1 else 0
  have hc (B : Matrix (Fin N) (Fin N) ℝ) : P*B*Pᵀ = B.submatrix select select := by
    have hl (i : Fin M) (j : Fin N) : (P*B) i j = B (select i) j := by
      simp only [Matrix.mul_apply,P,Matrix.of_apply,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,P,Matrix.of_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.submatrix_apply]
    rw [show (∑ x : Fin N, (if select i = x then 1 else 0) * B x (select j)) =
        (P*B) i (select j) from rfl, hl]
  have hI : P*Pᵀ = 1 := by
    simpa only [Matrix.mul_one,Matrix.submatrix_one select hselect] using hc (1 : Matrix (Fin N) (Fin N) ℝ)
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self Pᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,hI,real_opNorm_transpose] at hs
  have hUnit : ‖(1 : Matrix (Fin M) (Fin M) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simpa using (pi_norm_const_le (ι := Fin M) (1 : ℝ))
  have hP : ‖P‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rwa [pow_two,← hs,one_pow]
  rw [← hc]
  calc
    _ ≤ ‖P‖*‖A‖*‖Pᵀ‖ := matrix_opNorm_mul_three _ _ _
    _ ≤ 1*‖A‖*1 := by rw [real_opNorm_transpose]; gcongr
    _ = _ := by ring

private def auxiliaryFailure {Ω : Type*} {N M T : ℕ} (select : Fin M → Fin N)
    (a : CopyParameter) (est : Ω × (Fin T → SignState N) → Matrix (Fin M) (Fin M) ℝ) :
    Set (Ω × SeedPath N) :=
  {w | (M : ℝ)/(12288*Real.sqrt T) ≤ ‖est (w.1,copySample T w.2) -
    (stationaryCopyForecast a ((T : ℤ)+1) w.2).submatrix select select‖}

/-- Independent auxiliary observations cannot defeat the projected DCC
two-point lower bound, even if the estimator sees the whole residual sample. -/
theorem projectedForecast_lower_withIndependentData {Ω : Type*} [MeasurableSpace Ω]
    {N M T : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν] (select : Fin M → Fin N)
    (hselect : Function.Injective select) (hM : 2 ≤ M) (hT : 400 ≤ T)
    (est : Ω × (Fin T → SignState N) → Matrix (Fin M) (Fin M) ℝ) (hest : Measurable est) :
    ∃ a : CopyParameter, ENNReal.ofReal (1/4 : ℝ) ≤
      (ν.prod (stationaryCopyLaw N a)) (auxiliaryFailure select a est) := by
  let a₀ := lowerBoundCenter
  let a₁ := lowerBoundAlternative T (by omega)
  let E (a : CopyParameter) := auxiliaryFailure select a est
  have hE (a : CopyParameter) : MeasurableSet (E a) := by
    have hFit : Measurable (fun w : Ω × SeedPath N => est (w.1,copySample T w.2)) :=
      hest.comp (measurable_fst.prodMk ((copySample_measurable T).comp measurable_snd))
    have hTarget : Measurable (fun w : Ω × SeedPath N =>
        (stationaryCopyForecast a ((T : ℤ)+1) w.2).submatrix select select) := by
      apply Matrix.measurable_iff.mpr
      intro i j
      change Measurable (fun w : Ω × SeedPath N => stationaryCopyForecast a ((T : ℤ)+1) w.2 (select i) (select j))
      exact Matrix.measurable_apply.comp ((stationaryCopyForecast_measurable a _).comp measurable_snd)
    exact measurableSet_le measurable_const (hFit.sub hTarget).norm
  have hSlice (u : Ω) : ENNReal.ofReal (7/8 : ℝ) ≤
      stationaryCopyLaw N a₀ (Prod.mk u ⁻¹' E a₀) + stationaryCopyLaw N a₁ (Prod.mk u ⁻¹' E a₁) := by
    have h := stationaryCopyProjected_twoPoint_sum select hselect hM hT (fun z => est (u,z))
    change (7/8 : ℝ) ≤ (stationaryCopyLaw N a₀).real (Prod.mk u ⁻¹' E a₀) +
      (stationaryCopyLaw N a₁).real (Prod.mk u ⁻¹' E a₁) at h
    simpa only [measureReal_def,ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal h
  have hTotal : ENNReal.ofReal (7/8 : ℝ) ≤
      (ν.prod (stationaryCopyLaw N a₀)) (E a₀) + (ν.prod (stationaryCopyLaw N a₁)) (E a₁) := by
    rw [Measure.prod_apply (hE a₀),Measure.prod_apply (hE a₁),
      ← lintegral_add_left (measurable_measure_prodMk_left (hE a₀))]
    simpa only [lintegral_const,measure_univ,mul_one] using
      (lintegral_mono (μ := ν) hSlice)
  by_cases h₀ : ENNReal.ofReal (1/4 : ℝ) ≤ (ν.prod (stationaryCopyLaw N a₀)) (E a₀)
  · exact ⟨a₀,h₀⟩
  · refine ⟨a₁,?_⟩
    by_contra! h₁
    have hsum := add_le_add (le_of_not_ge h₀) h₁.le
    have hsmall : ENNReal.ofReal (1/4 : ℝ) + ENNReal.ofReal (1/4 : ℝ) < ENNReal.ofReal (7/8 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num,by norm_num⟩
    exact (not_lt_of_ge hTotal) (hsum.trans_lt hsmall)

abbrev FactorPath := ℤ → SignState 2

def mixedFactorLaw : Measure FactorPath :=
  Measure.infinitePi (fun _ : ℤ => uniformOn (Set.univ : Set (SignState 2)))

instance : IsProbabilityMeasure mixedFactorLaw := by
  unfold mixedFactorLaw
  infer_instance

theorem mixedFactorLaw_time_independent : iIndepFun (fun t (u : FactorPath) => u t) mixedFactorLaw :=
  iIndepFun_infinitePi (P := fun _ : ℤ => uniformOn (Set.univ : Set (SignState 2)))
    (X := fun _ u => u) (fun _ => measurable_id)

/-- The two scalar factors are centered, have unit second moments, and are
uncorrelated within the same time. -/
theorem mixedFactorLaw_unitMoments (t : ℤ) (i j : Fin 2) :
    (∫ u, signVector (u t) i ∂mixedFactorLaw) = 0 ∧
    (∫ u, signVector (u t) i * signVector (u t) j ∂mixedFactorLaw) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  let ν := uniformOn (Set.univ : Set (SignState 2))
  have hMap : mixedFactorLaw.map (fun u : FactorPath => u t) = ν :=
    IIDSourceProcess.eval_law ν t
  have h (g : SignState 2 → ℝ) :
      (∫ u, g (u t) ∂mixedFactorLaw) = uniformReset g := by
    calc
      _ = ∫ z, g z ∂mixedFactorLaw.map (fun u : FactorPath => u t) :=
        (integral_map_of_stronglyMeasurable (measurable_pi_apply t) (measurable_of_countable g).stronglyMeasurable).symm
      _ = _ := by
        rw [hMap]
        simp [ν,uniformReset,uniformOn,ProbabilityTheory.cond,integral_smul_measure,integral_count,div_eq_inv_mul]
  exact ⟨(h _).trans (uniformReset_mean i),(h _).trans (uniformReset_second i j)⟩

def mixedFactorSample (T : ℕ) (u : FactorPath) : Fin T → SignState 2 :=
  fun s => u ((s.val : ℤ)+1)

theorem mixedFactorSample_measurable (T : ℕ) : Measurable (mixedFactorSample T) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

def observedFactorLoading (M : ℕ) (i : Fin (M+M)) : ℝ :=
  if i.val < M then 1 else 0

def latentFactorLoading (M : ℕ) (i : Fin (M+M)) : ℝ :=
  if i.val < Nat.sqrt (M+M) then 1 else 0

private theorem sqrt_twice_le (M : ℕ) : Nat.sqrt (M+M) ≤ M := by
  apply Nat.lt_succ_iff.mp
  rw [Nat.sqrt_lt]
  nlinarith

private theorem prefixLoading_support_energy {n k : ℕ} (hkn : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => (if i.val < k then (1 : ℝ) else 0) ≠ 0)).card = k ∧
    (∑ i : Fin n, (if i.val < k then (1 : ℝ) else 0)^2) = k := by
  classical
  let e : Fin k ↪ Fin n := ⟨Fin.castLE hkn, fun _ _ he => Fin.ext (congrArg (fun j : Fin n => j.val) he)⟩
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k)
  have hEq : (Finset.univ : Finset (Fin k)).map e = S := by
    ext i
    simp only [Finset.mem_map,Finset.mem_univ,true_and,S,Finset.mem_filter,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  have hCard : S.card = k := by
    rw [← hEq,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  constructor
  · have hS : ((Finset.univ : Finset (Fin n)).filter
        (fun i => (if i.val < k then (1 : ℝ) else 0) ≠ 0)) = S := by
      ext i
      by_cases hi : i.val < k <;> simp [S,hi]
    rwa [hS]
  · calc
      _ = ∑ i : Fin n, if i.val < k then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        split <;> norm_num
      _ = k := by
        rw [← Finset.sum_filter]
        change ∑ i ∈ S, (1 : ℝ) = (k : ℝ)
        simp [hCard]

/-- With N = 2M, the observed factor has strength N/2 and the single weak
factor has exactly floor(sqrt N) unit loadings and that squared norm. -/
theorem mixedLoadings_support_strength (M : ℕ) :
    (∑ i : Fin (M+M), (observedFactorLoading M i)^2) = M ∧
    ((Finset.univ : Finset (Fin (M+M))).filter (fun i => latentFactorLoading M i ≠ 0)).card =
      Nat.sqrt (M+M) ∧
    (∑ i : Fin (M+M), (latentFactorLoading M i)^2) = Nat.sqrt (M+M) := by
  have h : Nat.sqrt (M+M) ≤ M+M := (sqrt_twice_le M).trans (Nat.le_add_right _ _)
  exact ⟨(prefixLoading_support_energy (Nat.le_add_right M M)).2, prefixLoading_support_energy h⟩

/-- Each sign factor has the unit GARCH(1,1) solution and unit scalar DCC
state, with the same admissible DCC parameters as the residual process. -/
theorem mixedFactor_unit_recursions (u : FactorPath) (t : ℤ) (i : Fin 2) (a : CopyParameter) :
    (1/2 : ℝ)+(1/4)*(signVector (u (t-1)) i)^2+(1/4)*1 = 1 ∧
    (1-(a : ℝ)-1/4)*1+(a : ℝ)*(signVector (u (t-1)) i)^2+(1/4)*1 = 1 := by
  rw [signVector_sq]
  constructor <;> ring

def residualBlockIndex (M : ℕ) : Fin M → Fin (M+M) := Fin.natAdd M

theorem residualBlockIndex_injective (M : ℕ) : Function.Injective (residualBlockIndex M) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change M+i.val = M+j.val at he
  omega

theorem loadings_zero_on_residualBlock {M : ℕ} (i : Fin M) :
    observedFactorLoading M (residualBlockIndex M i) = 0 ∧
      latentFactorLoading M (residualBlockIndex M i) = 0 := by
  have h := sqrt_twice_le M
  unfold observedFactorLoading latentFactorLoading
  change (if M+i.val < M then 1 else 0) = (0 : ℝ) ∧
    (if M+i.val < (M+M).sqrt then 1 else 0) = (0 : ℝ)
  exact ⟨ite_eq_right (show ¬ M+i.val < M by omega),
    ite_eq_right (show ¬ M+i.val < (M+M).sqrt by omega)⟩

abbrev MixedObservation (M T : ℕ) := (Fin T → ℝ) × (Fin T → Fin (M+M) → ℝ)

/-- Observations contain the first factor and the response, with the second
factor entering only through its loadings. -/
def mixedObservation {M T : ℕ} (u : Fin T → SignState 2) (e : Fin T → SignState (M+M)) :
    MixedObservation M T :=
  (fun s => signVector (u s) 0,
    fun s i => observedFactorLoading M i * signVector (u s) 0 +
      latentFactorLoading M i * signVector (u s) 1 + signVector (e s) i)

theorem mixedObservation_measurable (M T : ℕ) :
    Measurable (fun z : (Fin T → SignState 2) × (Fin T → SignState (M+M)) =>
      mixedObservation z.1 z.2) :=
  measurable_of_countable _

/-- The two independent unit-variance factors contribute the two rank-one terms. -/
def mixedForecast {M : ℕ} (a : CopyParameter) (t : ℤ) (ω : SeedPath (M+M)) :
    Matrix (Fin (M+M)) (Fin (M+M)) ℝ :=
  stationaryCopyForecast a t ω + Matrix.vecMulVec (observedFactorLoading M) (observedFactorLoading M) +
    Matrix.vecMulVec (latentFactorLoading M) (latentFactorLoading M)

theorem mixedForecast_submatrix {M : ℕ} (a : CopyParameter) (t : ℤ)
    (ω : SeedPath (M+M)) :
    (mixedForecast a t ω).submatrix (residualBlockIndex M) (residualBlockIndex M) =
      (stationaryCopyForecast a t ω).submatrix (residualBlockIndex M) (residualBlockIndex M) := by
  ext i j
  simp only [mixedForecast,Matrix.submatrix_apply,Matrix.add_apply,Matrix.vecMulVec_apply,
    (loadings_zero_on_residualBlock i).1,(loadings_zero_on_residualBlock i).2,zero_mul,add_zero]

/-- The mixed observations still leave uncertainty in the protected principal block. -/
theorem mixedForecast_projected_twoPoint_lower {M T : ℕ} (hM : 2 ≤ M) (hT : 400 ≤ T)
    (est : MixedObservation M T → Matrix (Fin (M+M)) (Fin (M+M)) ℝ) (hest : Measurable est) :
    ∃ a : CopyParameter, ENNReal.ofReal (1/4 : ℝ) ≤
      (mixedFactorLaw.prod (stationaryCopyLaw (M+M) a))
      {w | (M : ℝ)/(12288*Real.sqrt T) ≤
        ‖(est (mixedObservation (mixedFactorSample T w.1) (copySample T w.2))).submatrix
            (residualBlockIndex M) (residualBlockIndex M) -
          (stationaryCopyForecast a ((T : ℤ)+1) w.2).submatrix
            (residualBlockIndex M) (residualBlockIndex M)‖} := by
  let select := residualBlockIndex M
  let x (w : FactorPath × (Fin T → SignState (M+M))) :=
    mixedObservation (mixedFactorSample T w.1) w.2
  let reduced (w : FactorPath × (Fin T → SignState (M+M))) := (est (x w)).submatrix select select
  have hx : Measurable x :=
    (mixedObservation_measurable M T).comp
      (((mixedFactorSample_measurable T).comp measurable_fst).prodMk measurable_snd)
  have hr : Measurable reduced := by
    apply Matrix.measurable_iff.mpr
    intro i j
    change Measurable (fun w : FactorPath × (Fin T → SignState (M+M)) => est (x w) (select i) (select j))
    exact Matrix.measurable_apply.comp (hest.comp hx)
  exact projectedForecast_lower_withIndependentData mixedFactorLaw select
    (residualBlockIndex_injective M) hM hT reduced hr

end
end PoetFormal.DCC
