import PoetFormal.DCCJointSampleCross
import PoetFormal.DCCOLSGram

/-! A full-matrix sample covariance bound for the stationary standardized
DCC model, including the two protected coordinates. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BoundedContinuousFunction BigOperators ProbabilityTheory

namespace PoetFormal.DCC

noncomputable section

private def centeredSquareTest {d : ℕ} (i : Fin 2 ⊕ Fin d) : FullBiasCompactState d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => (fullBiasCompactShock x i)^2-1,
    ((fullBiasCompactShock_continuous i).pow 2).sub continuous_const⟩

private theorem centeredSquareTest_bound {d : ℕ} (i : Fin 2 ⊕ Fin d) (x : FullBiasCompactState d) :
    |centeredSquareTest i x| ≤ fullBiasShockRadius^2+1 := by
  change |(fullBiasCompactShock x i)^2-1| ≤ _
  refine (abs_sub_le ((fullBiasCompactShock x i)^2) 0 1).trans ?_
  simp only [sub_zero, zero_sub, abs_neg, abs_one, abs_of_nonneg (sq_nonneg (fullBiasCompactShock x i))]
  rw [← sq_abs (fullBiasCompactShock x i)]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (fullBiasCompactShock_abs_le x i) 2) le_rfl

private theorem shockSquare_integrable {d : ℕ} (i : Fin 2 ⊕ Fin d)
    (μ : Measure (FullBiasCompactState d)) [IsFiniteMeasure μ] :
    Integrable (fun x => (fullBiasCompactShock x i)^2) μ := by
  let f := BoundedContinuousFunction.mkOfCompact ⟨_, (fullBiasCompactShock_continuous i).pow 2⟩
  exact f.integrable (μ := μ)

private theorem centeredSquareTest_step {d : ℕ} (i : Fin 2 ⊕ Fin d) :
    fullBiasStepTest (centeredSquareTest i) = 0 := by
  ext x
  rw [fullBiasStepTest_apply]
  change (∫ y, (fullBiasCompactShock y i)^2-1 ∂fullBiasCompactKernel d x) = 0
  rw [integral_sub (shockSquare_integrable i _) (integrable_const _), fullBiasCompactKernel_shock_unitSecond]
  simp

private theorem testIterate_zero {d : ℕ} (n : ℕ) :
    fullBiasTestIterate n (0 : FullBiasCompactState d →ᵇ ℝ) = 0 := by
  have h : fullBiasStepTest (0 : FullBiasCompactState d →ᵇ ℝ) = 0 := by
    ext x
    simp [fullBiasStepTest_apply]
  induction n with
  | zero => rfl
  | succ n ih => simpa only [fullBiasTestIterate, h] using ih

private theorem centeredSquareTest_mean_zero {d : ℕ} (i : Fin 2 ⊕ Fin d) (t : ℕ) :
    (∫ w, centeredSquareTest i (w t) ∂fullBiasPathLaw d) = 0 := by
  have hMeas : Measurable (fun (w : ℕ → FullBiasCompactState d) => w t) := measurable_pi_apply t
  rw [← integral_map hMeas.aemeasurable (centeredSquareTest i).continuous.aestronglyMeasurable,
    fullBiasPathLaw_marginal]
  change (∫ x, (fullBiasCompactShock x i)^2-1 ∂(fullBiasInitialLaw d : Measure _)) = 0
  rw [integral_sub (shockSquare_integrable i _) (integrable_const _),
    fullBiasKernel_invariant_shock_sq _ (fullBiasInitialLaw_invariant d)]
  simp

private theorem centeredSquareTest_memLp {d : ℕ} (i : Fin 2 ⊕ Fin d) (t : ℕ) :
    MemLp (fun x => centeredSquareTest i (x t)) 2 (fullBiasPathLaw d) := by
  have he : Measurable (fun x : ℕ → FullBiasCompactState d => x t) := measurable_pi_apply t
  have hb : ∀ᵐ x ∂fullBiasPathLaw d, centeredSquareTest i (x t) ∈
      Set.Icc (-(fullBiasShockRadius^2+1)) (fullBiasShockRadius^2+1) :=
    Eventually.of_forall fun x => abs_le.mp (centeredSquareTest_bound i (x t))
  exact memLp_of_bounded hb ((centeredSquareTest i).continuous.measurable.comp he).aestronglyMeasurable 2

private theorem centeredSquareTest_lag_zero {d : ℕ} (i : Fin 2 ⊕ Fin d) (t k : ℕ) :
    (∫ x, centeredSquareTest i (x t)*centeredSquareTest i (x (t+(k+1))) ∂fullBiasPathLaw d) = 0 := by
  rw [fullBiasPathLaw_integral_product_iterate t (k+1) (centeredSquareTest i) (centeredSquareTest i)]
  simp [fullBiasTestIterate, centeredSquareTest_step, testIterate_zero]

private theorem centeredSquareTest_covariance_le {d : ℕ} (i : Fin 2 ⊕ Fin d) (s t : ℕ) :
    cov[(fun x => centeredSquareTest i (x s)), (fun x => centeredSquareTest i (x t)); fullBiasPathLaw d] ≤
      if s = t then (fullBiasShockRadius^2+1)^2 else 0 := by
  rw [covariance_eq_sub (centeredSquareTest_memLp i s) (centeredSquareTest_memLp i t),
    centeredSquareTest_mean_zero i s, zero_mul, sub_zero]
  change (∫ x, centeredSquareTest i (x s)*centeredSquareTest i (x t) ∂fullBiasPathLaw d) ≤ _
  rcases lt_trichotomy s t with h | rfl | h
  · rw [ite_eq_right h.ne, show t = s+((t-s-1)+1) by omega, centeredSquareTest_lag_zero]
  · simp only [ite_true]
    have hi := (centeredSquareTest_memLp i s).integrable_mul (centeredSquareTest_memLp i s)
    have h := integral_mono hi (integrable_const ((fullBiasShockRadius^2+1)^2)) (fun x => by
      change centeredSquareTest i (x s)*centeredSquareTest i (x s) ≤ _
      rw [← pow_two, ← sq_abs (centeredSquareTest i (x s))]
      exact pow_le_pow_left₀ (abs_nonneg _) (centeredSquareTest_bound i (x s)) 2)
    simpa only [integral_const, probReal_univ, one_smul, Pi.mul_apply] using h
  · rw [ite_eq_right h.ne', show s = t+((s-t-1)+1) by omega]
    have he : (fun x : ℕ → FullBiasCompactState d => centeredSquareTest i (x (t+((s-t-1)+1)))*
        centeredSquareTest i (x t)) =
        (fun x => centeredSquareTest i (x t)*centeredSquareTest i (x (t+((s-t-1)+1)))) :=
      funext fun _ => mul_comm _ _
    rw [he, centeredSquareTest_lag_zero]

/-- The conditional unit variances make the centered sample diagonal
moments uncorrelated across distinct dates. -/
theorem fullBiasSampleDiagonal_meanSquare {d T : ℕ} (hT : 0 < T) (i : Fin 2 ⊕ Fin d) :
    (∫ x, (((∑ t : Fin T, (fullBiasCompactShock (x (t.1+1)) i)^2) / (T : ℝ))-1)^2
      ∂fullBiasPathLaw d) ≤ (fullBiasShockRadius^2+1)^2/(T : ℝ) := by
  let X (t : Fin T) (w : ℕ → FullBiasCompactState d) := centeredSquareTest i (w (t.1+1))
  have hTp : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hE (w : ℕ → FullBiasCompactState d) :
      ((∑ t : Fin T, (fullBiasCompactShock (w (t.1+1)) i)^2)/(T : ℝ))-1 =
        centeredAverage (fullBiasPathLaw d) X w := by
    simp only [centeredAverage, X, centeredSquareTest_mean_zero, sub_zero]
    change _ = (∑ t : Fin T, ((fullBiasCompactShock (w (t.1+1)) i)^2-1))/(T : ℝ)
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    field_simp [hTp]
  simp_rw [hE]
  rw [centeredAverage_square_integral _ X (fun t => centeredSquareTest_memLp i (t.1+1))]
  have hBound : (∑ t : Fin T, ∑ s : Fin T, cov[X s, X t; fullBiasPathLaw d]) ≤
      (T : ℝ)*(fullBiasShockRadius^2+1)^2 := by
    calc
      _ ≤ ∑ t : Fin T, ∑ s : Fin T, if s = t then (fullBiasShockRadius^2+1)^2 else 0 := by
        apply Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => ?_
        have he : s.1+1 = t.1+1 ↔ s = t := ⟨fun h => Fin.ext (by omega), fun h => congrArg (fun a : Fin T => a.1+1) h⟩
        simpa only [X, he] using centeredSquareTest_covariance_le i (s.1+1) (t.1+1)
      _ = _ := by simp
  refine (div_le_div_of_nonneg_right hBound (sq_nonneg _)).trans_eq ?_
  field_simp [hTp]

/-- The standardized residual panel, with one row per observed date. -/
def fullBiasStandardizedPanel {d : ℕ} (T : ℕ) (x : ℕ → FullBiasCompactState d) :
    Matrix (Fin T) (Fin (2+d)) ℝ :=
  Matrix.of fun t i => fullBiasCompactShock (x (t.1+1)) (finSumFinEquiv.symm i)

private def populationMoment (d : ℕ) : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (biasDccTarget (425/3208)) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)

def fullBiasPopulationGram (d : ℕ) : Matrix (Fin (2+d)) (Fin (2+d)) ℝ :=
  Matrix.of fun i j => populationMoment d (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

theorem fullBiasPopulationGram_apply_sum {d : ℕ} (i j : Fin 2 ⊕ Fin d) :
    fullBiasPopulationGram d (finSumFinEquiv i) (finSumFinEquiv j) =
      Matrix.fromBlocks (biasDccTarget (425/3208)) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  simp [fullBiasPopulationGram,populationMoment]

theorem fullBiasPopulationGram_abs_le_one (d : ℕ) (i j : Fin (2+d)) :
    |fullBiasPopulationGram d i j| ≤ 1 := by
  change |populationMoment d (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)| ≤ 1
  rcases (finSumFinEquiv.symm i : Fin 2 ⊕ Fin d) with i | i <;>
    rcases (finSumFinEquiv.symm j : Fin 2 ⊕ Fin d) with j | j
  · fin_cases i <;> fin_cases j <;> norm_num [populationMoment,biasDccTarget]
  · norm_num [populationMoment]
  · norm_num [populationMoment]
  · by_cases h : i = j <;> norm_num [populationMoment,Matrix.one_apply,h]

theorem fullBiasPopulationGram_isHermitian (d : ℕ) : (fullBiasPopulationGram d).IsHermitian := by
  have he := fullBiasPathLaw_population_covariance d 0
  change (Matrix.of fun i j : Fin 2 ⊕ Fin d =>
    ∫ x, fullBiasCompactShock (x 0) i * fullBiasCompactShock (x 0) j ∂fullBiasPathLaw d) = populationMoment d at he
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, fullBiasPopulationGram, Matrix.of_apply, ← he]
  simp_rw [mul_comm]

private def sampleMoment {d : ℕ} (T : ℕ) (x : ℕ → FullBiasCompactState d) (i j : Fin 2 ⊕ Fin d) : ℝ :=
  (∑ t : Fin T, fullBiasCompactShock (x (t.1+1)) i*fullBiasCompactShock (x (t.1+1)) j)/(T : ℝ)

private theorem fullBiasStandardizedPanel_gram_entry {d : ℕ} (T : ℕ) (x : ℕ → FullBiasCompactState d)
    (i j : Fin (2+d)) :
    dccColumnGram (fullBiasStandardizedPanel T x) i j =
      sampleMoment T x (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := dccColumnGram_entry _ _ _

private theorem protectedSampleMoment_meanSquare {d T : ℕ} (hT : 0 < T) (i j : Fin 2) :
    (∫ x, (sampleMoment T x (Sum.inl i) (Sum.inl j)-biasDccTarget (425/3208) i j)^2 ∂fullBiasPathLaw d) ≤
      272/(T : ℝ) := by
  let f (z : ℕ → Fin 2 → ℝ) := (((∑ t : Fin T, z (t.1+1) i*z (t.1+1) j)/(T : ℝ))-
    biasDccTarget (425/3208) i j)^2
  have hZ (n : ℕ) (k : Fin 2) : Measurable (fun (z : ℕ → Fin 2 → ℝ) => z n k) :=
    (measurable_pi_apply k).comp (measurable_pi_apply n)
  have hf : Measurable f := by
    unfold f
    exact (((Finset.measurable_fun_sum Finset.univ fun t _ => (hZ (t.1+1) i).mul (hZ (t.1+1) j)).div_const _).sub
      measurable_const).pow_const _
  have hP : Measurable (fun (x : ℕ → FullBiasCompactState d) (n : ℕ) (k : Fin 2) =>
      fullBiasCompactShock (x n) (Sum.inl k)) := Measurable.of_eval fun n => Measurable.of_eval fun k =>
    (fullBiasCompactShock_continuous (Sum.inl k)).measurable.comp (measurable_pi_apply n)
  have hQ : Measurable (fun (ω : SeedPath 3) (n : ℕ) => biasShockPath (n : ℤ) ω) :=
    Measurable.of_eval fun n => biasShockPath_measurable _
  have he := congrArg (fun μ : Measure (ℕ → Fin 2 → ℝ) => ∫ z, f z ∂μ) (fullBiasPathLaw_pairShocks d)
  rw [integral_map hP.aemeasurable hf.aestronglyMeasurable, integral_map hQ.aemeasurable hf.aestronglyMeasurable] at he
  have hOrd (ω : SeedPath 3) : f (fun (n : ℕ) => biasShockPath (n : ℤ) ω) =
      (standardizedShockTarget (biasGarchInput ω) T i j-biasDccTarget (425/3208) i j)^2 := by
    unfold f
    rw [standardizedShockTarget_entry]
    simp only [standardizedShockSample, biasGarchInput_standardized, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
  simp_rw [hOrd] at he
  exact he.trans_le (biasSampleTarget_meanSquare_le hT i j)

def fullBiasSampleGramConstant : ℝ := 272+fullBiasSampleCrossConstant+(fullBiasShockRadius^2+1)^2

private theorem sampleMoment_meanSquare {d T : ℕ} (hT : 0 < T) (i j : Fin 2 ⊕ Fin d) :
    (∫ x, (sampleMoment T x i j-populationMoment d i j)^2 ∂fullBiasPathLaw d) ≤
      fullBiasSampleGramConstant/(T : ℝ) := by
  have hC := fullBiasSampleCrossConstant_nonneg
  have hMono {c : ℝ} (hc : c ≤ fullBiasSampleGramConstant) := div_le_div_of_nonneg_right hc
    (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  have hPair : 272 ≤ fullBiasSampleGramConstant := by unfold fullBiasSampleGramConstant; linarith [sq_nonneg (fullBiasShockRadius^2+1)]
  have hCross : fullBiasSampleCrossConstant ≤ fullBiasSampleGramConstant := by
    unfold fullBiasSampleGramConstant
    linarith [sq_nonneg (fullBiasShockRadius^2+1)]
  have hSq : (fullBiasShockRadius^2+1)^2 ≤ fullBiasSampleGramConstant := by unfold fullBiasSampleGramConstant; linarith
  rcases i with i | i <;> rcases j with j | j
  · exact (protectedSampleMoment_meanSquare hT i j).trans (hMono hPair)
  · change (∫ x, (fullBiasSampleCrossMoment T (Sum.inl i) j x-0)^2 ∂fullBiasPathLaw d) ≤ _
    simp only [sub_zero]
    exact (fullBiasSampleCrossMoment_meanSquare hT (Sum.inl_ne_inr : Sum.inl i ≠ Sum.inr j)).trans (hMono hCross)
  · have he (x : ℕ → FullBiasCompactState d) : sampleMoment T x (Sum.inr i) (Sum.inl j) =
        fullBiasSampleCrossMoment T (Sum.inl j) i x := by
      unfold sampleMoment fullBiasSampleCrossMoment
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      exact mul_comm _ _
    change (∫ x, (sampleMoment T x (Sum.inr i) (Sum.inl j)-0)^2 ∂fullBiasPathLaw d) ≤ _
    simp_rw [he, sub_zero]
    exact (fullBiasSampleCrossMoment_meanSquare hT (Sum.inl_ne_inr : Sum.inl j ≠ Sum.inr i)).trans (hMono hCross)
  · change (∫ x, (sampleMoment T x (Sum.inr i) (Sum.inr j)-(1 : Matrix (Fin d) (Fin d) ℝ) i j)^2 ∂fullBiasPathLaw d) ≤ _
    by_cases h : i = j
    · subst j
      simp only [Matrix.one_apply_eq]
      simp_rw [sampleMoment, ← pow_two]
      exact (fullBiasSampleDiagonal_meanSquare hT (Sum.inr i)).trans (hMono hSq)
    · simp only [Matrix.one_apply_ne h, sub_zero]
      exact (fullBiasSampleCrossMoment_meanSquare hT (fun he => h (Sum.inr.inj he))).trans (hMono hCross)

private theorem gramEntry_square_integrable {d T : ℕ} (i j : Fin (2+d)) :
    Integrable (fun x => (dccColumnGram (fullBiasStandardizedPanel T x)-fullBiasPopulationGram d) i j ^ 2)
      (fullBiasPathLaw d) := by
  let e : Fin (2+d) ≃ Fin 2 ⊕ Fin d := finSumFinEquiv.symm
  have hZ (n : ℕ) (k : Fin 2 ⊕ Fin d) : Continuous (fun (x : ℕ → FullBiasCompactState d) => fullBiasCompactShock (x n) k) :=
    (fullBiasCompactShock_continuous k).comp (continuous_apply n)
  have hC : Continuous (fun x => (sampleMoment T x (e i) (e j)-populationMoment d (e i) (e j))^2) := by
    unfold sampleMoment
    exact (((continuous_finsetSum Finset.univ fun t _ => (hZ (t.1+1) (e i)).mul (hZ (t.1+1) (e j))).div_const _).sub
      continuous_const).pow 2
  let f := BoundedContinuousFunction.mkOfCompact ⟨_, hC⟩
  simp only [Matrix.sub_apply, fullBiasStandardizedPanel_gram_entry, fullBiasPopulationGram, Matrix.of_apply]
  exact f.integrable (μ := fullBiasPathLaw d)

/-- A selected block only pays for its own entries in the Gram tail
bound, independently of the number of other coordinates. -/
theorem fullBiasStandardizedGram_submatrix_opNorm_tail {d T k : ℕ} (hT : 0 < T)
    (rows : Fin k → Fin (2+d)) {ε : ℝ} (hε : 0 < ε) :
    (fullBiasPathLaw d).real {x | ε ≤
      ‖(dccColumnGram (fullBiasStandardizedPanel T x)-fullBiasPopulationGram d).submatrix rows rows‖} ≤
      ((k : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ))/ε^2 := by
  let A (x : ℕ → FullBiasCompactState d) :=
    (dccColumnGram (fullBiasStandardizedPanel T x)-fullBiasPopulationGram d).submatrix rows rows
  let E (x : ℕ → FullBiasCompactState d) := matrixEntrySquareSum (A x)
  have hEntry (i j : Fin k) : Integrable (fun x => (A x i j)^2) (fullBiasPathLaw d) :=
    gramEntry_square_integrable (rows i) (rows j)
  have hI : Integrable E (fullBiasPathLaw d) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hEntry i j))
  have hMean : (∫ x, E x ∂fullBiasPathLaw d) ≤ (k : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ) := by
    unfold E matrixEntrySquareSum
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hEntry i j))]
    calc
      _ ≤ ∑ _ : Fin k, ∑ _ : Fin k, fullBiasSampleGramConstant/(T : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_finsetSum _ (fun j _ => hEntry i j)]
        apply Finset.sum_le_sum
        intro j _
        simpa only [A, Matrix.submatrix_apply, Matrix.sub_apply, fullBiasStandardizedPanel_gram_entry,
          fullBiasPopulationGram, Matrix.of_apply] using
          sampleMoment_meanSquare hT (finSumFinEquiv.symm (rows i)) (finSumFinEquiv.symm (rows j))
      _ = _ := by simp; ring
  have hSub : {x | ε ≤ ‖A x‖} ⊆ {x | ε^2 ≤ E x} := by
    intro x hx
    change ε ≤ ‖A x‖ at hx
    change ε^2 ≤ E x
    have h := pow_le_pow_left₀ hε.le (hx.trans (matrix_opNorm_le_frobenius _)) 2
    rwa [matrixFrobenius_sq] at h
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => matrixEntrySquareSum_nonneg (A x)) hI (ε^2)
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_)
  simpa only [mul_comm] using h.trans hMean

/-- A full operator-norm tail bound for the standardized residual sample Gram. -/
theorem fullBiasStandardizedGram_opNorm_tail {d T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    (fullBiasPathLaw d).real {x | ε ≤ ‖dccColumnGram (fullBiasStandardizedPanel T x)-fullBiasPopulationGram d‖} ≤
      ((d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ))/ε^2 := by
  have hCast : ((2+d : ℕ) : ℝ) = (d : ℝ)+2 := by push_cast; ring
  simpa only [Matrix.submatrix_id_id,hCast] using
    fullBiasStandardizedGram_submatrix_opNorm_tail (d := d) hT (id : Fin (2+d) → Fin (2+d)) hε

/-- Gram concentration after the actual observed-factor OLS projection of
the standardized panel. The observed factor is independent of the DCC path. -/
theorem fullBiasStandardizedOLSGram_opNorm_tail {d T : ℕ} (hT : 0 < T) (a : Fin (2+d) → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ((fullBiasPathLaw d).prod (uniformOn (Set.univ : Set (SignState T)))).real {w | ε ≤ ‖dccColumnGram
      (scalarFactorOLSResidual (fullBiasStandardizedPanel T w.1 + Matrix.vecMulVec (signVector w.2) a)
        (signVector w.2))-fullBiasPopulationGram d‖} ≤
      (((d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ))/(ε/2)^2)
        +(d+2 : ℝ)*fullBiasShockRadius^2/(T : ℝ)/(ε/2) := by
  have hM (t : Fin T) (i : Fin (2+d)) : Measurable (fun (w : ℕ → FullBiasCompactState d) =>
      fullBiasStandardizedPanel T w t i) :=
    (fullBiasCompactShock_continuous (finSumFinEquiv.symm i)).measurable.comp (measurable_pi_apply (t.1+1))
  have hB (w : ℕ → FullBiasCompactState d) (t : Fin T) (i : Fin (2+d)) :
      |fullBiasStandardizedPanel T w t i| ≤ fullBiasShockRadius := fullBiasCompactShock_abs_le _ _
  have h := signedFactorOLS_gramError_tail_le (fullBiasPathLaw d) hT (fullBiasStandardizedPanel T)
    hM hB a (fullBiasPopulationGram d) hε
  have hRaw := fullBiasStandardizedGram_opNorm_tail (d := d) hT (show 0 < ε/2 by positivity)
  refine h.trans ?_
  simpa only [Nat.cast_add, Nat.cast_ofNat, add_comm] using
    (add_le_add hRaw (le_rfl : ((2+d : ℕ) : ℝ)*fullBiasShockRadius^2/(T : ℝ)/(ε/2) ≤ _))

/-- All leading eigenvalues used by the original temporal Gram rule
concentrate simultaneously after actual observed-factor OLS. -/
theorem fullBiasStandardizedOLS_edgeSpectrum_tail {d T : ℕ} (hDT : 2+d ≤ T)
    (a : Fin (2+d) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let U (w : (ℕ → FullBiasCompactState d) × SignState T) :=
      scalarFactorOLSResidual (fullBiasStandardizedPanel T w.1 + Matrix.vecMulVec (signVector w.2) a)
        (signVector w.2)
    ((fullBiasPathLaw d).prod (uniformOn (Set.univ : Set (SignState T)))).real {w |
      ∃ k : Fin (2+d), ε ≤
        |orderedMatrixEigenvalues (dccEdgeGram (U w)) (dccEdgeGram_posSemidef (U w)).isHermitian (Fin.castLE hDT k)-
          orderedMatrixEigenvalues (fullBiasPopulationGram d) (fullBiasPopulationGram_isHermitian d) k|} ≤
      (((d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ))/(ε/2)^2)
        +(d+2 : ℝ)*fullBiasShockRadius^2/(T : ℝ)/(ε/2) := by
  dsimp only
  have hSub : {w : (ℕ → FullBiasCompactState d) × SignState T | ∃ k : Fin (2+d), ε ≤
      |orderedMatrixEigenvalues
        (dccEdgeGram (scalarFactorOLSResidual (fullBiasStandardizedPanel T w.1 + Matrix.vecMulVec (signVector w.2) a)
          (signVector w.2))) (dccEdgeGram_posSemidef _).isHermitian (Fin.castLE hDT k)-
        orderedMatrixEigenvalues (fullBiasPopulationGram d) (fullBiasPopulationGram_isHermitian d) k|} ⊆
      {w | ε ≤ ‖dccColumnGram
        (scalarFactorOLSResidual (fullBiasStandardizedPanel T w.1 + Matrix.vecMulVec (signVector w.2) a)
          (signVector w.2))-fullBiasPopulationGram d‖} := by
    rintro w ⟨k,hk⟩
    exact hk.trans (dccEdgeGram_leading_eigenvalue_error hDT _ _ (fullBiasPopulationGram_isHermitian d) k)
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans (fullBiasStandardizedOLSGram_opNorm_tail (by omega) a hε)

end
end PoetFormal.DCC
