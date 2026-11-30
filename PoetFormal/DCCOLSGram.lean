import PoetFormal.DCCSignedFactorOLS
import PoetFormal.DCCGarchInputs
import PoetFormal.DCCConditionalExpectation
import PoetFormal.DCCEdgeCalibration
import PoetFormal.FrobeniusOperator

/-! Sample Gram perturbation caused by the actual observed-factor OLS step. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators ENNReal

namespace PoetFormal.DCC

noncomputable section

/-- The spatial Gram matrix of a time-by-coordinate sample, scaled by `1/T`. -/
abbrev dccColumnGram {N T : ℕ} (Y : Matrix (Fin T) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  residualSampleCovariance Yᵀ

theorem dccColumnGram_entry {N T : ℕ} (Y : Matrix (Fin T) (Fin N) ℝ) (i j : Fin N) :
    dccColumnGram Y i j = (∑ t, Y t i*Y t j)/(T : ℝ) := by
  simp only [dccColumnGram, residualSampleCovariance, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, div_eq_inv_mul]

theorem scalarFactorOLSResidual_add_observed {N T : ℕ} (hT : 0 < T)
    (U : Matrix (Fin T) (Fin N) ℝ) (x : Fin T → ℝ) (hx : rankOneScoreNormalized x) (a : Fin N → ℝ) :
    scalarFactorOLSResidual (U + Matrix.vecMulVec x a) x = scalarFactorOLSResidual U x := by
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hCoef (i : Fin N) : scalarFactorOLS (U + Matrix.vecMulVec x a) x i =
      scalarFactorOLS U x i+a i := by
    unfold scalarFactorOLS rankOneSofarCross
    simp_rw [Matrix.add_apply, Matrix.vecMulVec_apply, mul_add, ← mul_assoc, ← pow_two]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hx]
    field_simp [hTr]
  ext t i
  simp only [scalarFactorOLSResidual, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply, hCoef]
  ring

/-- The exact observed-factor projection subtracts the outer product of
the fitted scalar coefficient vector from the normalized sample Gram matrix. -/
theorem dccColumnGram_scalarFactorOLSResidual {N T : ℕ} (hT : 0 < T)
    (U : Matrix (Fin T) (Fin N) ℝ) (x : Fin T → ℝ) (hx : rankOneScoreNormalized x) :
    dccColumnGram (scalarFactorOLSResidual U x) =
      dccColumnGram U - Matrix.vecMulVec (scalarFactorOLS U x) (scalarFactorOLS U x) := by
  let c := scalarFactorOLS U x
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hCross (i : Fin N) : (∑ t, x t*U t i) = (T : ℝ)*c i := by
    unfold c scalarFactorOLS rankOneSofarCross
    field_simp [hTr]
  ext i j
  simp only [dccColumnGram_entry, Matrix.sub_apply, Matrix.vecMulVec_apply, scalarFactorOLSResidual, Matrix.of_apply]
  change (∑ t, (U t i-x t*c i)*(U t j-x t*c j))/(T : ℝ) =
    (∑ t, U t i*U t j)/(T : ℝ)-c i*c j
  have he (t : Fin T) : (U t i-x t*c i)*(U t j-x t*c j) =
      U t i*U t j-c i*(x t*U t j)-c j*(x t*U t i)+(c i*c j)*(x t)^2 := by ring
  have hNorm : (∑ t, (x t)^2) = (T : ℝ) := hx
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hCross, hNorm]
  field_simp [hTr]
  ring

private theorem outer_opNorm_le_sum_sq {N : ℕ} (c : Fin N → ℝ) :
    ‖Matrix.vecMulVec c c‖ ≤ ∑ i, (c i)^2 := by
  refine (matrix_opNorm_le_frobenius _).trans ?_
  apply le_of_sq_le_sq _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [matrixFrobenius_sq]
  unfold matrixEntrySquareSum
  simp_rw [Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← pow_two]

private theorem signedFactorAverage_abs_le {T : ℕ} (hT : 0 < T) (s : SignState T)
    (u : Fin T → ℝ) {M : ℝ} (hM : ∀ t, |u t| ≤ M) : |signedFactorAverage u s| ≤ M := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  unfold signedFactorAverage
  rw [abs_div, abs_of_pos hTp]
  apply (div_le_iff₀ hTp).mpr
  calc
    _ ≤ ∑ t, |signVector s t*u t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin T, M := Finset.sum_le_sum fun t _ => by
      have hSign : |signVector s t| = 1 := by cases ht : s t <;> norm_num [signVector, ht]
      simpa only [abs_mul, hSign, one_mul] using hM t
    _ = _ := by simp [mul_comm]

theorem signedFactorAverage_square_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 0 < T) (u : Ω → Fin T → ℝ)
    (hm : ∀ t, Measurable (fun w => u w t)) {M : ℝ} (hM : ∀ w t, |u w t| ≤ M) :
    Integrable (fun w => (signedFactorAverage (u w.1) w.2)^2)
      (μ.prod (uniformOn (Set.univ : Set (SignState T)))) := by
  let G (w : Ω × SignState T) := (signedFactorAverage (u w.1) w.2)^2
  have hG : Measurable G := by
    unfold G signedFactorAverage
    refine ((Finset.measurable_fun_sum Finset.univ fun t _ => ?_).div_const _).pow_const _
    exact ((Measurable.of_discrete : Measurable (fun s => signVector s t)).comp measurable_snd).mul
      ((hm t).comp measurable_fst)
  have hBound (w : Ω × SignState T) : G w ≤ M^2 := by
    change (signedFactorAverage (u w.1) w.2)^2 ≤ M^2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (signedFactorAverage_abs_le hT w.2 (u w.1) (hM w.1)) 2
  exact Integrable.of_bound hG.aestronglyMeasurable (M^2)
    (Eventually.of_forall fun w => by
      have hNonneg : 0 ≤ G w := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hNonneg]
      exact hBound w)

theorem signedFactorAverage_square_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 0 < T) (u : Ω → Fin T → ℝ)
    (hm : ∀ t, Measurable (fun w => u w t)) {M : ℝ} (hM : ∀ w t, |u w t| ≤ M) :
    (∫ w, (signedFactorAverage (u w.1) w.2)^2
      ∂μ.prod (uniformOn (Set.univ : Set (SignState T)))) ≤ M^2/(T : ℝ) := by
  let ν := uniformOn (Set.univ : Set (SignState T))
  let G (w : Ω × SignState T) := (signedFactorAverage (u w.1) w.2)^2
  have hI : Integrable G (μ.prod ν) := signedFactorAverage_square_integrable μ hT u hm hM
  change (∫ w, G w ∂μ.prod ν) ≤ _
  rw [integral_prod _ hI]
  have hInner (w : Ω) : (∫ s, G (w,s) ∂ν) ≤ M^2/(T : ℝ) := by
    change (∫ s, (signedFactorAverage (u w) s)^2 ∂uniformOn (Set.univ : Set (SignState T))) ≤ _
    rw [uniformOn_integral_real]
    change uniformReset (fun s => (signedFactorAverage (u w) s)^2) ≤ _
    rw [signedFactorAverage_meanSquare]
    have hTp : (0 : ℝ) < T := by exact_mod_cast hT
    have hSum : (∑ t, (u w t)^2) ≤ (T : ℝ)*M^2 := by
      calc
        _ ≤ ∑ _ : Fin T, M^2 := Finset.sum_le_sum fun t _ => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u w t)) (hM w t) 2
        _ = _ := by simp
    refine (div_le_div_of_nonneg_right hSum (sq_nonneg _)).trans_eq ?_
    field_simp [hTp.ne']
  have hC := integral_mono hI.integral_prod_left (integrable_const (M^2/(T : ℝ))) hInner
  simpa only [integral_const, probReal_univ, one_smul] using hC

/-- Independent observed signs give an order `N/T` bound on the actual
OLS Gram correction for any bounded measurable latent-plus-noise panel. -/
theorem signedFactorOLS_gramCorrection_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N T : ℕ} (hT : 0 < T) (U : Ω → Matrix (Fin T) (Fin N) ℝ)
    (hm : ∀ t i, Measurable (fun w => U w t i)) {M : ℝ} (hM : ∀ w t i, |U w t i| ≤ M)
    (a : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (uniformOn (Set.univ : Set (SignState T)))).real {w |
      ε ≤ ‖dccColumnGram (scalarFactorOLSResidual (U w.1 + Matrix.vecMulVec (signVector w.2) a) (signVector w.2))
        - dccColumnGram (U w.1)‖} ≤ (N : ℝ)*M^2/(T : ℝ)/ε := by
  let ν := uniformOn (Set.univ : Set (SignState T))
  let c (w : Ω × SignState T) (i : Fin N) := signedFactorAverage (fun t => U w.1 t i) w.2
  let e (w : Ω × SignState T) := ∑ i, (c w i)^2
  have hI (i : Fin N) : Integrable (fun w => (c w i)^2) (μ.prod ν) :=
    signedFactorAverage_square_integrable μ hT (fun w t => U w t i) (hm · i) (fun w t => hM w t i)
  have hMean : (∫ w, e w ∂μ.prod ν) ≤ (N : ℝ)*M^2/(T : ℝ) := by
    unfold e
    rw [integral_finsetSum _ (fun i _ => hI i)]
    calc
      _ ≤ ∑ _ : Fin N, M^2/(T : ℝ) := Finset.sum_le_sum fun i _ =>
        signedFactorAverage_square_integral_le μ hT (fun w t => U w t i) (hm · i) (fun w t => hM w t i)
      _ = _ := by simp [mul_div_assoc]
  have hSub : {w : Ω × SignState T |
      ε ≤ ‖dccColumnGram (scalarFactorOLSResidual (U w.1 + Matrix.vecMulVec (signVector w.2) a) (signVector w.2))
        - dccColumnGram (U w.1)‖} ⊆ {w | ε ≤ e w} := by
    intro w hw
    have hx : rankOneScoreNormalized (signVector w.2) := by simp [rankOneScoreNormalized, signVector_sq]
    have hC : scalarFactorOLS (U w.1) (signVector w.2) = c w := rfl
    change ε ≤ ‖dccColumnGram (scalarFactorOLSResidual (U w.1 + Matrix.vecMulVec (signVector w.2) a) (signVector w.2))
      - dccColumnGram (U w.1)‖ at hw
    rw [scalarFactorOLSResidual_add_observed hT _ _ hx, dccColumnGram_scalarFactorOLSResidual hT _ _ hx,
      hC, sub_sub_cancel_left, norm_neg] at hw
    exact hw.trans (outer_opNorm_le_sum_sq (c w))
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ((le_div_iff₀ hε).mpr ?_)
  have hNI : 0 ≤ᵐ[μ.prod ν] e := Eventually.of_forall fun w => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := mul_meas_ge_le_integral_of_nonneg hNI (integrable_finsetSum _ (fun i _ => hI i)) ε
  simpa only [mul_comm] using hh.trans hMean

/-- The independent-factor OLS error bound transfers any supplied raw-panel
Gram tail bound to the actual residual Gram. -/
theorem signedFactorOLS_gramError_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N T : ℕ} (hT : 0 < T) (U : Ω → Matrix (Fin T) (Fin N) ℝ)
    (hm : ∀ t i, Measurable (fun w => U w t i)) {M : ℝ} (hM : ∀ w t i, |U w t i| ≤ M)
    (a : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (uniformOn (Set.univ : Set (SignState T)))).real {w | ε ≤ ‖dccColumnGram
      (scalarFactorOLSResidual (U w.1 + Matrix.vecMulVec (signVector w.2) a) (signVector w.2))-P‖} ≤
      μ.real {w | ε/2 ≤ ‖dccColumnGram (U w)-P‖}+(N : ℝ)*M^2/(T : ℝ)/(ε/2) := by
  let ν := uniformOn (Set.univ : Set (SignState T))
  let G (w : Ω × SignState T) := dccColumnGram
    (scalarFactorOLSResidual (U w.1 + Matrix.vecMulVec (signVector w.2) a) (signVector w.2))
  let S : Set Ω := {w | ε/2 ≤ ‖dccColumnGram (U w)-P‖}
  let E : Set (Ω × SignState T) := {w | ε/2 ≤ ‖G w-dccColumnGram (U w.1)‖}
  have hSub : {w | ε ≤ ‖G w-P‖} ⊆ Prod.fst ⁻¹' S ∪ E := by
    intro w hw
    by_contra h
    have hRaw : ‖dccColumnGram (U w.1)-P‖ < ε/2 := lt_of_not_ge fun hn => h (Or.inl hn)
    have hProj : ‖G w-dccColumnGram (U w.1)‖ < ε/2 := lt_of_not_ge fun hn => h (Or.inr hn)
    have hNorm : ‖G w-P‖ ≤ ‖G w-dccColumnGram (U w.1)‖+‖dccColumnGram (U w.1)-P‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (G w-dccColumnGram (U w.1)) (dccColumnGram (U w.1)-P)
    change ε ≤ ‖G w-P‖ at hw
    linarith
  have hFst : (μ.prod ν).map Prod.fst = μ := Measure.fst_prod
  have hRaw : (μ.prod ν).real (Prod.fst ⁻¹' S) ≤ μ.real S := by
    have h := Measure.le_map_apply (μ := μ.prod ν) measurable_fst.aemeasurable S
    rw [hFst] at h
    exact ENNReal.toReal_mono (measure_ne_top _ _) h
  have hProj : (μ.prod ν).real E ≤ (N : ℝ)*M^2/(T : ℝ)/(ε/2) :=
    signedFactorOLS_gramCorrection_tail μ hT U hm hM a (by positivity)
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hRaw hProj))

/-- The author's temporal Gram uses the same leading spectrum as the
spatial residual Gram when the sample has at least as many dates as coordinates. -/
theorem dccEdgeGram_leading_eigenvalue_error {N T : ℕ} (hNT : N ≤ T)
    (U : Matrix (Fin T) (Fin N) ℝ) (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.IsHermitian) (k : Fin N) :
    |orderedMatrixEigenvalues (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian (Fin.castLE hNT k)-
      orderedMatrixEigenvalues P hP k| ≤ ‖dccColumnGram U-P‖ := by
  let c : ℝ := (T : ℝ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hTime : dccEdgeGram U = c • (U*Uᵀ) := by simp [dccEdgeGram, c, max_eq_right hNT]
  have hSpace : (dccColumnGram U).IsHermitian := (scaled_time_gram_posSemidef U hc).isHermitian
  have hEq := scaled_gram_ordered_eigenvalues_eq U hc hNT le_rfl k
  have hTimeEigen := orderedEigenvalues_congr (dccEdgeGram_posSemidef U).isHermitian
    (scaled_spatial_gram_posSemidef U hc).isHermitian hTime
  rw [hTimeEigen]
  simp only [Fin.castLE_rfl, id_eq] at hEq
  rw [hEq]
  change |orderedMatrixEigenvalues (dccColumnGram U) hSpace k-orderedMatrixEigenvalues P hP k| ≤ _
  apply abs_le.mpr
  constructor
  · have h := orderedMatrixEigenvalues_sub_le_norm P (dccColumnGram U) hP hSpace k
    rw [Matrix.l2_opNorm_toEuclideanCLM, norm_sub_rev] at h
    linarith
  · simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
      orderedMatrixEigenvalues_sub_le_norm (dccColumnGram U) P hSpace hP k

end
end PoetFormal.DCC
