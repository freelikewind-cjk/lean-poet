import PoetFormal.DCCOLSGram

/-! A sufficient finite-sample condition for the actual Onatski
calibration to select one latent factor after observed OLS. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace PoetFormal.DCC

noncomputable section

theorem dccColumnGram_norm {N T : ℕ} (U : Matrix (Fin T) (Fin N) ℝ) :
    ‖dccColumnGram U‖ = (T : ℝ)⁻¹*‖U‖^2 := by
  change ‖(T : ℝ)⁻¹ • (Uᵀ*U)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (T : ℝ)⁻¹)]
  rw [show ‖Uᵀ*U‖ = ‖U‖*‖U‖ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose_mul_self U,
    pow_two]

private theorem outer_frobenius_sq {N T : ℕ} (f : Fin T → ℝ) (b : Fin N → ℝ) :
    matrixFrobenius (Matrix.vecMulVec f b)^2 = (∑ t, (f t)^2)*(∑ i, (b i)^2) := by
  rw [matrixFrobenius_sq]
  unfold matrixEntrySquareSum
  simp_rw [Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_mul]

private theorem outer_opNorm_sq_le {N T : ℕ} (f : Fin T → ℝ) (b : Fin N → ℝ) :
    ‖Matrix.vecMulVec f b‖^2 ≤ (∑ t, (f t)^2)*(∑ i, (b i)^2) := by
  rw [← outer_frobenius_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (matrix_opNorm_le_frobenius _) 2

private theorem dccEdgeGram_add_perturbation {N T : ℕ} (hNT : N ≤ T)
    (S E : Matrix (Fin T) (Fin N) ℝ) (s : ℝ) (hS : (T : ℝ)⁻¹*‖S‖^2 ≤ s) :
    ‖dccEdgeGram (S+E)-dccEdgeGram S‖ ≤ ‖dccColumnGram E‖+2*Real.sqrt (s*‖dccColumnGram E‖) := by
  let c : ℝ := (T : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  have hGram (U : Matrix (Fin T) (Fin N) ℝ) : dccEdgeGram U = c • (U*Uᵀ) := by
    simp [dccEdgeGram, c, max_eq_right hNT]
  have hD : dccEdgeGram (S+E)-dccEdgeGram S = c • (E*Eᵀ+S*Eᵀ+E*Sᵀ) := by
    rw [hGram, hGram, ← smul_sub, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    congr 1
    abel
  have hE : ‖dccColumnGram E‖ = c*‖E‖^2 := dccColumnGram_norm E
  have hCross : c*‖S‖*‖E‖ ≤ Real.sqrt (s*‖dccColumnGram E‖) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    have hs : 0 ≤ s := (mul_nonneg hc (sq_nonneg _)).trans hS
    rw [Real.sq_sqrt (mul_nonneg hs (norm_nonneg _))]
    calc
      _ = (c*‖S‖^2)*(c*‖E‖^2) := by ring
      _ ≤ _ := by rw [hE]; exact mul_le_mul_of_nonneg_right hS (mul_nonneg hc (sq_nonneg _))
  rw [hD, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hS_E : ‖S*Eᵀ‖ ≤ ‖S‖*‖E‖ := by
    simpa only [real_opNorm_transpose] using Matrix.l2_opNorm_mul S Eᵀ
  have hE_S : ‖E*Sᵀ‖ ≤ ‖S‖*‖E‖ := by
    simpa only [real_opNorm_transpose, mul_comm] using Matrix.l2_opNorm_mul E Sᵀ
  have hE_E : ‖E*Eᵀ‖ ≤ ‖E‖^2 := by
    simpa only [real_opNorm_transpose, pow_two] using Matrix.l2_opNorm_mul E Eᵀ
  calc
    _ ≤ c*(‖E‖^2+‖S‖*‖E‖+‖S‖*‖E‖) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hE_E hS_E)) hE_S)
    _ = ‖dccColumnGram E‖+2*(c*‖S‖*‖E‖) := by rw [hE]; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hCross (by norm_num))

/-- A strong enough separated rank-one signal forces the original calibrated
rule, with `kmax = 2`, to return one at every positive iteration. -/
theorem dccEdgeIterations_eq_one_of_rankOne_signal {N T : ℕ} (hNT : N ≤ T) (hT : 6 ≤ T)
    (f : Fin T → ℝ) (b : Fin N → ℝ) (E : Matrix (Fin T) (Fin N) ℝ)
    (s : ℝ) (hs : s = (T : ℝ)⁻¹*(∑ t, (f t)^2)*(∑ k, (b k)^2))
    (hGap : (dccEdgeCalibrationSensitivity 2+2)*(‖dccColumnGram E‖+2*Real.sqrt (s*‖dccColumnGram E‖)) ≤ s) :
    ∀ n, dccEdgeIterations (Matrix.vecMulVec f b+E) 2 (n+1) = some 1 := by
  let S := Matrix.vecMulVec f b
  let U := S+E
  let F : Matrix (Fin T) (Fin 1) ℝ := Matrix.of fun t _ => f t
  let c : ℝ := (T : ℝ)⁻¹*∑ k, (b k)^2
  have hc : 0 ≤ c := by positivity
  let A := c • (F*Fᵀ)
  let hA := (scaled_spatial_gram_posSemidef F hc).isHermitian
  have hRef : dccEdgeGram S = A := by
    ext i j
    simp only [dccEdgeGram, max_eq_right hNT, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, S, Matrix.vecMulVec_apply, A, F, Matrix.of_apply, Fin.sum_univ_one, c]
    have he (k : Fin N) : (f i*b k)*(f j*b k) = (f i*f j)*(b k)^2 := by ring
    simp_rw [he, ← Finset.mul_sum]
    ring
  have hLead : orderedMatrixEigenvalues A hA ⟨0, by omega⟩ = s := by
    rw [singleColumnGram_leading_eq_energy (by omega) F hc]
    simp only [F, Matrix.of_apply, c, hs]
    ring
  let ε := ‖dccColumnGram E‖+2*Real.sqrt (s*‖dccColumnGram E‖)
  have hsBound : (T : ℝ)⁻¹*‖S‖^2 ≤ s := by
    rw [hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (outer_opNorm_sq_le f b) (by positivity)
  apply dccEdgeIterations_eq_one_of_affine_edge U A hA (by decide) (by omega)
    (ε := ε) (b := 0) (fun _ => 0)
  · have hE := dccEdgeGram_add_perturbation hNT S E s hsBound
    rw [hRef, norm_sub_rev] at hE
    exact (Matrix.l2_opNorm_toEuclideanCLM _).trans_le hE
  · intro r hr hGood i
    have hr1 : r = 1 := by rcases hGood with h | h <;> omega
    subst r
    have hTail := singleColumnGram_tail_zero F hc (⟨1+i.val, by omega⟩ : Fin T) (by simp)
    change orderedMatrixEigenvalues A hA ⟨1+i.val, by omega⟩ = _
    simp only [zero_mul, add_zero]
    exact hTail
  · intro r hr
    have hr1 : r = 1 := by rcases hr with h | h <;> omega
    rw [hr1]
    simp only [abs_zero, mul_zero, zero_add]
    change dccEdgeCalibrationSensitivity 2 * ε + 2*ε ≤
      orderedMatrixEigenvalues A hA ⟨0, by omega⟩ - orderedMatrixEigenvalues A hA ⟨1, by omega⟩
    have hTail := singleColumnGram_tail_zero F hc (⟨1, by omega⟩ : Fin T) (by simp)
    rw [hLead, hTail, sub_zero]
    simpa only [add_mul, ε] using hGap
  · intro r hr i hi hiMax
    omega

private def observedProjection {T : ℕ} (x : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  1-(T : ℝ)⁻¹ • Matrix.vecMulVec x x

private theorem observedProjection_mul {N T : ℕ} (x : Fin T → ℝ) (U : Matrix (Fin T) (Fin N) ℝ) :
    observedProjection x * U = scalarFactorOLSResidual U x := by
  rw [observedProjection, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]
  ext t i
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.vecMul_apply, Matrix.col_apply, dotProduct, scalarFactorOLSResidual, Matrix.of_apply, scalarFactorOLS, rankOneSofarCross,
    div_eq_mul_inv]
  ring

private theorem observedProjection_opNorm_le_one {T : ℕ} (hT : 0 < T)
    (x : Fin T → ℝ) (hx : rankOneScoreNormalized x) : ‖observedProjection x‖ ≤ 1 := by
  let Q := (T : ℝ)⁻¹ • Matrix.vecMulVec x x
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hd : x ⬝ᵥ x = (T : ℝ) := by simpa only [dotProduct, rankOneScoreNormalized, pow_two] using hx
  have hOuter : Matrix.vecMulVec x x * Matrix.vecMulVec x x = (T : ℝ) • Matrix.vecMulVec x x := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hd]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hQ : Q*Q = Q := by
    unfold Q
    rw [Matrix.smul_mul, Matrix.mul_smul, hOuter, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hTr, mul_one]
  have hIdempotent : observedProjection x * observedProjection x = observedProjection x := by
    change (1-Q)*(1-Q) = 1-Q
    simp only [mul_sub, mul_one, sub_mul, one_mul, hQ, sub_self, sub_zero]
  have hHermitian : (observedProjection x)ᴴ = observedProjection x := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [observedProjection, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (observedProjection x)
  rw [hHermitian, hIdempotent] at hn
  by_contra h
  have hh := lt_of_not_ge h
  nlinarith [mul_pos (lt_trans zero_lt_one hh) (sub_pos.mpr hh)]

/-- The actual observed OLS step cannot increase the spatial Gram norm. -/
theorem dccColumnGram_observedProjection_norm_le {N T : ℕ} (hT : 0 < T)
    (U : Matrix (Fin T) (Fin N) ℝ) (x : Fin T → ℝ) (hx : rankOneScoreNormalized x) :
    ‖dccColumnGram (scalarFactorOLSResidual U x)‖ ≤ ‖dccColumnGram U‖ := by
  have h := (Matrix.l2_opNorm_mul (observedProjection x) U).trans
    (mul_le_mul_of_nonneg_right (observedProjection_opNorm_le_one hT x hx) (norm_nonneg _))
  rw [observedProjection_mul, one_mul] at h
  rw [dccColumnGram_norm, dccColumnGram_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)

/-- The sample overlap of the normalized observable and latent scores. -/
def dccScoreOverlap {T : ℕ} (x f : Fin T → ℝ) : ℝ := (∑ t, x t*f t)/(T : ℝ)

def residualLatentScore {T : ℕ} (x f : Fin T → ℝ) : Fin T → ℝ :=
  fun t => f t-x t*dccScoreOverlap x f

private theorem observedProjection_latent_score {T : ℕ} (x f : Fin T → ℝ) :
    observedProjection x *ᵥ f = residualLatentScore x f := by
  let F : Matrix (Fin T) (Fin 1) ℝ := Matrix.of fun t _ => f t
  have h := observedProjection_mul x F
  funext t
  exact congrArg (fun A : Matrix (Fin T) (Fin 1) ℝ => A t 0) h

/-- The same OLS projection acts on the latent score and on the noise panel. -/
theorem scalarFactorOLSResidual_add_latent {N T : ℕ} (hT : 0 < T)
    (Z : Matrix (Fin T) (Fin N) ℝ) (x f : Fin T → ℝ) (a b : Fin N → ℝ)
    (hx : rankOneScoreNormalized x) :
    scalarFactorOLSResidual (Z+Matrix.vecMulVec f b+Matrix.vecMulVec x a) x =
      Matrix.vecMulVec (residualLatentScore x f) b+scalarFactorOLSResidual Z x := by
  rw [scalarFactorOLSResidual_add_observed hT _ _ hx, ← observedProjection_mul, Matrix.mul_add,
    Matrix.mul_vecMulVec, observedProjection_latent_score, observedProjection_mul]
  exact add_comm _ _

private theorem residualLatentScore_energy {T : ℕ} (hT : 0 < T) (x f : Fin T → ℝ)
    (hx : rankOneScoreNormalized x) (hf : rankOneScoreNormalized f) :
    (∑ t, (residualLatentScore x f t)^2) = (T : ℝ)*(1-(dccScoreOverlap x f)^2) := by
  let F : Matrix (Fin T) (Fin 1) ℝ := Matrix.of fun t _ => f t
  have h := scalarFactorOLSResidual_energy_decomposition hT F x hx 0 0
  simp only [mul_zero, sub_zero] at h
  change (∑ t, (f t)^2) = (∑ t, (residualLatentScore x f t)^2)+(T : ℝ)*(dccScoreOverlap x f)^2 at h
  rw [show (∑ t, (f t)^2) = (T : ℝ) from hf] at h
  linarith

/-- A fixed sufficient ratio of remaining latent energy to noise Gram norm
for the calibrated choice with `kmax = 2`. -/
def dccRankOneDominance : ℝ :=
  2*(dccEdgeCalibrationSensitivity 2+2)*(1+2*(dccEdgeCalibrationSensitivity 2+2))

theorem dccRankOneDominance_nonneg : 0 ≤ dccRankOneDominance := by
  unfold dccRankOneDominance
  have h := dccEdgeCalibrationSensitivity_nonneg 2
  positivity

private theorem dccRankOneDominance_sufficient {s e : ℝ} (he : 0 ≤ e)
    (h : dccRankOneDominance*e ≤ s) :
    (dccEdgeCalibrationSensitivity 2+2)*(e+2*Real.sqrt (s*e)) ≤ s := by
  let L := dccEdgeCalibrationSensitivity 2+2
  have hs : 0 ≤ s := (mul_nonneg dccRankOneDominance_nonneg he).trans h
  have hC : 2*L*(1+2*L)*e ≤ s := h
  have hSq : (Real.sqrt s-2*L*Real.sqrt e)^2 = s-4*L*(Real.sqrt s*Real.sqrt e)+4*L^2*e := by
    calc
      _ = (Real.sqrt s)^2-4*L*(Real.sqrt s*Real.sqrt e)+4*L^2*(Real.sqrt e)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hs, Real.sq_sqrt he]
  have hh := sq_nonneg (Real.sqrt s-2*L*Real.sqrt e)
  rw [hSq] at hh
  change L*(e+2*Real.sqrt (s*e)) ≤ s
  rw [Real.sqrt_mul hs]
  nlinarith only [hh,hC]

/-- With one latent factor and one observed factor the actual calibrated
rank is one whenever the latent energy surviving OLS dominates noise. -/
theorem dccEdgeIterations_eq_one_of_observed_latent {N T : ℕ} (hNT : N ≤ T) (hT : 6 ≤ T)
    (Z : Matrix (Fin T) (Fin N) ℝ) (x f : Fin T → ℝ) (a b : Fin N → ℝ)
    (hx : rankOneScoreNormalized x) (hf : rankOneScoreNormalized f)
    (hGap : dccRankOneDominance*‖dccColumnGram Z‖ ≤
      (1-(dccScoreOverlap x f)^2)*∑ k, (b k)^2) :
    ∀ n, dccEdgeIterations (scalarFactorOLSResidual (Z+Matrix.vecMulVec f b+Matrix.vecMulVec x a) x)
      2 (n+1) = some 1 := by
  have hTpos : 0 < T := by omega
  let E := scalarFactorOLSResidual Z x
  let f' := residualLatentScore x f
  let s := (1-(dccScoreOverlap x f)^2)*∑ k, (b k)^2
  have hRes : scalarFactorOLSResidual (Z+Matrix.vecMulVec f b+Matrix.vecMulVec x a) x = Matrix.vecMulVec f' b+E :=
    scalarFactorOLSResidual_add_latent hTpos Z x f a b hx
  have hS : s = (T : ℝ)⁻¹*(∑ t, (f' t)^2)*(∑ k, (b k)^2) := by
    have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTpos.ne'
    rw [residualLatentScore_energy hTpos x f hx hf]
    unfold s
    field_simp [hTr]
  have hG : dccRankOneDominance * ‖dccColumnGram E‖ ≤ s :=
    (mul_le_mul_of_nonneg_left (dccColumnGram_observedProjection_norm_le hTpos Z x hx)
      dccRankOneDominance_nonneg).trans hGap
  rw [hRes]
  exact dccEdgeIterations_eq_one_of_rankOne_signal hNT hT f' b E s hS
    (dccRankOneDominance_sufficient (norm_nonneg _) hG)

end
end PoetFormal.DCC
