import PoetFormal.DynamicMatrixFactorEstimatorProbability

/-! The lag-one TIPUP statistic of Han et al., equation (2.7), in the
matrix case. We use the orientation and pair denominator of the paper. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- The lag-one cross statistic with the earlier observation on the left.
TIPUP is obtained by using the same series in both arguments. -/
def tipupLagOneCrossMoment {d e : ℕ} (X Y : ℕ → Matrix (Fin d) (Fin e) ℝ) (T : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (((T-1 : ℕ) : ℝ)⁻¹) • ∑ t ∈ Finset.range (T-1), X (t+1) * (Y (t+2))ᵀ

private def tipupFactorCoordinate (columns : Bool) (i a : Fin 2) : Fin 4 :=
  if columns then ⟨a.val+2*i.val,by omega⟩ else ⟨i.val+2*a.val,by omega⟩

def tipupFactorMode (columns : Bool) (x : Fin 4 → ℝ) : M₂ :=
  if columns then (factorMatrix x)ᵀ else factorMatrix x

theorem tipupFactorMode_apply (columns : Bool) (x : Fin 4 → ℝ) (i j : Fin 2) :
    tipupFactorMode columns x i j = x (tipupFactorCoordinate columns i j) := by
  cases columns <;> rfl

/-- The mode contraction takes the earlier coordinate as its row index.
The stored vector lag moment places the later coordinate first. -/
def tipupLagMomentContraction (columns : Bool) (G : M₄) : M₂ :=
  Matrix.of fun i j => ∑ a : Fin 2,
    G (tipupFactorCoordinate columns j a) (tipupFactorCoordinate columns i a)

theorem tipupLagOne_eq_lagMomentByPairs (columns : Bool) (x : ℕ → Fin 4 → ℝ) (T : ℕ) :
    tipupLagOneCrossMoment (fun t => tipupFactorMode columns (x t))
      (fun t => tipupFactorMode columns (x t)) T =
      tipupLagMomentContraction columns (paperLagMomentByPairs x T 1) := by
  ext i j
  simp only [tipupLagOneCrossMoment, tipupLagMomentContraction, paperLagMomentByPairs,
    Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, tipupFactorMode_apply, Matrix.vecMulVec_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [show ∀ t : ℕ, t+1+1 = t+2 by intro t; omega, mul_comm]

/-- Explicit normalized canonical signals for the row and column TIPUP
matrices. Each diagonal entry is the sum of the two lag-one moments
along the contracted mode. -/
theorem gaussianTIPUP_population_signal (columns : Bool) :
    tipupLagMomentContraction columns (gaussianGammaLag 1) =
      Matrix.diagonal (if columns then ![139/80,600/391+16/5] else ![15/16+600/391,4]) := by
  rw [gaussianGammaLag_one, gaussianGammaOne, gaussianGammaZero, Matrix.diagonal_mul_diagonal]
  ext i j
  cases columns <;> fin_cases i <;> fin_cases j <;>
    norm_num [tipupLagMomentContraction, tipupFactorCoordinate, Matrix.diagonal, Fin.sum_univ_succ,
      autoregression, stationaryVariance, innovationVariance]

/-- Both rank-two signals pass the no-cancellation rank condition for
one-lag TIPUP in the Gaussian witness. -/
theorem gaussianTIPUP_population_signal_invertible (columns : Bool) :
    IsUnit (tipupLagMomentContraction columns (gaussianGammaLag 1)).det := by
  rw [gaussianTIPUP_population_signal, Matrix.det_diagonal, isUnit_iff_ne_zero]
  cases columns <;> norm_num [Fin.prod_univ_succ]

theorem tipupLagMomentContraction_continuous (columns : Bool) :
    Continuous (tipupLagMomentContraction columns) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun G : M₄ => ∑ a : Fin 2,
    G (tipupFactorCoordinate columns j a) (tipupFactorCoordinate columns i a))
  exact continuous_finsetSum _ fun a _ =>
    (continuous_id : Continuous (id : M₄ → M₄)).matrix_elem
      (tipupFactorCoordinate columns j a) (tipupFactorCoordinate columns i a)

private theorem oneLagPairRatio_tendsto :
    Tendsto (fun T : ℕ => (((T-1 : ℕ) : ℝ)/(T : ℝ))) atTop (𝓝 1) := by
  have h : Tendsto (fun T : ℕ => 1-1/(T : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
  have hn : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  rw [Nat.cast_sub hT,sub_div,div_self hn,Nat.cast_one]

set_option maxHeartbeats 650000 in
theorem gaussianPaperLagOne_byPairs_tendsto :
    TendstoInMeasure gaussianSeedLaw
      (fun (T : ℕ) (ω : GaussianSeedPath) =>
        paperLagMomentByPairs (fun t i => gaussianFactor t i ω) T 1)
      atTop (fun _ => gaussianGammaLag 1) := by
  let q (T : ℕ) := (((T-1 : ℕ) : ℝ)/(T : ℝ))
  have hq : TendstoInMeasure gaussianSeedLaw (fun T _ => q T) atTop (fun _ => 1) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (.of_forall fun _ => oneLagPairRatio_tendsto)
  have hp : TendstoInMeasure gaussianSeedLaw (fun T ω => (q T,gaussianPaperLagMoment 1 T ω))
      atTop (fun _ => (1,gaussianGammaLag 1)) :=
    tendstoInMeasure_pair_at_const (E := ℝ) (F := M₄) (X := fun T _ => q T)
      (Y := gaussianPaperLagMoment 1) hq (gaussianPaperLagMoment_frobenius_tendsto 1)
  let f (p : ℝ × M₄) := p.1⁻¹ • p.2
  have hc : ContinuousAt f (1,gaussianGammaLag 1) := by
    have hi : ContinuousAt (fun p : ℝ × M₄ => p.1⁻¹) (1,gaussianGammaLag 1) :=
      (continuousAt_inv₀ (by norm_num : (1 : ℝ) ≠ 0)).comp_of_eq continuous_fst.continuousAt rfl
    exact hi.smul continuous_snd.continuousAt
  have he (T : ℕ) (ω : GaussianSeedPath) :
      (q T)⁻¹ • gaussianPaperLagMoment 1 T ω =
        paperLagMomentByPairs (fun t i => gaussianFactor t i ω) T 1 := by
    rw [gaussianPaperLagMoment, paperLagMoment_eq_byPairs, smul_smul]
    by_cases hz : T-1 = 0
    · simp [paperLagMomentByPairs,hz]
    · have ht : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
      have hd : ((T-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hz
      rw [show q T = ((T-1 : ℕ) : ℝ)/(T : ℝ) from rfl,
        inv_mul_cancel₀ (div_ne_zero hd ht),one_smul]
  have h := tendstoInMeasure_map_at_const (E := ℝ × M₄) (F := M₄)
    (X := fun T ω => (q T,gaussianPaperLagMoment 1 T ω)) (x := (1,gaussianGammaLag 1))
    (g := f) hp hc
  simpa only [f,inv_one,one_smul,he] using h

/-- Consistency of the true-factor TIPUP input with the exact denominator
and orientation in Han et al. equation (2.7). -/
theorem gaussianTIPUP_signal_sample_tendsto (columns : Bool) :
    TendstoInMeasure gaussianSeedLaw (fun (T : ℕ) (ω : GaussianSeedPath) =>
      tipupLagOneCrossMoment
        (fun t => tipupFactorMode columns (fun i => gaussianFactor t i ω))
        (fun t => tipupFactorMode columns (fun i => gaussianFactor t i ω)) T)
      atTop (fun _ => tipupLagMomentContraction columns (gaussianGammaLag 1)) := by
  simp_rw [tipupLagOne_eq_lagMomentByPairs]
  exact tendstoInMeasure_map_at_const (E := M₄) (F := M₂)
    (g := tipupLagMomentContraction columns) gaussianPaperLagOne_byPairs_tendsto
    (tipupLagMomentContraction_continuous columns).continuousAt

theorem tipupLagOneCrossMoment_smul {d e : ℕ} (X Y : ℕ → Matrix (Fin d) (Fin e) ℝ)
    (a b : ℝ) (T : ℕ) :
    tipupLagOneCrossMoment (fun t => a • X t) (fun t => b • Y t) T =
      (a*b) • tipupLagOneCrossMoment X Y T := by
  simp only [tipupLagOneCrossMoment, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.smul_sum, smul_smul]
  congr 1
  ring

theorem tipupLagOneCrossMoment_signal_noise {d e : ℕ}
    (S N : ℕ → Matrix (Fin d) (Fin e) ℝ) (T : ℕ) :
    tipupLagOneCrossMoment (fun t => S t+N t) (fun t => S t+N t) T =
      tipupLagOneCrossMoment S S T + tipupLagOneCrossMoment S N T +
        tipupLagOneCrossMoment N S T + tipupLagOneCrossMoment N N T := by
  simp only [tipupLagOneCrossMoment, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib, smul_add]
  abel

theorem tipupLagOneCrossMoment_loaded {d e r s : ℕ}
    (L : Matrix (Fin d) (Fin r) ℝ) (R : Matrix (Fin e) (Fin s) ℝ)
    (X Y : ℕ → Matrix (Fin r) (Fin s) ℝ) (T : ℕ) (hR : Rᵀ*R = 1) :
    tipupLagOneCrossMoment (fun t => L*X t*Rᵀ) (fun t => L*Y t*Rᵀ) T =
      L*tipupLagOneCrossMoment X Y T*Lᵀ := by
  simp only [tipupLagOneCrossMoment, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Rᵀ R,hR,Matrix.one_mul]

def observedTIPUPMode (columns : Bool) (T : ℕ) (ω : ObservationPath T) (t : ℕ) :
    Matrix (Fin (T+2)) (Fin (T+2)) ℝ :=
  if columns then (observedMatrix T t ω)ᵀ else observedMatrix T t ω

def normalizedTIPUPNoise (columns : Bool) (T : ℕ) (ω : ObservationPath T) (t : ℕ) :
    Matrix (Fin (T+2)) (Fin (T+2)) ℝ :=
  (((T+2 : ℕ) : ℝ)⁻¹) •
    (if columns then (observationNoise T t ω)ᵀ else observationNoise T t ω)

theorem normalized_observedTIPUPMode_eq (columns : Bool) (T : ℕ) (ω : ObservationPath T) (t : ℕ) :
    (((T+2 : ℕ) : ℝ)⁻¹) • observedTIPUPMode columns T ω t =
      coordinateLoading T * tipupFactorMode columns (fun i => gaussianFactor t i ω.1) *
        (coordinateLoading T)ᵀ + normalizedTIPUPNoise columns T ω t := by
  have hSignal : (((T+2 : ℕ) : ℝ)) ≠ 0 := by positivity
  cases columns <;>
    simp only [observedTIPUPMode, observedMatrix, tipupFactorMode, normalizedTIPUPNoise,
      Bool.false_eq_true, ite_false, ite_true, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, smul_add, smul_smul,
      inv_mul_cancel₀ hSignal,one_smul,Matrix.mul_assoc]

/-- The sample matrix actually supplied to the lag-one TIPUP SVD splits
into the embedded rank-two signal and three noise terms. We divide by
the positive scalar λ², preserving the singular subspaces. -/
theorem gaussianTIPUP_observed_sample_decomposition (columns : Bool) (T : ℕ) (ω : ObservationPath T) :
    let U := coordinateLoading T
    let F (t : ℕ) := tipupFactorMode columns (fun i => gaussianFactor t i ω.1)
    let S (t : ℕ) := U*F t*Uᵀ
    let N := normalizedTIPUPNoise columns T ω
    let X := observedTIPUPMode columns T ω
    ((((T+2 : ℕ) : ℝ)⁻¹)^2) • tipupLagOneCrossMoment X X T =
      U*tipupLagOneCrossMoment F F T*Uᵀ +
        tipupLagOneCrossMoment S N T + tipupLagOneCrossMoment N S T + tipupLagOneCrossMoment N N T := by
  intro U F S N X
  rw [pow_two, ← tipupLagOneCrossMoment_smul X X, show
    (fun t => (((T+2 : ℕ) : ℝ)⁻¹) • X t) = (fun t => S t+N t) from
      funext fun t => normalized_observedTIPUPMode_eq columns T ω t]
  rw [tipupLagOneCrossMoment_signal_noise, tipupLagOneCrossMoment_loaded U U F F T
    (coordinateLoading_orthonormal T)]

theorem frobenius_orthogonalResidual_le {d e r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (A : Matrix (Fin d) (Fin e) ℝ)
    (hU : Uᵀ*U = 1) : ‖A-(U*Uᵀ)*A‖ ≤ ‖A‖ := by
  let P := U*Uᵀ
  let Q := 1-P
  have hPs : Pᵀ = P := by simp [P,Matrix.transpose_mul]
  have hP2 : P*P = P := by
    simp only [P,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U,hU,Matrix.one_mul]
  have hQs : Qᵀ = Q := by simp [Q,Matrix.transpose_sub,hPs]
  have hQ2 : Q*Q = Q := by
    simp only [Q,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hP2]
    abel
  have hsplit : Q+P = 1 := by simp [Q]
  have hh : ((Q*A)ᵀ*(Q*A)).trace + ((P*A)ᵀ*(P*A)).trace = (Aᵀ*A).trace := by
    simp only [Matrix.transpose_mul,hPs,hQs]
    have he : Aᵀ*Q*(Q*A)+Aᵀ*P*(P*A) = Aᵀ*A := by
      rw [Matrix.mul_assoc Aᵀ Q,Matrix.mul_assoc Aᵀ P,← Matrix.mul_assoc Q Q A,
        ← Matrix.mul_assoc P P A,hQ2,hP2,← Matrix.mul_add,← Matrix.add_mul,hsplit,Matrix.one_mul]
    rw [← Matrix.trace_add,he]
  simp only [trace_transpose_mul_eq_energy,matrixFrobenius_eq_norm] at hh
  have hbound : ‖Q*A‖ ≤ ‖A‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [hh,sq_nonneg ‖P*A‖]
  simpa only [Q,P,Matrix.sub_mul,Matrix.one_mul] using hbound

/-- A matrix whose leading rank-r space has residual no larger than
the true loading space cannot lose much of an invertible embedded signal.
The bound depends on the r-by-r signal inverse and applies to either mode. -/
theorem tipup_loadingSpace_error_le {d r : ℕ}
    (U V : Matrix (Fin d) (Fin r) ℝ) (K : Matrix (Fin r) (Fin r) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hU : Uᵀ*U = 1) (hV : Vᵀ*V = 1) (hK : IsUnit K.det)
    (hBest : ‖M-(V*Vᵀ)*M‖ ≤ ‖M-(U*Uᵀ)*M‖) :
    ‖U-(V*Vᵀ)*U‖ ≤ 2*‖M-U*K*Uᵀ‖*‖U‖*‖K⁻¹‖ := by
  let P := U*Uᵀ
  let Q := V*Vᵀ
  let S := U*K*Uᵀ
  have hPS : P*S = S := by
    simp only [P,S,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U,hU,Matrix.one_mul]
  have hPU : M-P*M = (M-S)-P*(M-S) := by
    rw [Matrix.mul_sub,hPS]
    abel
  have hM : ‖M-Q*M‖ ≤ ‖M-S‖ :=
    hBest.trans (by rw [hPU]; exact frobenius_orthogonalResidual_le U (M-S) hU)
  have hsub : S-Q*S = (M-Q*M)-((M-S)-Q*(M-S)) := by
    rw [Matrix.mul_sub]
    abel
  have hS : ‖S-Q*S‖ ≤ 2*‖M-S‖ := by
    rw [hsub]
    exact (norm_sub_le _ _).trans
      (by linarith only [hM,frobenius_orthogonalResidual_le V (M-S) hV])
  have hSU : S*U = U*K := by
    simp only [S,Matrix.mul_assoc]
    rw [hU,Matrix.mul_one]
  have he : (S-Q*S)*U*K⁻¹ = U-Q*U := by
    rw [Matrix.sub_mul,Matrix.mul_assoc Q S U,hSU,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv K hK,Matrix.mul_one]
  rw [← he]
  exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _)))
    (norm_nonneg _))

theorem observationNoiseCoord_cross_second (d t : ℕ) (p q : Fin (d+2) × Fin (d+2)) :
    (∫ ω : ObservationPath d, ω.2 t p*ω.2 t q ∂observationLaw d) = if p = q then 1 else 0 := by
  by_cases h : p = q
  · subst q
    simpa only [pow_two,ite_true] using observationNoiseCoord_square d t p
  · rw [((observationNoiseCoord_iIndep d t).indepFun h).integral_fun_mul_eq_mul_integral
      (observationNoiseCoord_hasLaw d t p).aemeasurable.aestronglyMeasurable
      (observationNoiseCoord_hasLaw d t q).aemeasurable.aestronglyMeasurable]
    simp only [observationNoiseCoord_mean,mul_zero,h,ite_false]

private theorem observationNoiseCoord_memLp_four (d t : ℕ) (p : Fin (d+2) × Fin (d+2)) :
    MemLp (fun ω : ObservationPath d => ω.2 t p) 4 (observationLaw d) :=
  (observationNoiseCoord_hasLaw d t p).memLp (memLp_id_gaussianReal' 4 (by norm_num))

local instance : ENNReal.HolderTriple 4 4 2 :=
  ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩

theorem tipupNoiseLagOne_entry_memLp (d t : ℕ) (i j : Fin (d+2)) :
    MemLp (fun ω : ObservationPath d =>
      (observationNoise d t ω*(observationNoise d (t+1) ω)ᵀ) i j) 2 (observationLaw d) := by
  change MemLp (fun ω : ObservationPath d => ∑ a : Fin (d+2), ω.2 t (i,a)*ω.2 (t+1) (j,a))
      2 (observationLaw d)
  exact memLp_finsetSum _ fun a _ =>
    (observationNoiseCoord_memLp_four d t (i,a)).fun_mul
      (observationNoiseCoord_memLp_four d (t+1) (j,a))

/-- For a single lag-one pair, each entry of the pure-noise matrix
product has second moment equal to the contracted dimension. -/
theorem tipupNoiseLagOne_entry_second (d t : ℕ) (i j : Fin (d+2)) :
    (∫ ω : ObservationPath d,
      ((observationNoise d t ω * (observationNoise d (t+1) ω)ᵀ) i j)^2 ∂observationLaw d) =
        (d+2 : ℕ) := by
  let D (a : Fin (d+2)) (ω : ObservationPath d) := ω.2 t (i,a)*ω.2 (t+1) (j,a)
  have hD (a : Fin (d+2)) : MemLp (D a) 2 (observationLaw d) :=
    (observationNoiseCoord_memLp_four d t (i,a)).fun_mul
      (observationNoiseCoord_memLp_four d (t+1) (j,a))
  have hInt (a b : Fin (d+2)) : Integrable (fun ω => D a ω*D b ω) (observationLaw d) :=
    ((hD a).fun_mul (hD b) : MemLp _ 1 (observationLaw d)).integrable le_rfl
  have hprod (a b : Fin (d+2)) :
      (∫ ω, D a ω*D b ω ∂observationLaw d) = if a = b then 1 else 0 := by
    let p (z : NoiseCoordinates d) := z (i,a)*z (i,b)
    let q (z : NoiseCoordinates d) := z (j,a)*z (j,b)
    have hp : Measurable p := (measurable_pi_apply _).mul (measurable_pi_apply _)
    have hq : Measurable q := (measurable_pi_apply _).mul (measurable_pi_apply _)
    have h := ((observationNoise_iIndep d).indepFun (show t ≠ t+1 by omega)).comp hp hq
    have hMeas (k : ℕ) : Measurable (fun ω : ObservationPath d => ω.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    have he := h.integral_fun_mul_eq_mul_integral
      (hp.comp (hMeas t)).aestronglyMeasurable (hq.comp (hMeas (t+1))).aestronglyMeasurable
    simp only [Function.comp_apply] at he
    have hD' (ω : ObservationPath d) : D a ω*D b ω = p (ω.2 t)*q (ω.2 (t+1)) := by
      dsimp only [D,p,q]
      ring
    rw [show (∫ ω, D a ω*D b ω ∂observationLaw d) =
      (∫ ω, p (ω.2 t)*q (ω.2 (t+1)) ∂observationLaw d) by simp only [hD'], he]
    change (∫ ω : ObservationPath d, ω.2 t (i,a)*ω.2 t (i,b) ∂observationLaw d) *
      (∫ ω : ObservationPath d, ω.2 (t+1) (j,a)*ω.2 (t+1) (j,b) ∂observationLaw d) = _
    rw [observationNoiseCoord_cross_second,observationNoiseCoord_cross_second]
    by_cases hd : a = b <;> simp [hd]
  change (∫ ω, (∑ a : Fin (d+2), D a ω)^2 ∂observationLaw d) = _
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hInt a b)]
  simp_rw [integral_finsetSum _ (fun b _ => hInt _ b), hprod]
  simp

/-- Even when consecutive lagged products share one noise matrix, their
entries are orthogonal in L² because the last innovation has mean zero. -/
theorem tipupNoiseLagOne_entry_orthogonal (d : ℕ) {s t : ℕ} (hst : s < t) (i j : Fin (d+2)) :
    (∫ ω : ObservationPath d,
      (observationNoise d s ω*(observationNoise d (s+1) ω)ᵀ) i j *
      (observationNoise d t ω*(observationNoise d (t+1) ω)ᵀ) i j ∂observationLaw d) = 0 := by
  let U (ω : ObservationPath d) := (observationNoise d s ω*(observationNoise d (s+1) ω)ᵀ) i j
  let D (a : Fin (d+2)) (ω : ObservationPath d) := ω.2 t (i,a)*ω.2 (t+1) (j,a)
  have hInt (a : Fin (d+2)) : Integrable (fun ω => U ω*D a ω) (observationLaw d) := by
    have hd : MemLp (D a) 2 (observationLaw d) :=
      (observationNoiseCoord_memLp_four d t (i,a)).fun_mul
        (observationNoiseCoord_memLp_four d (t+1) (j,a))
    exact (((tipupNoiseLagOne_entry_memLp d s i j).fun_mul hd) :
      MemLp _ 1 (observationLaw d)).integrable le_rfl
  let A := Finset.range (t+1)
  let B : Finset ℕ := {t+1}
  let is : A := ⟨s,Finset.mem_range.mpr (by omega)⟩
  let inext : A := ⟨s+1,Finset.mem_range.mpr (by omega)⟩
  let it : A := ⟨t,Finset.mem_range.mpr (by omega)⟩
  let iu : B := ⟨t+1,by simp [B]⟩
  have hab : Disjoint A B := by simp [A,B]
  have hm (k : ℕ) : Measurable (fun ω : ObservationPath d => ω.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hind := iIndepFun.indepFun_finset A B hab (observationNoise_iIndep d) hm
  have hz (a : Fin (d+2)) :
      (∫ ω, U ω*D a ω ∂observationLaw d) = 0 := by
    let p (x : A → NoiseCoordinates d) :=
      (∑ b : Fin (d+2), x is (i,b)*x inext (j,b)) * x it (i,a)
    let q (x : B → NoiseCoordinates d) := x iu (j,a)
    have hCoord (k : A) (v : Fin (d+2) × Fin (d+2)) :
        Measurable (fun x : A → NoiseCoordinates d => x k v) :=
      (measurable_pi_apply v).comp (measurable_pi_apply k)
    have hSum : Measurable (fun x : A → NoiseCoordinates d =>
        ∑ b : Fin (d+2), x is (i,b)*x inext (j,b)) :=
      Finset.measurable_sum Finset.univ fun b _ =>
        measurable_mul.comp ((hCoord is (i,b)).prodMk (hCoord inext (j,b)))
    have hp : Measurable p := measurable_mul.comp (hSum.prodMk (hCoord it (i,a)))
    have hq : Measurable q := (measurable_pi_apply (j,a)).comp (measurable_pi_apply iu)
    let Z (ω : ObservationPath d) (k : A) := ω.2 k
    let W (ω : ObservationPath d) (k : B) := ω.2 k
    have he := (hind.comp hp hq).integral_fun_mul_eq_mul_integral
      (hp.comp (show Measurable Z from measurable_pi_iff.mpr fun k => hm k)).aestronglyMeasurable
      (hq.comp (show Measurable W from measurable_pi_iff.mpr fun k => hm k)).aestronglyMeasurable
    change (∫ ω, p (Z ω)*q (W ω) ∂observationLaw d) =
      (∫ ω, p (Z ω) ∂observationLaw d)*(∫ ω, q (W ω) ∂observationLaw d) at he
    have hterm : (fun ω => U ω*D a ω) = fun ω => p (Z ω)*q (W ω) := by
      funext ω
      change (∑ b : Fin (d+2), ω.2 s (i,b)*ω.2 (s+1) (j,b)) *
        (ω.2 t (i,a)*ω.2 (t+1) (j,a)) =
        ((∑ b : Fin (d+2), ω.2 s (i,b)*ω.2 (s+1) (j,b))*ω.2 t (i,a))*ω.2 (t+1) (j,a)
      rw [mul_assoc]
    rw [hterm,he,show (∫ ω, q (W ω) ∂observationLaw d) = 0 from
      observationNoiseCoord_mean d (t+1) (j,a),mul_zero]
  change (∫ ω, U ω*(∑ a : Fin (d+2), D a ω) ∂observationLaw d) = 0
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => hInt a)]
  simp [hz]

/-- The exact per-entry second moment of the pure observation-noise sum.
Normalizing this by the number of pairs and by the signal gives its rate. -/
theorem tipupNoiseLagOne_sum_entry_second (d n : ℕ) (i j : Fin (d+2)) :
    (∫ ω : ObservationPath d, (∑ t : Fin n,
      (observationNoise d (t.val+1) ω*(observationNoise d (t.val+2) ω)ᵀ) i j)^2
      ∂observationLaw d) = (n : ℝ)*(d+2 : ℕ) := by
  let D (t : Fin n) (ω : ObservationPath d) :=
    (observationNoise d (t.val+1) ω*(observationNoise d (t.val+2) ω)ᵀ) i j
  have hm (t : Fin n) : MemLp (D t) 2 (observationLaw d) :=
    tipupNoiseLagOne_entry_memLp d (t.val+1) i j
  have hi (s t : Fin n) : Integrable (fun ω => D s ω*D t ω) (observationLaw d) :=
    (((hm s).fun_mul (hm t)) : MemLp _ 1 (observationLaw d)).integrable le_rfl
  have ho (s t : Fin n) (hne : s ≠ t) : (∫ ω, D s ω*D t ω ∂observationLaw d) = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact tipupNoiseLagOne_entry_orthogonal d (by exact Nat.add_lt_add_right h 1) i j
    · simp_rw [mul_comm (D s _)]
      exact tipupNoiseLagOne_entry_orthogonal d (by exact Nat.add_lt_add_right h 1) i j
  change (∫ ω, (∑ t : Fin n, D t ω)^2 ∂observationLaw d) = _
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun t _ => hi s t)]
  simp_rw [integral_finsetSum _ (fun t _ => hi _ t)]
  calc
    _ = ∑ _s : Fin n, ((d+2 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun t _ h => ho s t h.symm)]
      simpa only [D,pow_two] using tipupNoiseLagOne_entry_second d (s.val+1) i j
    _ = _ := by simp [mul_add]

/-- Pure-noise lag-one TIPUP has squared Frobenius mean equal to the
cube of the observation dimension divided by the number of pairs. -/
theorem tipupNoiseLagOneCrossMoment_frobenius_second (d T : ℕ) (hT : 1 < T) :
    (∫ ω : ObservationPath d,
      ‖tipupLagOneCrossMoment (fun t => observationNoise d t ω)
        (fun t => observationNoise d t ω) T‖^2 ∂observationLaw d) =
      (((d+2 : ℕ) : ℝ)^3) / ((T-1 : ℕ) : ℝ) := by
  let N (t : ℕ) (ω : ObservationPath d) := observationNoise d t ω
  let W (ω : ObservationPath d) := tipupLagOneCrossMoment (fun t => N t ω) (fun t => N t ω) T
  let n := T-1
  let X (t : ℕ) (ω : ObservationPath d) (i j : Fin (d+2)) :=
    (N (t+1) ω*(N (t+2) ω)ᵀ) i j
  have he (ω : ObservationPath d) (i j : Fin (d+2)) :
      W ω i j = (n : ℝ)⁻¹ * ∑ t : Fin n, X t.val ω i j := by
    simp only [W,n,tipupLagOneCrossMoment,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
    rw [Fin.sum_univ_eq_sum_range (fun t => X t ω i j)]
  have hi (i j : Fin (d+2)) : Integrable (fun ω => (W ω i j)^2) (observationLaw d) := by
    have hm : MemLp (fun ω : ObservationPath d => ∑ t : Fin n, X t.val ω i j)
        2 (observationLaw d) := memLp_finsetSum _ fun t _ => tipupNoiseLagOne_entry_memLp d (t.val+1) i j
    have hm' : MemLp (fun ω => W ω i j) 2 (observationLaw d) := by
      simpa only [he] using hm.const_mul ((n : ℝ)⁻¹)
    simpa only [pow_two] using ((hm'.fun_mul hm') : MemLp _ 1 _).integrable le_rfl
  have hm (i j : Fin (d+2)) :
      (∫ ω, (W ω i j)^2 ∂observationLaw d) = ((d+2 : ℕ) : ℝ)/(n : ℝ) := by
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by dsimp [n]; omega)
    simp only [he,mul_pow,integral_const_mul]
    rw [tipupNoiseLagOne_sum_entry_second d n i j]
    field_simp [hn]
  change (∫ ω, ‖W ω‖^2 ∂observationLaw d) = _
  simp_rw [← matrixFrobenius_eq_norm, matrixFrobenius_sq, matrixEntrySquareSum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), hm]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,n]
  ring

/-- At the chosen signal strength λ=T+2, the normalized pure-noise
term in row TIPUP has squared Frobenius mean 1/((T-1)(T+2)). -/
theorem gaussianTIPUP_rowPureNoise_frobenius_second (T : ℕ) (hT : 1 < T) :
    (∫ ω : ObservationPath T,
      ‖tipupLagOneCrossMoment (normalizedTIPUPNoise false T ω)
        (normalizedTIPUPNoise false T ω) T‖^2 ∂observationLaw T) =
      1 / ((((T-1 : ℕ) : ℝ))*((T+2 : ℕ) : ℝ)) := by
  let d : ℝ := ((T+2 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hn : (((T-1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (show T-1 ≠ 0 by omega)
  change (∫ ω : ObservationPath T,
    ‖tipupLagOneCrossMoment (fun t => d⁻¹ • observationNoise T t ω)
      (fun t => d⁻¹ • observationNoise T t ω) T‖^2 ∂observationLaw T) =
      1 / (((T-1 : ℕ) : ℝ)*d)
  simp_rw [tipupLagOneCrossMoment_smul,norm_smul,mul_pow]
  rw [integral_const_mul,tipupNoiseLagOneCrossMoment_frobenius_second T T hT]
  change ‖d⁻¹*d⁻¹‖^2 * (d^3/((T-1 : ℕ) : ℝ)) = 1/(((T-1 : ℕ) : ℝ)*d)
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hd.le)
    (inv_nonneg.mpr hd.le))]
  field_simp [hd.ne',hn]

private def transposeNoiseCoordinates (d : ℕ) : NoiseCoordinates d ≃ᵐ NoiseCoordinates d :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (d+2) × Fin (d+2) => ℝ) (Equiv.prodComm _ _)

private def transposeObservationNoise (d : ℕ) : ObservationPath d ≃ᵐ ObservationPath d :=
  (MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.piCongrRight fun _ : ℕ => transposeNoiseCoordinates d)

/-- Transposing every noise matrix preserves the observation law and fixes the factor path. -/
theorem transposeObservationNoise_measurePreserving (d : ℕ) :
    MeasurePreserving (transposeObservationNoise d) (observationLaw d) (observationLaw d) := by
  have hTranspose : MeasurePreserving (transposeNoiseCoordinates d) (noiseMatrixLaw d)
      (noiseMatrixLaw d) :=
    measurePreserving_piCongrLeft (fun _ : Fin (d+2) × Fin (d+2) => gaussianReal 0 1)
      (Equiv.prodComm _ _)
  have hPath : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : ℕ =>
      transposeNoiseCoordinates d) (noisePathLaw d) (noisePathLaw d) := by
    refine ⟨(MeasurableEquiv.piCongrRight fun _ : ℕ => transposeNoiseCoordinates d).measurable, ?_⟩
    change (Measure.infinitePi fun _ : ℕ => noiseMatrixLaw d).map
      (fun (x : NoisePath d) (t : ℕ) => transposeNoiseCoordinates d (x t)) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => hTranspose.measurable)]
    simp_rw [hTranspose.map_eq]
    rfl
  exact (MeasurePreserving.id gaussianSeedLaw).prod hPath

private theorem observationNoise_transpose (d t : ℕ) (ω : ObservationPath d) :
    observationNoise d t (transposeObservationNoise d ω) = (observationNoise d t ω)ᵀ := by
  ext i j
  rfl

/-- The exact pure-noise second moment holds for the two mode orientations. -/
theorem gaussianTIPUP_pureNoise_frobenius_second (columns : Bool) (T : ℕ) (hT : 1 < T) :
    (∫ ω : ObservationPath T,
      ‖tipupLagOneCrossMoment (normalizedTIPUPNoise columns T ω)
        (normalizedTIPUPNoise columns T ω) T‖^2 ∂observationLaw T) =
      1 / (((T-1 : ℕ) : ℝ)*((T+2 : ℕ) : ℝ)) := by
  cases columns
  · exact gaussianTIPUP_rowPureNoise_frobenius_second T hT
  · let Q (ω : ObservationPath T) : ℝ := ‖tipupLagOneCrossMoment (normalizedTIPUPNoise false T ω)
        (normalizedTIPUPNoise false T ω) T‖^2
    have h (ω : ObservationPath T) (t : ℕ) :
        normalizedTIPUPNoise false T (transposeObservationNoise T ω) t =
          normalizedTIPUPNoise true T ω t := by
      simp only [normalizedTIPUPNoise, Bool.false_eq_true, ite_false, ite_true,
        observationNoise_transpose]
    change (∫ ω, Q (transposeObservationNoise T ω) ∂observationLaw T) = _
    rw [(transposeObservationNoise_measurePreserving T).integral_comp' Q]
    exact gaussianTIPUP_rowPureNoise_frobenius_second T hT

private theorem observationNoiseCoord_time_cross (d s t : ℕ)
    (p q : Fin (d+2) × Fin (d+2)) :
    (∫ ω : ObservationPath d, ω.2 s p*ω.2 t q ∂observationLaw d) =
      if s = t ∧ p = q then 1 else 0 := by
  by_cases h : s = t
  · subst t
    simpa only [true_and] using observationNoiseCoord_cross_second d s p q
  · have hind := ((observationNoise_iIndep d).indepFun h).comp
      (measurable_pi_apply p) (measurable_pi_apply q)
    have he := hind.integral_fun_mul_eq_mul_integral
      (observationNoiseCoord_hasLaw d s p).aemeasurable.aestronglyMeasurable
      (observationNoiseCoord_hasLaw d t q).aemeasurable.aestronglyMeasurable
    simp only [Function.comp_apply] at he
    rw [he]
    simp only [observationNoiseCoord_mean, mul_zero, h, false_and, ite_false]

private def tipupNoiseCoordinate (columns : Bool) {d : ℕ} (i j : Fin (d+2)) :
    Fin (d+2) × Fin (d+2) :=
  if columns then (j,i) else (i,j)

private theorem tipupNoiseCoordinate_column_injective (columns : Bool) {d : ℕ}
    (j : Fin (d+2)) : Function.Injective (tipupNoiseCoordinate columns j) := by
  cases columns
  · exact fun _ _ h => congrArg Prod.snd h
  · exact fun _ _ h => congrArg Prod.fst h

/-- The unnormalized mixed sum after removing the deterministic loading on the factor side. -/
private def tipupMixedBlock (columns : Bool) (d n factorShift noiseShift : ℕ)
    (ω : ObservationPath d) : Matrix (Fin 2) (Fin (d+2)) ℝ :=
  Matrix.of fun i j => ∑ ta : Fin n × Fin 2,
    gaussianFactor (ta.1.val+factorShift) (tipupFactorCoordinate columns i ta.2) ω.1 *
      ω.2 (ta.1.val+noiseShift) (tipupNoiseCoordinate columns j (loadingIndex d ta.2))

private theorem tipupMixedBlock_entry_moment (columns : Bool) (d n factorShift noiseShift : ℕ)
    (i : Fin 2) (j : Fin (d+2)) :
    Integrable (fun ω => (tipupMixedBlock columns d n factorShift noiseShift ω i j)^2)
      (observationLaw d) ∧
    (∫ ω, (tipupMixedBlock columns d n factorShift noiseShift ω i j)^2 ∂observationLaw d) =
      (n : ℝ)* ∑ a : Fin 2, stationaryVariance (tipupFactorCoordinate columns i a) := by
  let F (a : Fin n × Fin 2) := gaussianFactor (a.1.val+factorShift)
    (tipupFactorCoordinate columns i a.2)
  let p (a : Fin n × Fin 2) := tipupNoiseCoordinate columns j (loadingIndex d a.2)
  let k (a : Fin n × Fin 2) := a.1.val+noiseShift
  let D (a : Fin n × Fin 2) (ω : ObservationPath d) := F a ω.1 * ω.2 (k a) (p a)
  have hf : HasLaw (Prod.fst : ObservationPath d → GaussianSeedPath) gaussianSeedLaw
      (observationLaw d) := ⟨measurable_fst.aemeasurable, observationLaw_map_fst d⟩
  have hD (a : Fin n × Fin 2) : MemLp (D a) 2 (observationLaw d) :=
    (hf.memLp_comp ((gaussianFactor_hasLaw _ _).memLp
      (memLp_id_gaussianReal' 4 (by norm_num)))).fun_mul (observationNoiseCoord_memLp_four d _ _)
  have hprod (a b : Fin n × Fin 2) : Integrable (fun ω => D a ω * D b ω) (observationLaw d) :=
    (((hD a).fun_mul (hD b)) : MemLp _ 1 _).integrable le_rfl
  have hMoment (a b : Fin n × Fin 2) :
      (∫ ω, D a ω*D b ω ∂observationLaw d) =
        if a = b then stationaryVariance (tipupFactorCoordinate columns i a.2) else 0 := by
    let H (x : GaussianSeedPath) := F a x*F b x
    let G (x : NoisePath d) := x (k a) (p a)*x (k b) (p b)
    have hsplit : (fun ω => D a ω*D b ω) =
        (fun ω : ObservationPath d => H ω.1 * G ω.2) := by
      funext ω
      dsimp only [D,H,G]
      ring
    have hEval (c : Fin n × Fin 2) : Measurable (fun x : NoisePath d => x (k c) (p c)) :=
      (measurable_pi_apply (p c)).comp (measurable_pi_apply (k c))
    have hG : Measurable G := measurable_mul.comp ((hEval a).prodMk (hEval b))
    have hH : Measurable H := (gaussianFactor_measurable _ _).mul (gaussianFactor_measurable _ _)
    have he := ((factorNoise_independent d).comp hH hG).integral_fun_mul_eq_mul_integral
      (hH.comp measurable_fst).aestronglyMeasurable (hG.comp measurable_snd).aestronglyMeasurable
    simp only [Function.comp_apply] at he
    rw [hsplit,he,show (∫ ω : ObservationPath d, G ω.2 ∂observationLaw d) = _ from
      observationNoiseCoord_time_cross d (k a) (k b) (p a) (p b)]
    have heq : (k a = k b ∧ p a = p b) ↔ a = b := by
      constructor
      · intro h
        exact Prod.ext (Fin.ext (Nat.add_right_cancel h.1))
          (loadingIndex_injective d (tipupNoiseCoordinate_column_injective columns j h.2))
      · rintro rfl
        exact ⟨rfl,rfl⟩
    simp only [heq]
    by_cases h : a = b
    · subst b
      simp only [ite_true, mul_one]
      change (∫ ω, (H ∘ Prod.fst) ω ∂observationLaw d) = _
      rw [hf.integral_comp hH.aestronglyMeasurable]
      exact (gaussianFactor_second _ _ _).trans (by simp [stationarySecondMoment])
    · simp [h]
  change Integrable (fun ω => (∑ a, D a ω)^2) (observationLaw d) ∧
    (∫ ω, (∑ a, D a ω)^2 ∂observationLaw d) = _
  refine ⟨?_, ?_⟩
  · have hSum : MemLp (fun ω => ∑ a, D a ω) 2 (observationLaw d) :=
      memLp_finsetSum _ fun a _ => hD a
    simpa only [pow_two] using ((hSum.fun_mul hSum) : MemLp _ 1 _).integrable le_rfl
  · simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hprod a b)]
    simp_rw [integral_finsetSum _ (fun b _ => hprod _ b), hMoment]
    simp [Fintype.sum_prod_type]

private theorem tipupMixedBlock_frobenius_second (columns : Bool) (d n factorShift noiseShift : ℕ) :
    (∫ ω : ObservationPath d, ‖tipupMixedBlock columns d n factorShift noiseShift ω‖^2
      ∂observationLaw d) =
      ((d+2 : ℕ) : ℝ)*(n : ℝ)*(∑ i : Fin 4, stationaryVariance i) := by
  let V := fun (i : Fin 2) (a : Fin 2) => stationaryVariance (tipupFactorCoordinate columns i a)
  have hSum : ∑ i : Fin 2, ∑ a : Fin 2, V i a = ∑ i : Fin 4, stationaryVariance i := by
    cases columns <;> simp [V, Fin.sum_univ_succ, tipupFactorCoordinate] <;> ring
  simp_rw [← matrixFrobenius_eq_norm, matrixFrobenius_sq, matrixEntrySquareSum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (tipupMixedBlock_entry_moment columns d n factorShift noiseShift i j).1)]
  simp_rw [integral_finsetSum _ (fun j _ =>
    (tipupMixedBlock_entry_moment columns d n factorShift noiseShift _ j).1),
    (tipupMixedBlock_entry_moment columns d n factorShift noiseShift _ _).2]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,
    ← Finset.mul_sum]
  rw [show (∑ i : Fin 2, ∑ a : Fin 2, stationaryVariance (tipupFactorCoordinate columns i a)) =
      ∑ i : Fin 4, stationaryVariance i from hSum]

private def tipupNoiseMode (columns : Bool) (d t : ℕ) (ω : ObservationPath d) :
    Matrix (Fin (d+2)) (Fin (d+2)) ℝ :=
  if columns then (observationNoise d t ω)ᵀ else observationNoise d t ω

private theorem tipupNoiseMode_apply (columns : Bool) (d t : ℕ) (ω : ObservationPath d)
    (i j : Fin (d+2)) : tipupNoiseMode columns d t ω i j = ω.2 t (tipupNoiseCoordinate columns i j) := by
  cases columns <;> rfl

private theorem tipupMixedBlock_eq_sum (columns : Bool) (d n factorShift noiseShift : ℕ)
    (ω : ObservationPath d) :
    tipupMixedBlock columns d n factorShift noiseShift ω = ∑ t ∈ Finset.range n,
      tipupFactorMode columns (fun i => gaussianFactor (t+factorShift) i ω.1) *
        ((coordinateLoading d)ᵀ * (tipupNoiseMode columns d (t+noiseShift) ω)ᵀ) := by
  have h (t : ℕ) (a : Fin 2) (j : Fin (d+2)) :
      ((coordinateLoading d)ᵀ * (tipupNoiseMode columns d (t+noiseShift) ω)ᵀ) a j =
        ω.2 (t+noiseShift) (tipupNoiseCoordinate columns j (loadingIndex d a)) := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, coordinateLoading_eq, ite_mul, tipupNoiseMode_apply]
  ext i j
  simp only [tipupMixedBlock, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.mul_apply,
    tipupFactorMode_apply, h]
  exact Fin.sum_univ_eq_sum_range (fun t => ∑ a : Fin 2,
    gaussianFactor (t+factorShift) (tipupFactorCoordinate columns i a) ω.1 *
      ω.2 (t+noiseShift) (tipupNoiseCoordinate columns j (loadingIndex d a))) n

theorem frobenius_sq_mul_orthonormal {d r e : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (W : Matrix (Fin r) (Fin e) ℝ) (hU : Uᵀ*U = 1) :
    ‖U*W‖^2 = ‖W‖^2 := by
  simp_rw [← matrixFrobenius_eq_norm, ← trace_transpose_mul_eq_energy]
  rw [Matrix.transpose_mul, Matrix.mul_assoc Wᵀ, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

/-- Both mixed terms have the same exact squared Frobenius mean. Independence applies to the
whole latent path and the whole noise path, even though the time pairs overlap. -/
theorem gaussianTIPUP_mixed_frobenius_second (columns : Bool) (T : ℕ) (hT : 1 < T)
    (factorFirst : Bool) :
    (∫ ω : ObservationPath T,
      let S (t : ℕ) := coordinateLoading T *
        tipupFactorMode columns (fun i => gaussianFactor t i ω.1) * (coordinateLoading T)ᵀ
      let N := normalizedTIPUPNoise columns T ω
      ‖if factorFirst then tipupLagOneCrossMoment S N T
        else tipupLagOneCrossMoment N S T‖^2 ∂observationLaw T) =
      (∑ i : Fin 4, stationaryVariance i) / (((T-1 : ℕ) : ℝ)*((T+2 : ℕ) : ℝ)) := by
  let U := coordinateLoading T
  let F (ω : ObservationPath T) (t : ℕ) :=
    tipupFactorMode columns (fun i => gaussianFactor t i ω.1)
  let S (ω : ObservationPath T) (t : ℕ) := U*F ω t*Uᵀ
  let E (ω : ObservationPath T) (t : ℕ) := tipupNoiseMode columns T t ω
  let d : ℝ := ((T+2 : ℕ) : ℝ)
  let n := T-1
  let N (ω : ObservationPath T) (t : ℕ) := d⁻¹ • E ω t
  have hd : 0 < d := by dsimp only [d]; positivity
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by dsimp [n]; omega)
  have he (ω : ObservationPath T) (factorShift noiseShift : ℕ) :
      (∑ t ∈ Finset.range n, S ω (t+factorShift) * (N ω (t+noiseShift))ᵀ) =
        d⁻¹ • (U * tipupMixedBlock columns T n factorShift noiseShift ω) := by
    rw [tipupMixedBlock_eq_sum]
    simp only [S, N, E, F, U, Matrix.mul_sum, Finset.smul_sum, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.mul_assoc]
  have hOne (factorShift noiseShift : ℕ) :
      (∫ ω : ObservationPath T,
        ‖((n : ℝ)⁻¹*d⁻¹) • (U * tipupMixedBlock columns T n factorShift noiseShift ω)‖^2
          ∂observationLaw T) = (∑ i : Fin 4, stationaryVariance i) / ((n : ℝ)*d) := by
    simp_rw [norm_smul, mul_pow, frobenius_sq_mul_orthonormal U _ (coordinateLoading_orthonormal T)]
    rw [integral_const_mul, tipupMixedBlock_frobenius_second]
    simp only [Real.norm_eq_abs, sq_abs]
    change ((n : ℝ)⁻¹*d⁻¹)^2 * (d*(n : ℝ)*_) = _
    field_simp [hd.ne',hn]
  change (∫ ω : ObservationPath T,
    ‖if factorFirst then tipupLagOneCrossMoment (S ω) (N ω) T
      else tipupLagOneCrossMoment (N ω) (S ω) T‖^2 ∂observationLaw T) = _
  cases factorFirst
  · simp only [Bool.false_eq_true, ite_false]
    have h (ω : ObservationPath T) : (tipupLagOneCrossMoment (N ω) (S ω) T)ᵀ =
        ((n : ℝ)⁻¹*d⁻¹) • (U * tipupMixedBlock columns T n 2 1 ω) := by
      simp only [tipupLagOneCrossMoment, Matrix.transpose_smul, Matrix.transpose_sum,
        Matrix.transpose_mul, Matrix.transpose_transpose]
      change (n : ℝ)⁻¹ • (∑ t ∈ Finset.range n, S ω (t+2) * (N ω (t+1))ᵀ) = _
      rw [he ω 2 1, smul_smul]
    simp_rw [← Matrix.frobenius_norm_transpose (tipupLagOneCrossMoment (N _) (S _) T),h]
    exact hOne 2 1
  · simp only [ite_true,tipupLagOneCrossMoment]
    change (∫ ω : ObservationPath T, ‖(n : ℝ)⁻¹ •
      (∑ t ∈ Finset.range n, S ω (t+1) * (N ω (t+2))ᵀ)‖^2 ∂observationLaw T) = _
    simp_rw [he _ 1 2, smul_smul]
    exact hOne 1 2

theorem tipupTerm_scaledTail {T : ℕ} (hT : 1 < T)
    (Z : ObservationPath T → ℝ) {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hMoment : (∫ ω, (Z ω)^2 ∂observationLaw T) =
      C / (((T-1 : ℕ) : ℝ)*((T+2 : ℕ) : ℝ))) :
    (observationLaw T).real {ω | a < |(T : ℝ)*Z ω|} ≤ C/a^2 := by
  have hT₀ : 1 ≤ T := by omega
  have hT₂ : (2 : ℝ) ≤ T := by exact_mod_cast (show 2 ≤ T by omega)
  have hp : 0 < (((T-1 : ℕ) : ℝ)*((T+2 : ℕ) : ℝ)) := by
    exact mul_pos (Nat.cast_pos.mpr (show 0 < T-1 by omega)) (by positivity)
  have hi : Integrable (fun ω => (Z ω)^2) (observationLaw T) := by
    by_contra hi
    rw [integral_undef hi] at hMoment
    exact (div_pos hC hp).ne' hMoment.symm
  refine square_moment_abs_tail _ _ ha ?_ ?_
  · simpa only [mul_pow] using hi.const_mul ((T : ℝ)^2)
  · simp only [mul_pow, integral_const_mul, hMoment]
    rw [← mul_div_assoc, div_le_iff₀ hp, Nat.cast_sub hT₀]
    push_cast
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hT₂)]

/-- The disturbance of the actual lag-one TIPUP matrix is O_P(1/T) in
Frobenius norm around the embedded random rank-two signal, in either mode. -/
theorem gaussianTIPUP_remainder_boundedInProbability (columns : Bool) :
    BoundedInProbability observationLaw (fun T ω =>
      let U := coordinateLoading T
      let F (t : ℕ) := tipupFactorMode columns (fun i => gaussianFactor t i ω.1)
      let X := observedTIPUPMode columns T ω
      (T : ℝ) * ‖((((T+2 : ℕ) : ℝ)⁻¹)^2) • tipupLagOneCrossMoment X X T -
        U*tipupLagOneCrossMoment F F T*Uᵀ‖) := by
  let C := ∑ i : Fin 4, stationaryVariance i
  have hC : 0 < C := Finset.sum_pos (fun i _ => stationaryVariance_pos i) (by simp)
  intro δ hδ
  let a := 1+(C+C+1)/δ
  have ha : 0 < a := by positivity
  refine ⟨3*a, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with T hT
  have ht : 1 < T := by omega
  let S (ω : ObservationPath T) (t : ℕ) := coordinateLoading T *
    tipupFactorMode columns (fun i => gaussianFactor t i ω.1)*(coordinateLoading T)ᵀ
  let N := normalizedTIPUPNoise columns T
  let Y (ω : ObservationPath T) := tipupLagOneCrossMoment (S ω) (N ω) T
  let Z (ω : ObservationPath T) := tipupLagOneCrossMoment (N ω) (S ω) T
  let W (ω : ObservationPath T) := tipupLagOneCrossMoment (N ω) (N ω) T
  let A := {ω : ObservationPath T | a < |(T : ℝ)*‖Y ω‖|}
  let B := {ω : ObservationPath T | a < |(T : ℝ)*‖Z ω‖|}
  let D := {ω : ObservationPath T | a < |(T : ℝ)*‖W ω‖|}
  have hA : (observationLaw T).real A ≤ C/a^2 := tipupTerm_scaledTail ht (fun ω => ‖Y ω‖) hC ha
    (gaussianTIPUP_mixed_frobenius_second columns T ht true)
  have hB : (observationLaw T).real B ≤ C/a^2 := tipupTerm_scaledTail ht (fun ω => ‖Z ω‖) hC ha
    (gaussianTIPUP_mixed_frobenius_second columns T ht false)
  have hD : (observationLaw T).real D ≤ 1/a^2 := tipupTerm_scaledTail ht (fun ω => ‖W ω‖)
    one_pos ha (gaussianTIPUP_pureNoise_frobenius_second columns T ht)
  calc
    _ ≤ (observationLaw T).real ((A ∪ B) ∪ D) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rw [gaussianTIPUP_observed_sample_decomposition columns T ω] at hω
      change 3*a < |(T : ℝ)*‖_ + Y ω + Z ω + W ω - _‖| at hω
      rw [show ∀ (K P Q R : Matrix (Fin (T+2)) (Fin (T+2)) ℝ),
        K+P+Q+R-K = P+Q+R by intros; abel, abs_of_nonneg (by positivity)] at hω
      have hTri : ‖Y ω+Z ω+W ω‖ ≤ ‖Y ω‖+‖Z ω‖+‖W ω‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      by_contra! h
      simp only [Set.mem_union, not_or, A, B, D, Set.mem_ofPred_eq, not_lt,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))] at h
      nlinarith only [mul_le_mul_of_nonneg_left hTri (Nat.cast_nonneg T),hω,h.1.1,h.1.2,h.2]
    _ ≤ (C+C+1)/a^2 := by
      calc
        _ ≤ (observationLaw T).real A + (observationLaw T).real B +
            (observationLaw T).real D :=
          (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
        _ ≤ C/a^2 + C/a^2 + 1/a^2 := add_le_add (add_le_add hA hB) hD
        _ = _ := by ring
    _ ≤ δ := by
      apply (div_le_iff₀ (sq_pos_of_pos ha)).2
      have ha' : 1 ≤ a := le_add_of_nonneg_right (div_nonneg (by positivity) hδ.le)
      have hδa : C+C+1 ≤ δ*a := by dsimp only [a]; field_simp; nlinarith
      exact hδa.trans (mul_le_mul_of_nonneg_left (by nlinarith only [ha', sq_nonneg (a-1)]) hδ.le)

end

end PoetFormal.DynamicMatrixFactor
