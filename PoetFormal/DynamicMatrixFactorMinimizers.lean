import PoetFormal.DynamicMatrixFactorObservationBridge
import PoetFormal.FrobeniusEnergy

/-! Stability and identification of global minimizers of the original
weighted projection criteria. Frobenius norms are used in this module. -/

open Filter
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

private theorem weightedTrace_abs_le {m n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    |(A*C*Aᵀ).trace| ≤ ‖C‖ * ‖A‖^2 := by
  rw [Matrix.trace_mul_comm (A*C) Aᵀ, ← Matrix.mul_assoc]
  have h := frobenius_inner_bound (Aᵀ*A)ᵀ C
  simp only [Matrix.transpose_transpose, matrixFrobenius_eq_norm, Matrix.frobenius_norm_transpose] at h
  refine h.trans ?_
  have hA := Matrix.frobenius_norm_mul Aᵀ A
  rw [Matrix.frobenius_norm_transpose] at hA
  simpa only [pow_two, mul_comm ‖C‖] using mul_le_mul_of_nonneg_right hA (norm_nonneg C)

private theorem gaussianMomentMetric_eq_diagonal :
    gaussianGammaZero⁻¹ = Matrix.diagonal (fun j => (stationaryVariance j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [gaussianGammaZero, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [mul_inv_cancel₀ (stationaryVariance_pos i).ne']
  · simp [Matrix.diagonal, h]

private theorem weightedTrace_population_lower {m : ℕ} (A : Matrix (Fin m) (Fin 4) ℝ) :
    (1/16 : ℝ) * ‖A‖^2 ≤ (A*gaussianGammaZero⁻¹*Aᵀ).trace := by
  have hv (j : Fin 4) : (1/16 : ℝ) ≤ (stationaryVariance j)⁻¹ := by
    fin_cases j <;> norm_num [stationaryVariance, innovationVariance, autoregression]
  have htrace : (A*gaussianGammaZero⁻¹*Aᵀ).trace =
      ∑ i, ∑ j, (stationaryVariance j)⁻¹ * (A i j)^2 := by
    rw [gaussianMomentMetric_eq_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [htrace, ← matrixFrobenius_eq_norm, matrixFrobenius_sq, matrixEntrySquareSum]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hv j) (sq_nonneg (A i j))

/-- Coercivity near the actual Gaussian moment metric. No minimizer
selection or local optimality assumption is used. -/
theorem projectionMetric_coercive {m : ℕ} (C : Matrix (Fin 4) (Fin 4) ℝ)
    (hC : ‖C - gaussianGammaZero⁻¹‖ ≤ (1/32 : ℝ)) (A : Matrix (Fin m) (Fin 4) ℝ) :
    (1/32 : ℝ) * ‖A‖^2 ≤ (A*C*Aᵀ).trace := by
  have hsplit : (A*C*Aᵀ).trace =
      (A*gaussianGammaZero⁻¹*Aᵀ).trace + (A*(C-gaussianGammaZero⁻¹)*Aᵀ).trace := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    ring
  have hdiff := (weightedTrace_abs_le (C-gaussianGammaZero⁻¹) A).trans
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  rw [hsplit]
  linarith only [weightedTrace_population_lower A, (abs_le.mp hdiff).1]

/-- Every point with loss at most that of the benchmark transition obeys
this bound, in the original weighted objective. -/
theorem sampleProjectionLoss_sublevel_bound
    (G Y C B B₀ : Matrix (Fin 4) (Fin 4) ℝ) (hG : IsUnit G.det)
    (hC : ‖C - gaussianGammaZero⁻¹‖ ≤ (1/32 : ℝ))
    (hmin : sampleProjectionLoss G Y C B ≤ sampleProjectionLoss G Y C B₀) :
    ‖B-B₀‖ ≤ ‖G⁻¹‖ * (1+Real.sqrt (32*‖C‖)) * ‖B₀*G-Y‖ := by
  let A := B*G-Y
  let A₀ := B₀*G-Y
  change (A*C*Aᵀ).trace ≤ (A₀*C*A₀ᵀ).trace at hmin
  have hlow := (projectionMetric_coercive C hC A).trans hmin
  have hhigh := (le_abs_self (A₀*C*A₀ᵀ).trace).trans (weightedTrace_abs_le C A₀)
  have hs : ‖A‖^2 ≤ (32*‖C‖) * ‖A₀‖^2 := by linarith only [hlow, hhigh]
  have hroot : ‖A‖ ≤ Real.sqrt (32*‖C‖) * ‖A₀‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  have hd : (B-B₀)*G = A-A₀ := by
    simp only [A,A₀, Matrix.sub_mul]
    abel
  have hcancel : ((B-B₀)*G)*G⁻¹ = B-B₀ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.mul_one]
  calc
    ‖B-B₀‖ = ‖((B-B₀)*G)*G⁻¹‖ := by rw [hcancel]
    _ ≤ ‖(B-B₀)*G‖ * ‖G⁻¹‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖A‖+‖A₀‖) * ‖G⁻¹‖ := by
      rw [hd]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ (Real.sqrt (32*‖C‖)*‖A₀‖ + ‖A₀‖)*‖G⁻¹‖ :=
      mul_le_mul_of_nonneg_right (add_le_add hroot le_rfl) (norm_nonneg _)
    _ = _ := by dsimp [A₀]; ring

/-- The actual global minimizer of either original objective satisfies
the sublevel estimate with the true Kronecker transition as benchmark. -/
theorem normalizedProjectionMinimizer_transition_bound
    (G Y C : Matrix (Fin 4) (Fin 4) ℝ) (L R : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : IsUnit G.det) (hC : ‖C - gaussianGammaZero⁻¹‖ ≤ (1/32 : ℝ))
    (hmin : normalizedProjectionMinimizer G Y C L R) :
    let B := Matrix.diagonal autoregression
    ‖transitionOfPair L R-B‖ ≤ ‖G⁻¹‖ * (1+Real.sqrt (32*‖C‖))*‖B*G-Y‖ := by
  have h := hmin.2 leftTransition rightTransition leftTransition_normalized
  rw [transitionOfPair_true] at h
  exact sampleProjectionLoss_sublevel_bound _ _ _ _ _ hG hC h

private def pairIndex (i j : Fin 2) : Fin 4 := ⟨i.val + 2*j.val, by omega⟩

private theorem rowIndex_pairIndex (i j : Fin 2) : rowIndex (pairIndex i j) = i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem colIndex_pairIndex (i j : Fin 2) : colIndex (pairIndex i j) = j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The 2 by 2 block at row-block a and column-block b in the paper's
columnwise vectorization convention. -/
def transitionBlock (B : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  B.submatrix (fun i => pairIndex i a) (fun j => pairIndex j b)

theorem transitionBlock_pair (L R : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    transitionBlock (transitionOfPair L R) a b = (R a b) • L := by
  ext i j
  simp [transitionBlock, transitionOfPair, rowIndex_pairIndex, colIndex_pairIndex]

def leftFromTransition (B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ‖transitionBlock B 0 0‖⁻¹ • transitionBlock B 0 0

def rightFromTransition (B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => ((leftFromTransition B)ᵀ * transitionBlock B a b).trace

theorem norm_left_of_normalized (L : Matrix (Fin 2) (Fin 2) ℝ)
    (hL : (∑ i, ∑ j, (L i j)^2) = 1) : ‖L‖ = 1 := by
  rw [← matrixFrobenius_eq_norm, matrixFrobenius, matrixEntrySquareSum, hL, Real.sqrt_one]

/-- The normalized factors are recovered continuously from the transition
near the witness, once the common sign is fixed by L₁₁ ≥ 0. -/
theorem normalizedPair_reconstructed (L R : Matrix (Fin 2) (Fin 2) ℝ)
    (hL : (∑ i, ∑ j, (L i j)^2) = 1) (hSign : 0 ≤ L 0 0)
    (hPivot : 0 < transitionOfPair L R 0 0) :
    leftFromTransition (transitionOfPair L R) = L ∧ rightFromTransition (transitionOfPair L R) = R := by
  have hN := norm_left_of_normalized L hL
  change 0 < R 0 0 * L 0 0 at hPivot
  have hR : 0 < R 0 0 := pos_of_mul_pos_left hPivot hSign
  have hleft : leftFromTransition (transitionOfPair L R) = L := by
    rw [leftFromTransition, transitionBlock_pair, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hN,
      mul_one, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  refine ⟨hleft, ?_⟩
  ext a b
  simp only [rightFromTransition, hleft, transitionBlock_pair, Matrix.of_apply, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, trace_transpose_mul_eq_energy, matrixFrobenius_eq_norm, hN,
    one_pow, mul_one]

theorem normalizedProjectionMinimizer_neg {G Y C : Matrix (Fin 4) (Fin 4) ℝ}
    {L R : Matrix (Fin 2) (Fin 2) ℝ}
    (h : normalizedProjectionMinimizer G Y C L R) :
    normalizedProjectionMinimizer G Y C (-L) (-R) := by
  have he : transitionOfPair (-L) (-R) = transitionOfPair L R := by
    ext i j
    simp [transitionOfPair]
  refine ⟨by simpa using h.1, fun L' R' hn => ?_⟩
  rw [he]
  exact h.2 _ _ hn

private theorem continuous_transitionBlock (a b : Fin 2) :
    Continuous (fun B : Matrix (Fin 4) (Fin 4) ℝ => transitionBlock B a b) :=
  continuous_id.matrix_submatrix (fun i => pairIndex i a) (fun j => pairIndex j b)

theorem continuousAt_leftFromTransition {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : transitionBlock B 0 0 ≠ 0) : ContinuousAt leftFromTransition B := by
  have hc := continuous_transitionBlock 0 0
  exact (hc.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hB)).smul hc.continuousAt

theorem continuousAt_rightFromTransition {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : transitionBlock B 0 0 ≠ 0) : ContinuousAt rightFromTransition B := by
  let f (p : Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun a b => (p.2ᵀ * transitionBlock p.1 a b).trace
  have hf : Continuous f := continuous_matrix fun a b =>
    (continuous_snd.matrix_transpose.matrix_mul
      ((continuous_transitionBlock a b).comp continuous_fst)).matrix_trace
  have hg : ContinuousAt (fun A : Matrix (Fin 4) (Fin 4) ℝ => (A, leftFromTransition A)) B :=
    continuous_id.continuousAt.prodMk (continuousAt_leftFromTransition hB)
  have hf' : ContinuousAt f (B,leftFromTransition B) := hf.continuousAt
  change ContinuousAt (f ∘ (fun A => (A,leftFromTransition A))) B
  exact hf'.tendsto.comp hg.tendsto

/-- Every normalized global minimizer has zero first derivative along
an arbitrary left variation, after compensating its scale on the right. -/
theorem normalizedProjectionMinimizer_left_stationarity
    (G Y C : Matrix (Fin 4) (Fin 4) ℝ) (L R D : Matrix (Fin 2) (Fin 2) ℝ)
    (hC : Cᵀ = C) (hMin : normalizedProjectionMinimizer G Y C L R) :
    ((transitionOfPair L R * G - Y) * C * (transitionOfPair D R * G)ᵀ).trace = 0 := by
  let B := transitionOfPair L R
  let V := transitionOfPair D R
  let v (s : ℝ) := L+s • D
  have hL := norm_left_of_normalized L hMin.1
  have hv : Continuous v := continuous_const.add (continuous_id.smul continuous_const)
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < ‖v s‖ := by
    have ht : Tendsto (fun s : ℝ => ‖v s‖) (𝓝 0) (𝓝 (1 : ℝ)) := by
      simpa only [v, zero_smul, add_zero, hL] using (hv.norm.continuousAt (x := (0 : ℝ))).tendsto
    exact (tendsto_order.1 ht).1 0 zero_lt_one
  have hLocal : IsLocalMin (fun s : ℝ => sampleProjectionLoss G Y C (B+s • V)) 0 := by
    change ∀ᶠ s in 𝓝 (0 : ℝ),
      sampleProjectionLoss G Y C (B+(0 : ℝ) • V) ≤ sampleProjectionLoss G Y C (B+s • V)
    simp only [zero_smul, add_zero]
    filter_upwards [hpos] with s hs
    let U := ‖v s‖⁻¹ • v s
    let W := ‖v s‖ • R
    have hn : ‖U‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne']
    have hUnit : (∑ i, ∑ j, (U i j)^2) = 1 := by
      have h := matrixFrobenius_sq U
      rwa [matrixFrobenius_eq_norm, hn, one_pow, matrixEntrySquareSum, eq_comm] at h
    have hB : transitionOfPair U W = B+s • V := by
      ext i j
      simp only [transitionOfPair, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, U,W,v,B,V,
        Matrix.add_apply]
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hs.ne', one_mul, mul_add, mul_left_comm _ s]
    rw [← hB]
    exact hMin.2 U W hUnit
  have h := hLocal.hasDerivAt_eq_zero (sampleProjectionLoss_hasDerivAt G Y C B V hC)
  change 2 * ((B*G-Y)*C*(V*G)ᵀ).trace = 0 at h
  linarith

/-- Consistency of the fitted Kronecker transition for any sequence of
actual global minimizers with convergent moments. -/
theorem normalizedProjectionMinimizer_transition_tendsto {α : Type*} {l : Filter α}
    {G Y C : α → Matrix (Fin 4) (Fin 4) ℝ} {G₀ : Matrix (Fin 4) (Fin 4) ℝ}
    {L R : α → Matrix (Fin 2) (Fin 2) ℝ}
    (hG₀ : IsUnit G₀.det) (hG : Tendsto G l (𝓝 G₀))
    (hY : Tendsto Y l (𝓝 (Matrix.diagonal autoregression * G₀)))
    (hC : Tendsto C l (𝓝 gaussianGammaZero⁻¹))
    (hMin : ∀ᶠ a in l, normalizedProjectionMinimizer (G a) (Y a) (C a) (L a) (R a)) :
    Tendsto (fun a => transitionOfPair (L a) (R a)) l (𝓝 (Matrix.diagonal autoregression)) := by
  let B := Matrix.diagonal autoregression
  have hdet : G₀.det ≠ 0 := isUnit_iff_ne_zero.mp hG₀
  have hD : Tendsto (fun a => (G a).det) l (𝓝 G₀.det) :=
    (continuous_id.matrix_det.continuousAt (x := G₀)).tendsto.comp hG
  have hUnit : ∀ᶠ a in l, IsUnit (G a).det :=
    (hD.eventually_ne hdet).mono fun _ h => isUnit_iff_ne_zero.mpr h
  have hCdiff : Tendsto (fun a => ‖C a-gaussianGammaZero⁻¹‖) l (𝓝 (0 : ℝ)) := by
    have hc₀ : Tendsto (fun _ : α => gaussianGammaZero⁻¹) l (𝓝 gaussianGammaZero⁻¹) := tendsto_const_nhds
    simpa only [sub_self,norm_zero] using (hC.sub hc₀).norm
  have hclose := hCdiff.eventually_le_const (show (0 : ℝ) < 1/32 by norm_num)
  have hI : ContinuousAt (Inv.inv : Matrix (Fin 4) (Fin 4) ℝ → _) G₀ := by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  have hR : Tendsto (fun a => ‖B*G a-Y a‖) l (𝓝 (0 : ℝ)) := by
    have hb : Tendsto (fun a => B*G a) l (𝓝 (B*G₀)) := tendsto_const_nhds.mul hG
    simpa only [B,sub_self,norm_zero] using (hb.sub hY).norm
  have hC' : Tendsto (fun a => 1+Real.sqrt (32*‖C a‖)) l
      (𝓝 (1+Real.sqrt (32*‖gaussianGammaZero⁻¹‖))) :=
    tendsto_const_nhds.add ((hC.norm.const_mul 32).sqrt)
  have hlim : Tendsto (fun a => ‖(G a)⁻¹‖*(1+Real.sqrt (32*‖C a‖))*‖B*G a-Y a‖)
      l (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply,mul_zero] using ((((hI.tendsto.comp hG).norm).mul hC').mul hR)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hUnit,hclose,hMin] with a hi hc h
  exact normalizedProjectionMinimizer_transition_bound (G a) (Y a) (C a) (L a) (R a) hi hc h

/-- The separate coefficients converge after fixing their simultaneous sign.
This assertion quantifies over all global minimizers of the normalized
criterion, including selections that depend on the whole sample. -/
theorem normalizedProjectionMinimizer_parameters_tendsto {α : Type*} {l : Filter α}
    {G Y C : α → Matrix (Fin 4) (Fin 4) ℝ} {G₀ : Matrix (Fin 4) (Fin 4) ℝ}
    {L R : α → Matrix (Fin 2) (Fin 2) ℝ}
    (hG₀ : IsUnit G₀.det) (hG : Tendsto G l (𝓝 G₀))
    (hY : Tendsto Y l (𝓝 (Matrix.diagonal autoregression * G₀)))
    (hC : Tendsto C l (𝓝 gaussianGammaZero⁻¹))
    (hMin : ∀ᶠ a in l, normalizedProjectionMinimizer (G a) (Y a) (C a) (L a) (R a))
    (hSign : ∀ᶠ a in l, 0 ≤ L a 0 0) :
    Tendsto L l (𝓝 leftTransition) ∧ Tendsto R l (𝓝 rightTransition) := by
  let B₀ := transitionOfPair leftTransition rightTransition
  have hb : Tendsto (fun a => transitionOfPair (L a) (R a)) l (𝓝 B₀) := by
    simpa only [B₀, transitionOfPair_true] using
      normalizedProjectionMinimizer_transition_tendsto hG₀ hG hY hC hMin
  have hPos : 0 < B₀ 0 0 := by norm_num [B₀, transitionOfPair, leftTransition, rightTransition,
    colIndex, rowIndex]
  have hPivot : ∀ᶠ a in l, 0 < transitionOfPair (L a) (R a) 0 0 :=
    (tendsto_order.1 ((continuous_id.matrix_elem 0 0).continuousAt.tendsto.comp hb)).1 _ hPos
  have hBlock : transitionBlock B₀ 0 0 ≠ 0 := by
    intro hz
    have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hz
    change B₀ 0 0 = 0 at hi
    exact hPos.ne' hi
  have hinit := normalizedPair_reconstructed leftTransition rightTransition leftTransition_normalized
    (by norm_num [leftTransition]) hPos
  have hrec : ∀ᶠ a in l, leftFromTransition (transitionOfPair (L a) (R a)) = L a ∧
      rightFromTransition (transitionOfPair (L a) (R a)) = R a := by
    filter_upwards [hMin,hSign,hPivot] with a h hs hp
    exact normalizedPair_reconstructed (L a) (R a) h.1 hs hp
  have hLeft := (continuousAt_leftFromTransition hBlock).tendsto.comp hb
  have hRight := (continuousAt_rightFromTransition hBlock).tendsto.comp hb
  rw [show leftFromTransition B₀ = leftTransition from hinit.1] at hLeft
  rw [show rightFromTransition B₀ = rightTransition from hinit.2] at hRight
  exact ⟨hLeft.congr' (hrec.mono fun _ h => h.1),
    hRight.congr' (hrec.mono fun _ h => h.2)⟩

def paperOffDiagonalTangent (R : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  transitionOfPair !![0,1;0,0] R

def paperPopulationWeight (lag : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  let G := gaussianGammaLag (if lag then 1 else 0)
  G * gaussianGammaZero⁻¹ * Gᵀ

theorem paperPopulationWeight_eq_diagonal (lag : Bool) :
    paperPopulationWeight lag =
      Matrix.diagonal (if lag then lagTwoPredictorVariance else stationaryVariance) := by
  unfold paperPopulationWeight
  dsimp only
  have hG : gaussianGammaLag (if lag then 1 else 0) =
      Matrix.diagonal (fun i => (autoregression i)^(if lag then (1 : ℕ) else 0)*stationaryVariance i) := by
    rw [gaussianGammaLag, gaussianGammaZero, Matrix.diagonal_mul_diagonal]
  rw [hG, gaussianMomentMetric_eq_diagonal, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  change (autoregression i ^ (if lag then (1 : ℕ) else 0) * stationaryVariance i) *
      (stationaryVariance i)⁻¹ *
      (autoregression i ^ (if lag then (1 : ℕ) else 0) * stationaryVariance i) = _
  cases lag <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, pow_zero, pow_one, one_mul, lagTwoPredictorVariance] <;>
    field_simp [(stationaryVariance_pos i).ne']

def paperOffDiagonalCurvature (lag : Bool) (R : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  if lag then (16/25)*R 0 0 + (4/25)*R 1 1 else R 0 0 + 4*R 1 1

theorem paperOffDiagonalCurvature_true (lag : Bool) :
    paperOffDiagonalCurvature lag rightTransition = if lag then 17/25 else 2 := by
  cases lag <;> norm_num [paperOffDiagonalCurvature, rightTransition]

set_option maxHeartbeats 550000 in
/-- For arbitrary candidate coefficients, the population score in the
counterexample direction isolates the left off-diagonal parameter. -/
theorem paperOffDiagonal_population_trace (lag : Bool) (L R : Matrix (Fin 2) (Fin 2) ℝ) :
    ((transitionOfPair L R-Matrix.diagonal autoregression)*paperPopulationWeight lag*
      (paperOffDiagonalTangent rightTransition)ᵀ).trace =
      L 0 1 * paperOffDiagonalCurvature lag R := by
  let D := paperOffDiagonalTangent rightTransition
  let B := transitionOfPair L R - Matrix.diagonal autoregression
  let w := if lag then lagTwoPredictorVariance else stationaryVariance
  have hD : D = transitionDerivative 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D,paperOffDiagonalTangent,transitionOfPair,rightTransition,transitionDerivative,rowIndex,colIndex]
  have he (i : Fin 4) :
      ((B*Matrix.diagonal w)*Dᵀ) i i = ∑ j, (B i j * w j) * D i j := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [paperPopulationWeight_eq_diagonal]
  change ((B*Matrix.diagonal w)*Dᵀ).trace = _
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [he]
  simp only [hD]
  cases lag <;>
    norm_num [B,w,paperOffDiagonalCurvature,Matrix.sub_apply, Matrix.diagonal,transitionOfPair,
      transitionDerivative,rowIndex,colIndex,Fin.sum_univ_succ,lagTwoPredictorVariance,
      stationaryVariance,innovationVariance,autoregression] <;> ring

theorem trace_triple_abs_le (A H D : Matrix (Fin 4) (Fin 4) ℝ) :
    |(A*H*Dᵀ).trace| ≤ ‖A‖*‖H‖*‖D‖ := by
  rw [Matrix.trace_mul_comm (A*H) Dᵀ]
  have h := frobenius_inner_bound D (A*H)
  simp only [matrixFrobenius_eq_norm] at h
  refine h.trans ?_
  rw [mul_comm ‖D‖]
  exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul A H) (norm_nonneg D)

/-- An error bound for the off-diagonal estimating equation at an actual
global minimizer. The error is controlled by the estimation errors in the
right coefficient and the sample moment weight. -/
theorem normalizedProjectionMinimizer_offDiagonal_remainder_bound
    (lag : Bool) (G Y C : Matrix (Fin 4) (Fin 4) ℝ) (L R : Matrix (Fin 2) (Fin 2) ℝ)
    (hC : Cᵀ = C) (hMin : normalizedProjectionMinimizer G Y C L R) :
    let A := transitionOfPair L R - Matrix.diagonal autoregression
    let E := Y - Matrix.diagonal autoregression * G
    let H := G*C*Gᵀ
    let D := paperOffDiagonalTangent R
    let D₀ := paperOffDiagonalTangent rightTransition
    |L 0 1 * paperOffDiagonalCurvature lag R - (E*(C*Gᵀ)*D₀ᵀ).trace| ≤
      ‖E‖ * ‖C*Gᵀ‖ * ‖D-D₀‖ +
      ‖A‖ * ‖paperPopulationWeight lag-H‖ * ‖D₀‖ + ‖A‖ * ‖H‖ * ‖D-D₀‖ := by
  intro A E H D D₀
  have hres : transitionOfPair L R * G-Y = A*G-E := by
    simp only [A,E,Matrix.sub_mul]
    abel
  have hstation := normalizedProjectionMinimizer_left_stationarity G Y C L R
    !![0,1;0,0] hC hMin
  change ((transitionOfPair L R*G-Y)*C*(D*G)ᵀ).trace = 0 at hstation
  rw [hres, Matrix.transpose_mul] at hstation
  simp only [Matrix.sub_mul, Matrix.trace_sub] at hstation
  have hfit : (A*H*Dᵀ).trace = (E*(C*Gᵀ)*Dᵀ).trace := by
    simpa only [H, Matrix.mul_assoc] using sub_eq_zero.mp hstation
  have hid :
      L 0 1 * paperOffDiagonalCurvature lag R - (E*(C*Gᵀ)*D₀ᵀ).trace =
        (E*(C*Gᵀ)*(D-D₀)ᵀ).trace + (A*(paperPopulationWeight lag-H)*D₀ᵀ).trace +
          (A*H*(D₀-D)ᵀ).trace := by
    rw [← paperOffDiagonal_population_trace lag L R]
    change (A*paperPopulationWeight lag*D₀ᵀ).trace - (E*(C*Gᵀ)*D₀ᵀ).trace = _
    simp only [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    linarith only [hfit]
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_add_le _ _).trans
      (add_le_add (trace_triple_abs_le _ _ _) (trace_triple_abs_le _ _ _))
  · rw [norm_sub_rev D D₀]
    exact trace_triple_abs_le _ _ _

/-- The linearization remainder is the norm of the true-transition sample
residual multiplied by quantities that vanish once the right coefficient
and sample weights converge. -/
theorem normalizedProjectionMinimizer_offDiagonal_relative_remainder
    (lag : Bool) (G Y C : Matrix (Fin 4) (Fin 4) ℝ) (L R : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : IsUnit G.det) (hClose : ‖C-gaussianGammaZero⁻¹‖ ≤ (1/32 : ℝ))
    (hC : Cᵀ = C) (hMin : normalizedProjectionMinimizer G Y C L R) :
    let E := Y-Matrix.diagonal autoregression*G
    let H := G*C*Gᵀ
    let D := paperOffDiagonalTangent R
    let D₀ := paperOffDiagonalTangent rightTransition
    let K := ‖G⁻¹‖*(1+Real.sqrt (32*‖C‖))
    |L 0 1 * paperOffDiagonalCurvature lag R - (E*(C*Gᵀ)*D₀ᵀ).trace| ≤
      ‖E‖ * (‖C*Gᵀ‖*‖D-D₀‖ +
        K * (‖paperPopulationWeight lag-H‖*‖D₀‖ + ‖H‖*‖D-D₀‖)) := by
  intro E H D D₀ K
  let A := transitionOfPair L R-Matrix.diagonal autoregression
  have hb : ‖A‖ ≤ K*‖E‖ := by
    simpa only [A,K,E,norm_sub_rev (Matrix.diagonal autoregression*G) Y] using
      normalizedProjectionMinimizer_transition_bound G Y C L R hG hClose hMin
  calc
    _ ≤ ‖E‖*‖C*Gᵀ‖*‖D-D₀‖ + ‖A‖*‖paperPopulationWeight lag-H‖*‖D₀‖ +
          ‖A‖*‖H‖*‖D-D₀‖ :=
      normalizedProjectionMinimizer_offDiagonal_remainder_bound lag G Y C L R hC hMin
    _ ≤ ‖E‖*‖C*Gᵀ‖*‖D-D₀‖ + (K*‖E‖)*‖paperPopulationWeight lag-H‖*‖D₀‖ +
          (K*‖E‖)*‖H‖*‖D-D₀‖ := by
      gcongr
    _ = _ := by ring

theorem gaussianGammaLag_succ (lag : ℕ) :
    gaussianGammaLag (lag+1) = Matrix.diagonal autoregression * gaussianGammaLag lag := by
  unfold gaussianGammaLag
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [pow_succ']

theorem normalized_left_of_norm (L : Matrix (Fin 2) (Fin 2) ℝ) (hL : ‖L‖ = 1) :
    (∑ i, ∑ j, (L i j)^2) = 1 := by
  have h := matrixFrobenius_sq L
  rwa [matrixFrobenius_eq_norm, hL, one_pow, matrixEntrySquareSum, eq_comm] at h

theorem transitionOfPair_norm (L R : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖transitionOfPair L R‖ = ‖L‖*‖R‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← matrixFrobenius_eq_norm, ← matrixFrobenius_eq_norm L, ← matrixFrobenius_eq_norm R]
  simp only [matrixFrobenius_sq]
  norm_num [matrixEntrySquareSum,transitionOfPair,rowIndex,colIndex,Fin.sum_univ_succ]
  ring

/-- The exact weighted criterion attains its global minimum whenever the
sample moment is invertible and the weight is near the witness metric. -/
theorem exists_normalizedProjectionMinimizer
    (G Y C : Matrix (Fin 4) (Fin 4) ℝ) (hG : IsUnit G.det)
    (hC : ‖C-gaussianGammaZero⁻¹‖ ≤ (1/32 : ℝ)) :
    ∃ L R : Matrix (Fin 2) (Fin 2) ℝ, normalizedProjectionMinimizer G Y C L R := by
  let f : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
    fun p => sampleProjectionLoss G Y C (transitionOfPair p.1 p.2)
  let p₀ := (leftTransition,rightTransition)
  let B₀ := transitionOfPair p₀.1 p₀.2
  let S := {p | ‖p.1‖ = 1 ∧ f p ≤ f p₀}
  let K := ‖G⁻¹‖*(1+Real.sqrt (32*‖C‖))*‖B₀*G-Y‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf : Continuous f := by
    have hB : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
        transitionOfPair p.1 p.2) :=
      continuous_matrix fun i j =>
        (continuous_snd.matrix_elem (colIndex i) (colIndex j)).mul
          (continuous_fst.matrix_elem (rowIndex i) (rowIndex j))
    have ha := (hB.matrix_mul (continuous_const : Continuous fun _ => G)).sub
      (continuous_const : Continuous fun _ => Y)
    exact ((ha.matrix_mul (continuous_const : Continuous fun _ => C)).matrix_mul
      ha.matrix_transpose).matrix_trace
  have hs : IsClosed S := (isClosed_eq continuous_fst.norm continuous_const).inter
    (isClosed_le hf continuous_const)
  have hp₀ : p₀ ∈ S := ⟨norm_left_of_normalized _ leftTransition_normalized,le_rfl⟩
  have hsub : S ⊆ Metric.closedBall 0 (1+‖B₀‖+K) := by
    intro p hp
    have h₁ : ‖p.1‖ = 1 := hp.1
    have hb : ‖transitionOfPair p.1 p.2-B₀‖ ≤ K :=
      sampleProjectionLoss_sublevel_bound G Y C _ B₀ hG hC hp.2
    have h₂ : ‖p.2‖ ≤ ‖B₀‖+K := by
      have he : ‖transitionOfPair p.1 p.2‖ = ‖p.2‖ := by
        rw [transitionOfPair_norm, h₁, one_mul]
      calc
        ‖p.2‖ = ‖transitionOfPair p.1 p.2-B₀+B₀‖ := by rw [sub_add_cancel, he]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith only [hb])
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    constructor <;> linarith [norm_nonneg B₀]
  have hCompact : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hs hsub
  obtain ⟨p,hp,hmin⟩ := hCompact.exists_isMinOn ⟨p₀,hp₀⟩ hf.continuousOn
  refine ⟨p.1,p.2,normalized_left_of_norm _ hp.1,?_⟩
  intro L R hL
  let q := (L,R)
  change f p ≤ f q
  by_cases hq : f q ≤ f p₀
  · exact hmin (show q ∈ S from ⟨norm_left_of_normalized L hL,hq⟩)
  · exact hp.2.trans (le_of_lt (lt_of_not_ge hq))

end

end PoetFormal.DynamicMatrixFactor
