import PoetFormal.DCCCorrelationLikelihood

/-! The initialized residual correlation fit uses the same soft-thresholded
target and standardized observations as the forecast. -/

open MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

def correlationQmlParameterSet : Set (ℝ × ℝ) :=
  Set.Icc (0,0) (3/4,3/4) ∩ {p | p.1+p.2 ≤ 3/4}

abbrev CorrelationQmlParam := correlationQmlParameterSet

instance : CompactSpace CorrelationQmlParam := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact correlationQmlParameterSet
  unfold correlationQmlParameterSet
  exact isCompact_Icc.inter_right (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

instance : Nonempty CorrelationQmlParam := ⟨⟨(0,0), by
  change (((0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0) ∧ ((0 : ℝ) ≤ 3/4 ∧ (0 : ℝ) ≤ 3/4)) ∧
    (0 : ℝ)+0 ≤ 3/4
  norm_num⟩⟩

theorem correlationQmlParam_bounds (p : CorrelationQmlParam) :
    0 ≤ p.val.1 ∧ 0 ≤ p.val.2 ∧ p.val.1+p.val.2 ≤ 3/4 ∧ p.val.2 ≤ 3/4 :=
  ⟨p.property.1.1.1,p.property.1.1.2,p.property.2,p.property.1.2.2⟩

def correlationQmlInputs (g : MarginalGarchInputs 2 1 1) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (p : CorrelationQmlParam) : DCCInputs 2 :=
  (dccBlockFromGarch g p.val.1 p.val.2 S 1).inputs

def initializedCorrelationLoss (d : DCCInputs 2) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T,
    pairGaussianCorrelationLoss (conditionalCovariance (fun _ => 1) (rawState d (t.val+1)) 0 1)
      (d.shock (t.val+1) 0) (d.shock (t.val+1) 1)

def biasFittedCorrelationLoss (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (T : ℕ) (C rate : ℝ) (p : CorrelationQmlParam) : ℝ :=
  initializedCorrelationLoss
    (biasSampleFittedDccBlock T θ ω p.val.1 p.val.2 C rate 1).inputs T

def biasReferenceCorrelationLoss (ω : SeedPath 3) (T : ℕ) (p : CorrelationQmlParam) : ℝ :=
  initializedCorrelationLoss (correlationQmlInputs (biasVaryingGarchInput ω) (biasDccTarget (425/3208)) p) T

theorem biasCorrelationReferenceTarget_opNorm_le : ‖biasDccTarget (425/3208)‖ ≤ 32 := by
  apply symmetric_opNorm_le_of_row_bound
  · norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [biasDccTarget]
  · intro i
    rw [Fin.sum_univ_two]
    fin_cases i <;> norm_num [biasDccTarget]

theorem biasCorrelationReferenceTarget_floor : pairQuadraticFloor (1/2) (biasDccTarget (425/3208)) :=
  pairQuadraticFloor_of_target_error _ (by norm_num)

theorem correlationQmlInputs_raw_floor (g : MarginalGarchInputs 2 1 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : pairQuadraticFloor (1/2) S)
    (p : CorrelationQmlParam) (t : ℕ) :
    pairQuadraticFloor (1/8) (rawState (correlationQmlInputs g S p) t) := by
  obtain ⟨ha,hb,hab,_⟩ := correlationQmlParam_bounds p
  let d := correlationQmlInputs g S p
  have hh : (1/4 : ℝ) ≤ 1-d.a-d.b := by
    change (1/4 : ℝ) ≤ 1-p.val.1-p.val.2
    linarith only [hab]
  have hI : pairQuadraticFloor (1/2) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro x y
    norm_num [Matrix.one_apply]
    nlinarith only [sq_nonneg x,sq_nonneg y]
  have h := rawState_pairQuadraticFloor d (by norm_num) (by norm_num) (by norm_num) ha hb hh hS hI t
  exact (show (1/4 : ℝ)*(1/2)=1/8 by norm_num) ▸ h

theorem correlationQmlInputs_raw_norm (g : MarginalGarchInputs 2 1 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : ‖S‖ ≤ 32)
    (hShock : ∀ (t : ℕ) i, |standardizedMarginalShock g (t : ℤ) i| ≤ 4)
    (p : CorrelationQmlParam) (t : ℕ) :
    ‖rawState (correlationQmlInputs g S p) t‖ ≤ 32 := by
  obtain ⟨ha,hb,hab,_⟩ := correlationQmlParam_bounds p
  let d := correlationQmlInputs g S p
  have hh : 0 ≤ 1-d.a-d.b := by
    change 0 ≤ 1-p.val.1-p.val.2
    linarith only [hab]
  exact rawState_opNorm_le_32 d ha hb hh hS (by change ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 32; norm_num)
    (fun k => shockOuter_norm_le_of_abs_le_four _ (hShock k)) t

theorem correlationQmlInputs_correlation_det_floor (g : MarginalGarchInputs 2 1 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : pairQuadraticFloor (1/2) S) (hn : ‖S‖ ≤ 32)
    (hShock : ∀ (t : ℕ) i, |standardizedMarginalShock g (t : ℤ) i| ≤ 4)
    (p : CorrelationQmlParam) (t : ℕ) :
    (1/256 : ℝ) ≤ 1-(conditionalCovariance (fun _ => 1) (rawState (correlationQmlInputs g S p) t) 0 1)^2 := by
  let Q := rawState (correlationQmlInputs g S p) t
  have hM : Q 1 1 ≤ 32 := (le_abs_self _).trans ((matrix_entry_abs_le_operator_norm Q 1 1).trans
    (correlationQmlInputs_raw_norm g S hn hShock p t))
  have h := pairDccCorrelation_det_floor (by norm_num) (correlationQmlInputs_raw_floor g S hS p t) hM
  exact (show (1/256 : ℝ) = (1/8)/32 by norm_num).le.trans h

theorem standardizedResidualTarget_symmetric (g : MarginalGarchInputs 2 1 1) (T : ℕ)
    (C rate : ℝ) (i j : Fin 2) :
    standardizedResidualTarget g T C rate i j = standardizedResidualTarget g T C rate j i := by
  let Z := standardizedShockTarget g T
  let L := residualThresholdLevels (standardizedShockSample g T) Z C rate
  have hZ : ∀ i j, Z i j = Z j i := residualSampleCovariance_symmetric _
  have hL : ∀ i j, L i j = L j i := by
    intro i j
    dsimp only [L,Z]
    rw [standardizedResidualThreshold_eq,standardizedResidualThreshold_eq]
    unfold standardizedShockVariance
    rw [empiricalProductVariance_symmetric _ i j]
  exact offDiagonalThreshold_symmetric softThreshold L Z hL hZ i j

private theorem correlationQmlRaw_symmetric (g : MarginalGarchInputs 2 1 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : ∀ i j, S i j = S j i) (p : CorrelationQmlParam)
    (t : ℕ) (i j : Fin 2) :
    rawState (correlationQmlInputs g S p) t i j = rawState (correlationQmlInputs g S p) t j i := by
  induction t with
  | zero => simp only [rawState,correlationQmlInputs,dccBlockFromGarch,Matrix.one_apply,eq_comm]
  | succ t ih =>
    have hT : (correlationQmlInputs g S p).target i j = (correlationQmlInputs g S p).target j i := hS i j
    simp only [rawState,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
      hT,ih,mul_comm ((correlationQmlInputs g S p).shock t i) ((correlationQmlInputs g S p).shock t j)]

private theorem correlationMatrix_eq_pair (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hD : ∀ i, 0 < Q i i) (hS : Q 0 1 = Q 1 0) :
    conditionalCovariance (fun _ => 1) Q =
      biasDccTarget (conditionalCovariance (fun _ => 1) Q 0 1) := by
  let R := conditionalCovariance (fun _ => 1) Q
  have hDiag (i : Fin 2) : R i i = 1 := by
    have h := hD i
    have hE : R i i = Q i i/(Real.sqrt (Q i i))^2 := by
      simp only [R,conditionalCovariance,diagonalScale,Matrix.diagonal_mul,Matrix.mul_diagonal,
        div_eq_mul_inv]
      ring
    rw [hE,Real.sq_sqrt h.le,div_self h.ne']
  have hOff : R 1 0 = R 0 1 := by
    simp only [R,conditionalCovariance,diagonalScale,Matrix.diagonal_mul,Matrix.mul_diagonal,one_div,hS]
    ring
  ext i j
  change R i j = biasDccTarget (R 0 1) i j
  fin_cases i <;> fin_cases j
  · exact hDiag 0
  · rfl
  · exact hOff
  · exact hDiag 1

/-- The minimized scalar objective is the determinant and inverse-matrix
part of the paper's Gaussian criterion. Terms fixed during this fit cancel. -/
theorem initializedCorrelationLoss_eq_paper (g : MarginalGarchInputs 2 1 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : pairQuadraticFloor (1/2) S) (hn : ‖S‖ ≤ 32)
    (hSym : ∀ i j, S i j = S j i)
    (hShock : ∀ (t : ℕ) i, |standardizedMarginalShock g (t : ℤ) i| ≤ 4) (T : ℕ)
    (p : CorrelationQmlParam) :
    initializedCorrelationLoss (correlationQmlInputs g S p) T =
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        let d := correlationQmlInputs g S p
        let R := conditionalCovariance (fun _ => 1) (rawState d (t.val+1))
        let z := d.shock (t.val+1)
        Real.log R.det + z ⬝ᵥ (R⁻¹ *ᵥ z) := by
  unfold initializedCorrelationLoss
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  let d := correlationQmlInputs g S p
  let Q := rawState d (t.val+1)
  let R := conditionalCovariance (fun _ => 1) Q
  let z := d.shock (t.val+1)
  change pairGaussianCorrelationLoss (R 0 1) (z 0) (z 1) = Real.log R.det + z ⬝ᵥ (R⁻¹ *ᵥ z)
  have hPair : R = biasDccTarget (R 0 1) :=
    correlationMatrix_eq_pair Q (fun i => (by norm_num : (0 : ℝ) < 1/8).trans_le
      (pairQuadraticFloor_diagonal (correlationQmlInputs_raw_floor g S hS p (t.val+1)) i))
      (correlationQmlRaw_symmetric g S hSym p (t.val+1) 0 1)
  have hp : 0 < 1-(R 0 1)^2 := (by norm_num : (0 : ℝ) < 1/256).trans_le
    (correlationQmlInputs_correlation_det_floor g S hS hn hShock p (t.val+1))
  calc
    _ = Real.log (biasDccTarget (R 0 1)).det +
        z ⬝ᵥ ((biasDccTarget (R 0 1))⁻¹ *ᵥ z) := pairGaussianCorrelationLoss_eq_matrix _ _ hp
    _ = _ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => Real.log A.det + z ⬝ᵥ (A⁻¹ *ᵥ z)) hPair.symm

theorem biasFittedCorrelationLoss_eq_initialized (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (T : ℕ) (C rate : ℝ) (p : CorrelationQmlParam) :
    biasFittedCorrelationLoss θ ω T C rate p = initializedCorrelationLoss
      (correlationQmlInputs (biasSampleFittedGarchInput θ ω)
        (standardizedResidualTarget (biasSampleFittedGarchInput θ ω) T C rate) p) T := rfl

theorem correlationQmlInputs_raw_continuous (g : MarginalGarchInputs 2 1 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) (i j : Fin 2) :
    Continuous (fun p : CorrelationQmlParam => rawState (correlationQmlInputs g S p) t i j) := by
  have ha : Continuous (fun p : CorrelationQmlParam => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hb : Continuous (fun p : CorrelationQmlParam => p.val.2) := continuous_snd.comp continuous_subtype_val
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    change Continuous (fun p : CorrelationQmlParam => (1-p.val.1-p.val.2)*S i j+
      p.val.1*(standardizedMarginalShock g (t : ℤ) i*standardizedMarginalShock g (t : ℤ) j)+
      p.val.2*rawState (correlationQmlInputs g S p) t i j)
    exact (((continuous_const.sub ha).sub hb).mul continuous_const).add
      (ha.mul continuous_const) |>.add (hb.mul ih)

theorem initializedCorrelationLoss_continuous (g : MarginalGarchInputs 2 1 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : pairQuadraticFloor (1/2) S) (hn : ‖S‖ ≤ 32)
    (hShock : ∀ (t : ℕ) i, |standardizedMarginalShock g (t : ℤ) i| ≤ 4) (T : ℕ) :
    Continuous (fun p : CorrelationQmlParam => initializedCorrelationLoss (correlationQmlInputs g S p) T) := by
  unfold initializedCorrelationLoss
  apply continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)
  let r (p : CorrelationQmlParam) := conditionalCovariance (fun _ => 1)
    (rawState (correlationQmlInputs g S p) (t.val+1)) 0 1
  have hp (p : CorrelationQmlParam) (i : Fin 2) :
      0 < rawState (correlationQmlInputs g S p) (t.val+1) i i :=
    (by norm_num : (0 : ℝ) < 1/8).trans_le (pairQuadraticFloor_diagonal
      (correlationQmlInputs_raw_floor g S hS p (t.val+1)) i)
  have hR : Continuous r := by
    unfold r
    simp only [pairDccCorrelation_entry]
    apply (correlationQmlInputs_raw_continuous g S _ 0 1).div
      ((correlationQmlInputs_raw_continuous g S _ 0 0).sqrt.mul
        (correlationQmlInputs_raw_continuous g S _ 1 1).sqrt)
    intro p
    exact (mul_pos (Real.sqrt_pos.2 (hp p 0)) (Real.sqrt_pos.2 (hp p 1))).ne'
  have hdet (p : CorrelationQmlParam) : 1-r p^2 ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1/256).trans_le
      (correlationQmlInputs_correlation_det_floor g S hS hn hShock p (t.val+1))).ne'
  let x := standardizedMarginalShock g ((t.val+1 : ℕ) : ℤ) 0
  let y := standardizedMarginalShock g ((t.val+1 : ℕ) : ℤ) 1
  change Continuous (fun p => pairGaussianCorrelationLoss (r p) x y)
  unfold pairGaussianCorrelationLoss
  have hD : Continuous (fun p => 1-r p^2) := continuous_const.sub (hR.pow 2)
  exact (hD.log hdet).add (((continuous_const (y := x^2+y^2)).sub
    (((continuous_const (y := (2 : ℝ))).mul hR).mul continuous_const |>.mul continuous_const)).div hD hdet)

/-- An exact joint optimum exists whenever the actual threshold target is
in the indicated neighborhood. The whole admissible triangle is optimized. -/
theorem biasFittedCorrelationLoss_exists_minimizer (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (T : ℕ) {C rate : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ rate)
    (hS : ‖standardizedResidualTarget (biasSampleFittedGarchInput θ ω) T C rate-
      biasDccTarget (425/3208)‖ ≤ 1/8) :
    ∃ p : CorrelationQmlParam, ∀ q, biasFittedCorrelationLoss θ ω T C rate p ≤
      biasFittedCorrelationLoss θ ω T C rate q := by
  let g := biasSampleFittedGarchInput θ ω
  let S := standardizedResidualTarget g T C rate
  have h : Continuous (biasFittedCorrelationLoss θ ω T C rate) :=
    initializedCorrelationLoss_continuous g S (pairQuadraticFloor_of_target_error S hS)
      (biasSampleFittedGarchInput_target_norm θ ω T hC hr)
      (biasSampleFittedGarchInput_shock_abs_le θ ω) T
  obtain ⟨p,_,hp⟩ := (isCompact_univ : IsCompact (Set.univ : Set CorrelationQmlParam)).exists_isMinOn
    Set.univ_nonempty h.continuousOn
  exact ⟨p,fun q => hp (Set.mem_univ q)⟩

end
end PoetFormal.DCC
