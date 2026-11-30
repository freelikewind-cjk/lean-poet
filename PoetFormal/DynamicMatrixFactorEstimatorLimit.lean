import PoetFormal.DynamicMatrixFactorEstimatorProbability
import PoetFormal.POETResidualInverse

/-! The limit of the off-diagonal estimating equation with the paper's
lag moments, including the sample length and boundary correction. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "μ" => gaussianSeedLaw
private def lagIndex (lag : Bool) : ℕ := if lag then 1 else 0

/-- The population score uses the actual weight of equation (9) or (12)
and the first off-diagonal tangent direction of the left coefficient. -/
def paperPopulationOffDiagonalScore (lag : Bool) (E : M₄) : ℝ :=
  (E * (gaussianGammaZero⁻¹ * (gaussianGammaLag (lagIndex lag))ᵀ) *
    (paperOffDiagonalTangent rightTransition)ᵀ).trace

theorem paperPopulationOffDiagonalScore_eq (lag : Bool) (E : M₄) :
    paperPopulationOffDiagonalScore lag E =
      (if lag then 4/5 else 1)*E 0 1 + (if lag then 1/20 else 1/4)*E 2 3 := by
  have hw : gaussianGammaZero⁻¹ * (gaussianGammaLag (lagIndex lag))ᵀ =
      Matrix.diagonal (fun i => if lag then autoregression i else 1) := by
    cases lag
    · have h := congrArg Matrix.transpose gaussianGammaZero_scoreWeight
      simpa only [lagIndex, Bool.false_eq_true, ite_false, gaussianGammaLag_zero, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_one, Matrix.diagonal_one] using h
    · have h := congrArg Matrix.transpose gaussianGammaOne_scoreWeight
      simpa only [lagIndex, ite_true, gaussianGammaLag_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose] using h
  rw [paperPopulationOffDiagonalScore, hw]
  cases lag <;>
    norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal,
      paperOffDiagonalTangent, transitionOfPair, rowIndex, colIndex,
      Fin.sum_univ_succ, rightTransition, autoregression] <;> ring

theorem offDiagonalScore_eq_innovationSum (lag : Bool) (n : ℕ) (ω : GaussianSeedPath) :
    offDiagonalScore lag n ω = (Real.sqrt n)⁻¹ *
      paperPopulationOffDiagonalScore lag (gaussianLagInnovationSum (lagIndex lag) n ω) := by
  rw [offDiagonalScore_eq_paper lag false, paperPopulationOffDiagonalScore_eq]
  simp_rw [paperOffDiagonal_regressor]
  have hEntry (i j : Fin 4) :
      gaussianLagInnovationSum (lagIndex lag) n ω i j =
        ∑ t : Fin n, gaussianFactor (t.val+1) j ω * ω (some (t.val+lagIndex lag+1),i) := rfl
  simp only [hEntry, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  funext t
  cases lag <;> simp only [lagIndex, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, Nat.add_assoc] <;> ring

def gaussianPaperPopulationScore (lag : Bool) (T : ℕ) (ω : GaussianSeedPath) : ℝ :=
  Real.sqrt T * paperPopulationOffDiagonalScore lag (gaussianPaperResidual (lagIndex lag) T ω)

private def gaussianPaperEndpointScore (lag : Bool) (T : ℕ) (ω : GaussianSeedPath) : ℝ :=
  Real.sqrt T * paperPopulationOffDiagonalScore lag
    ((T : ℝ)⁻¹ • gaussianPaperEndpoint T (T-lagIndex lag) ω)

/-- With \(T=m+k+2\), the retained innovation terms number \(m+1\).
The difference from the normalized score is exactly the sample boundary term. -/
theorem gaussianPaperPopulationScore_eq (lag : Bool) (m : ℕ) (ω : GaussianSeedPath) :
    let k := lagIndex lag
    let T := m+k+2
    gaussianPaperPopulationScore lag T ω =
      Real.sqrt (m+1 : ℕ) / Real.sqrt T * offDiagonalScore lag (m+1) ω -
        gaussianPaperEndpointScore lag T ω := by
  intro k T
  have hp : 0 < (T : ℝ) := Nat.cast_pos.mpr (by dsimp [T]; omega)
  have hn : 0 < Real.sqrt ((m+1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hp
  have hT : T-lagIndex lag = m+2 := by dsimp only [T,k]; omega
  have hsT : Real.sqrt (T : ℝ)*(T : ℝ)⁻¹ = (Real.sqrt (T : ℝ))⁻¹ := by
    field_simp [hp.ne',hs.ne']
    nlinarith only [Real.sq_sqrt hp.le]
  have hsmul (c : ℝ) (A : M₄) :
      paperPopulationOffDiagonalScore lag (c • A) = c * paperPopulationOffDiagonalScore lag A := by
    simp only [paperPopulationOffDiagonalScore_eq, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsub (A B : M₄) :
      paperPopulationOffDiagonalScore lag (A-B) =
        paperPopulationOffDiagonalScore lag A - paperPopulationOffDiagonalScore lag B := by
    simp only [paperPopulationOffDiagonalScore_eq, Matrix.sub_apply]
    ring
  unfold gaussianPaperPopulationScore gaussianPaperEndpointScore
  rw [hT, show gaussianPaperResidual (lagIndex lag) T ω = _ from gaussianPaperResidual_eq k m ω,
    offDiagonalScore_eq_innovationSum]
  simp only [hsmul, hsub]
  rw [← mul_assoc, hsT]
  rw [show Real.sqrt (T : ℝ) * ((T : ℝ)⁻¹ *
      paperPopulationOffDiagonalScore lag (gaussianPaperEndpoint T (m+2) ω)) =
      (Real.sqrt (T : ℝ))⁻¹ * paperPopulationOffDiagonalScore lag (gaussianPaperEndpoint T (m+2) ω)
    by rw [← mul_assoc, hsT]]
  field_simp [hn.ne', hs.ne']
  ring

theorem gaussianPaperLagMoment_entry_measurable (lag T : ℕ) (i j : Fin 4) :
    Measurable (fun ω => gaussianPaperLagMoment lag T ω i j) := by
  simp only [gaussianPaperLagMoment, paperLagMoment, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  exact (Finset.measurable_sum _ fun t _ =>
    (gaussianFactor_measurable (t+lag+1) i).mul (gaussianFactor_measurable (t+1) j)).const_mul _

theorem gaussianPaperPopulationScore_measurable (lag : Bool) (T : ℕ) :
    Measurable (gaussianPaperPopulationScore lag T) := by
  have h (i j : Fin 4) : Measurable (fun ω => gaussianPaperResidual (lagIndex lag) T ω i j) := by
    simp only [gaussianPaperResidual, Matrix.sub_apply, Matrix.diagonal_mul]
    exact measurable_sub.comp ((gaussianPaperLagMoment_entry_measurable (lagIndex lag+1) T i j).prodMk
      ((gaussianPaperLagMoment_entry_measurable (lagIndex lag) T i j).const_mul (autoregression i)))
  change Measurable (fun ω => Real.sqrt T *
    paperPopulationOffDiagonalScore lag (gaussianPaperResidual (lagIndex lag) T ω))
  simp only [paperPopulationOffDiagonalScore_eq]
  exact (((h 0 1).const_mul _).add ((h 2 3).const_mul _)).const_mul _

private theorem gaussianPaperEndpointScore_tendsto (lag : Bool) :
    TendstoInMeasure μ (gaussianPaperEndpointScore lag) atTop (fun _ => 0) := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  let X (T : ℕ) (ω : GaussianSeedPath) (i j : Fin 4) :=
    Real.sqrt T * ((T : ℝ)⁻¹ • gaussianPaperEndpoint T (T-lagIndex lag) ω) i j
  let U (T : ℕ) (i j : Fin 4) := {ω | ε/2 ≤ |X T ω i j|}
  have hTail (i j : Fin 4) :
      Tendsto (fun T => (μ).real (U T i j)) atTop (𝓝 0) := by
    have hInv : Tendsto (fun T : ℕ => (Real.sqrt T)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hlim : Tendsto (fun T : ℕ => 16/((ε/2)*Real.sqrt T)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_zero] using hInv.const_mul (16/(ε/2))
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
    simpa only [U, X, gaussianPaperEndpoint, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
      gaussianLagEndpoint_sqrtTail T (T-lagIndex lag) hT i j (by linarith : 0 < ε/2)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun T => ?_) (by simpa only [add_zero] using (hTail 0 1).add (hTail 2 3))
  have hsub : {ω | ε ≤ dist (gaussianPaperEndpointScore lag T ω) 0} ⊆ U T 0 1 ∪ U T 2 3 := by
    intro ω hω
    have hEq : gaussianPaperEndpointScore lag T ω =
        (if lag then 4/5 else 1)*X T ω 0 1 + (if lag then 1/20 else 1/4)*X T ω 2 3 := by
      simp only [gaussianPaperEndpointScore, paperPopulationOffDiagonalScore_eq, X]
      ring
    have hbound : |gaussianPaperEndpointScore lag T ω| ≤ |X T ω 0 1| + |X T ω 2 3| := by
      rw [hEq]
      refine (abs_add_le _ _).trans ?_
      cases lag <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_mul] <;>
        norm_num <;> nlinarith only [abs_nonneg (X T ω 0 1),abs_nonneg (X T ω 2 3)]
    simp only [Set.mem_union, U, Set.mem_ofPred_eq]
    by_contra! h
    change ε ≤ dist (gaussianPaperEndpointScore lag T ω) 0 at hω
    rw [Real.dist_eq, sub_zero] at hω
    linarith only [hbound,h.1,h.2,hω]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private theorem gaussianPaperSampleSizeRatio_tendsto (k : ℕ) :
    Tendsto (fun m : ℕ => Real.sqrt (m+1 : ℕ) / Real.sqrt (m+k+2 : ℕ)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun m : ℕ => ((k+1 : ℕ) : ℝ) / (m+k+2 : ℕ)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat ((k+1 : ℕ) : ℝ)).comp
      (tendsto_add_atTop_nat (k+2))
    simpa only [Function.comp_def, Nat.add_assoc] using h
  have h := (tendsto_const_nhds.sub hdiv : Tendsto _ atTop (𝓝 ((1 : ℝ)-0))).sqrt
  rw [sub_zero, Real.sqrt_one] at h
  refine h.congr fun m => ?_
  have hp : (0 : ℝ) < (m+k+2 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.sqrt_div (Nat.cast_nonneg (m+1))]
  congr 1
  field_simp [hp.ne']
  push_cast
  ring

/-- The finite residual score with the population weight converges to the
same centered Gaussian as the normalized score used in the paper. -/
theorem gaussianPaperPopulationScore_tendsto (lag : Bool) :
    TendstoInDistribution (gaussianPaperPopulationScore lag) atTop (id : ℝ → ℝ) (fun _ => μ)
      (gaussianReal 0 (if lag then 26/25 else 11)) := by
  let k := lagIndex lag
  let T (m : ℕ) := m+k+2
  let r (m : ℕ) := Real.sqrt (m+1 : ℕ) / Real.sqrt (T m)
  let X (m : ℕ) (ω : GaussianSeedPath) := offDiagonalScore lag (m+1) ω
  let Z (m : ℕ) (ω : GaussianSeedPath) := r m * X m ω
  let ν := gaussianReal 0 (if lag then 26/25 else 11)
  have hX : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ => μ) ν := by
    have h := offDiagonalScore_tendsto lag
    exact ⟨fun m => h.forall_aemeasurable (m+1), h.aemeasurable_limit,
      h.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  have hr : TendstoInMeasure μ (fun m (_ : GaussianSeedPath) => r m) atTop (fun _ => 1) := by
    apply tendstoInMeasure_iff_measureReal_dist.mpr
    intro ε hε
    have h := (Metric.tendsto_nhds.mp (gaussianPaperSampleSizeRatio_tendsto k)) ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with m hm
    have he : {ω : GaussianSeedPath | ε ≤ dist (r m) 1} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun _ => not_le.mpr hm
    rw [he, measureReal_empty]
  have hZ : TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ => μ) ν := by
    have h := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun z : ℝ × ℝ => z.2*z.1) (by fun_prop) hr (fun _ => aemeasurable_const)
    simpa only [Z, one_mul] using h
  have hT : Tendsto T atTop atTop := by
    simpa only [T, Nat.add_assoc] using tendsto_add_atTop_nat (k+2)
  have hE : TendstoInMeasure μ ((fun m => gaussianPaperPopulationScore lag (T m)) - Z)
      atTop (0 : GaussianSeedPath → ℝ) := by
    apply tendstoInMeasure_iff_measureReal_dist.mpr
    intro ε hε
    have h := (tendstoInMeasure_iff_measureReal_dist.mp (gaussianPaperEndpointScore_tendsto lag) ε hε).comp hT
    have he (m : ℕ) (ω : GaussianSeedPath) :
        gaussianPaperPopulationScore lag (T m) ω - Z m ω = -gaussianPaperEndpointScore lag (T m) ω := by
      rw [show gaussianPaperPopulationScore lag (T m) ω = Z m ω-gaussianPaperEndpointScore lag (T m) ω
        from gaussianPaperPopulationScore_eq lag m ω]
      ring
    simpa only [Function.comp_def, Pi.sub_apply, Pi.zero_apply, Real.dist_eq, he, sub_zero, abs_neg] using h
  have hF := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun m => gaussianPaperPopulationScore lag (T m)) (id : ℝ → ℝ) hZ
    hE
    (fun m => (gaussianPaperPopulationScore_measurable lag (T m)).aemeasurable)
  refine ⟨fun m => (gaussianPaperPopulationScore_measurable lag m).aemeasurable, aemeasurable_id, ?_⟩
  apply (tendsto_add_atTop_iff_nat (k+2)).mp
  simpa only [T, Nat.add_assoc] using hF.tendsto

/-- A product of a bounded-in-probability sequence and a sequence vanishing
in probability also vanishes in probability, for varying sample spaces. -/
theorem real_tail_tendsto_zero_of_abs_le_mul_bounded
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (P : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (P T)]
    (X V F : ∀ T, Ω T → ℝ)
    (hX : BoundedInProbability P X)
    (hV : ∀ ε > (0 : ℝ), Tendsto (fun T => (P T).real {ω | ε ≤ dist (V T ω) 0}) atTop (𝓝 0))
    (hF : ∀ T ω, |F T ω| ≤ |X T ω| * |V T ω|) :
    ∀ ε > (0 : ℝ), Tendsto (fun T => (P T).real {ω | ε ≤ dist (F T ω) 0}) atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  have hδ' : 0 < δ/2 := by positivity
  obtain ⟨M,hM,hTail⟩ := hX (δ/2) hδ'
  have hv := hV (ε/M) (by positivity)
  filter_upwards [hTail,hv.eventually_lt_const hδ'] with T ht hu
  let A := {ω | M < |X T ω|}
  let B := {ω | ε/M ≤ dist (V T ω) 0}
  have hsub : {ω | ε ≤ dist (F T ω) 0} ⊆ A ∪ B := by
    intro ω hw
    change ε ≤ dist (F T ω) 0 at hw
    simp only [A,B,Set.mem_union,Set.mem_ofPred_eq,Real.dist_eq,sub_zero]
    by_contra! ho
    have h := calc
      ε ≤ |F T ω| := by simpa only [Real.dist_eq,sub_zero] using hw
      _ ≤ |X T ω| * |V T ω| := hF T ω
      _ ≤ M*|V T ω| := mul_le_mul_of_nonneg_right ho.1 (abs_nonneg _)
      _ < M*(ε/M) := mul_lt_mul_of_pos_left ho.2 hM
    rw [mul_div_cancel₀ _ hM.ne'] at h
    exact (lt_irrefl _ h)
  have ha : (P T).real {ω | ε ≤ dist (F T ω) 0} ≤ (P T).real (A ∪ B) :=
    measureReal_mono hsub
  have hbound := ha.trans (measureReal_union_le A B)
  change (P T).real A ≤ δ/2 at ht
  change (P T).real B < δ/2 at hu
  exact hbound.trans_lt (by linarith only [ht,hu])

theorem tendstoInMeasure_zero_of_abs_le_mul_bounded
    (X V F : ℕ → GaussianSeedPath → ℝ)
    (hX : BoundedInProbability (fun _ => μ) X)
    (hV : TendstoInMeasure μ V atTop (fun _ => 0))
    (hF : ∀ T ω, |F T ω| ≤ |X T ω| * |V T ω|) :
    TendstoInMeasure μ F atTop (fun _ => 0) :=
  tendstoInMeasure_iff_measureReal_dist.mpr
    (real_tail_tendsto_zero_of_abs_le_mul_bounded (fun _ => μ) X V F hX
      (tendstoInMeasure_iff_measureReal_dist.mp hV) hF)

private def gaussianPaperSampleWeight (lag : Bool) (T : ℕ) (ω : GaussianSeedPath) : M₄ :=
  (gaussianPaperLagMoment 0 T ω)⁻¹ * (gaussianPaperLagMoment (lagIndex lag) T ω)ᵀ

set_option maxHeartbeats 650000 in
private theorem gaussianPaperSampleWeight_tendsto (lag : Bool) :
    TendstoInMeasure μ (gaussianPaperSampleWeight lag) atTop
      (fun _ => gaussianGammaZero⁻¹ * (gaussianGammaLag (lagIndex lag))ᵀ) := by
  have hZero := gaussianPaperLagMoment_frobenius_tendsto 0
  rw [gaussianGammaLag_zero] at hZero
  have hp : TendstoInMeasure μ
      (fun T ω => (gaussianPaperLagMoment 0 T ω,gaussianPaperLagMoment (lagIndex lag) T ω))
      atTop (fun _ => (gaussianGammaZero,gaussianGammaLag (lagIndex lag))) :=
    tendstoInMeasure_pair_at_const (E := M₄) (F := M₄)
    (X := gaussianPaperLagMoment 0) (Y := gaussianPaperLagMoment (lagIndex lag))
    (x := gaussianGammaZero) (y := gaussianGammaLag (lagIndex lag))
    hZero (gaussianPaperLagMoment_frobenius_tendsto (lagIndex lag))
  let f (p : M₄ × M₄) := p.1⁻¹ * p.2ᵀ
  have hInv : ContinuousAt (Inv.inv : M₄ → M₄) gaussianGammaZero := by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using
      continuousAt_inv₀ (isUnit_iff_ne_zero.mp gaussianGammaZero_isUnit_det)
  have hu : Continuous (fun p : M₄ × M₄ => p.2ᵀ) := continuous_snd.matrix_transpose
  have hfst : ContinuousAt (Prod.fst : M₄ × M₄ → M₄)
      (gaussianGammaZero,gaussianGammaLag (lagIndex lag)) := continuous_fst.continuousAt
  have hf : ContinuousAt f (gaussianGammaZero,gaussianGammaLag (lagIndex lag)) :=
    (hInv.comp_of_eq hfst rfl).mul hu.continuousAt
  exact tendstoInMeasure_map_at_const (E := M₄ × M₄) (F := M₄)
    (X := fun T ω => (gaussianPaperLagMoment 0 T ω,gaussianPaperLagMoment (lagIndex lag) T ω))
    (x := (gaussianGammaZero,gaussianGammaLag (lagIndex lag))) (g := f) hp hf

def gaussianPaperSampleScore (lag : Bool) (T : ℕ) (ω : GaussianSeedPath) : ℝ :=
  Real.sqrt T * (gaussianPaperResidual (lagIndex lag) T ω * gaussianPaperSampleWeight lag T ω *
    (paperOffDiagonalTangent rightTransition)ᵀ).trace

theorem gaussianPaperSampleScore_measurable (lag : Bool) (T : ℕ) :
    Measurable (gaussianPaperSampleScore lag T) := by
  have hm (k : ℕ) : Measurable (gaussianPaperLagMoment k T) :=
    Matrix.measurable_iff.mpr (gaussianPaperLagMoment_entry_measurable k T)
  have hE : Measurable (gaussianPaperResidual (lagIndex lag) T) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [gaussianPaperResidual, Matrix.sub_apply, Matrix.diagonal_mul]
    exact measurable_sub.comp (((hm (lagIndex lag+1)).eval_matrix (i := i) (j := j)).prodMk
      (((hm (lagIndex lag)).eval_matrix (i := i) (j := j)).const_mul (autoregression i)))
  have hW : Measurable (gaussianPaperSampleWeight lag T) := by
    apply matrix_mul_measurable
    · exact real_matrix_inverse_measurable.comp (hm 0)
    · exact matrix_transpose_measurable _ (hm (lagIndex lag))
  have hP : Measurable (fun ω => gaussianPaperResidual (lagIndex lag) T ω *
      gaussianPaperSampleWeight lag T ω * (paperOffDiagonalTangent rightTransition)ᵀ) :=
    matrix_mul_measurable _ _ (matrix_mul_measurable _ _ hE hW) measurable_const
  change Measurable (fun ω => Real.sqrt T * (gaussianPaperResidual (lagIndex lag) T ω *
    gaussianPaperSampleWeight lag T ω * (paperOffDiagonalTangent rightTransition)ᵀ).trace)
  simp only [Matrix.trace, Matrix.diag_apply]
  exact (Finset.measurable_sum _ fun i _ => hP.eval_matrix (i := i) (j := i)).const_mul _

/-- The exact sample-weighted estimating score and its population-weighted
version have the same limiting distribution. -/
theorem gaussianPaperSampleScore_tendsto (lag : Bool) :
    TendstoInDistribution (gaussianPaperSampleScore lag) atTop (id : ℝ → ℝ) (fun _ => μ)
      (gaussianReal 0 (if lag then 26/25 else 11)) := by
  let W₀ := gaussianGammaZero⁻¹ * (gaussianGammaLag (lagIndex lag))ᵀ
  let D := paperOffDiagonalTangent rightTransition
  let V (T : ℕ) (ω : GaussianSeedPath) := ‖gaussianPaperSampleWeight lag T ω-W₀‖*‖D‖
  let X (T : ℕ) (ω : GaussianSeedPath) := Real.sqrt T * ‖gaussianPaperResidual (lagIndex lag) T ω‖
  let F := gaussianPaperSampleScore lag - gaussianPaperPopulationScore lag
  have hV : TendstoInMeasure μ V atTop (fun _ => 0) := by
    let v (W : M₄) := ‖W-W₀‖*‖D‖
    have hc : Continuous v := (continuous_id.sub continuous_const).norm.mul continuous_const
    simpa only [v, W₀, sub_self, norm_zero, zero_mul] using
      tendstoInMeasure_map_at_const (g := v) (gaussianPaperSampleWeight_tendsto lag) hc.continuousAt
  have hh (T : ℕ) (ω : GaussianSeedPath) : |F T ω| ≤ |X T ω| * |V T ω| := by
    let E := gaussianPaperResidual (lagIndex lag) T ω
    let H := gaussianPaperSampleWeight lag T ω-W₀
    have htrace := trace_triple_abs_le E H D
    have hEq : F T ω = Real.sqrt T * (E*H*Dᵀ).trace := by
      simp only [F, H, W₀, D, E, Pi.sub_apply, gaussianPaperSampleScore, gaussianPaperPopulationScore,
        paperPopulationOffDiagonalScore, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
      ring
    rw [hEq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hx : 0 ≤ X T ω := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hv : 0 ≤ V T ω := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [abs_of_nonneg hx, abs_of_nonneg hv]
    simpa only [X,V,E,H,mul_assoc] using mul_le_mul_of_nonneg_left htrace (Real.sqrt_nonneg (T : ℝ))
  have ht : TendstoInMeasure μ F atTop (0 : GaussianSeedPath → ℝ) :=
    tendstoInMeasure_zero_of_abs_le_mul_bounded X V F (gaussianPaperResidual_boundedInProbability _)
      hV hh
  exact tendstoInDistribution_of_tendstoInMeasure_sub (gaussianPaperSampleScore lag)
    (id : ℝ → ℝ) (gaussianPaperPopulationScore_tendsto lag) ht
    (fun T => (gaussianPaperSampleScore_measurable lag T).aemeasurable)

/-- The fitted coordinate, multiplied by its fitted curvature, has the
Gaussian score limit for any measurable sign-normalized global selection. -/
theorem gaussianPaperMinimizer_curvatureScaled_tendsto
    (lag : Bool) (L R : ℕ → GaussianSeedPath → M₂)
    (hFit : GaussianPaperNormalizedFit lag L R)
    (hMeas : ∀ T : ℕ, AEMeasurable
      (fun ω => Real.sqrt T*L T ω 0 1*paperOffDiagonalCurvature lag (R T ω)) μ) :
    TendstoInDistribution
      (fun (T : ℕ) ω => Real.sqrt T*L T ω 0 1*paperOffDiagonalCurvature lag (R T ω))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 (if lag then 26/25 else 11)) := by
  let X (T : ℕ) (ω : GaussianSeedPath) :=
    Real.sqrt T*L T ω 0 1*paperOffDiagonalCurvature lag (R T ω)
  have hEq (T : ℕ) (ω : GaussianSeedPath) :
      (X-gaussianPaperSampleScore lag) T ω = Real.sqrt T*paperOffDiagonalRemainder lag
        (gaussianPaperLagMoment (lagIndex lag) T ω)
        (gaussianPaperLagMoment (lagIndex lag+1) T ω)
        (gaussianPaperLagMoment 0 T ω)⁻¹ (L T ω) (R T ω) := by
    simp only [X, gaussianPaperSampleScore, gaussianPaperSampleWeight, gaussianPaperResidual,
      paperOffDiagonalRemainder, Pi.sub_apply]
    ring
  have hE : TendstoInMeasure μ (X-gaussianPaperSampleScore lag) atTop (0 : GaussianSeedPath → ℝ) :=
    (gaussianPaperMinimizer_rootT_remainder lag L R hFit).congr_left
      (fun T => Eventually.of_forall fun ω => (hEq T ω).symm)
  exact tendstoInDistribution_of_tendstoInMeasure_sub X (id : ℝ → ℝ)
    (gaussianPaperSampleScore_tendsto lag) hE hMeas

set_option maxHeartbeats 850000 in
/-- The relevant coordinate of the actual global minimizer of each original
criterion, when computed on the true factors, has the claimed Gaussian
limit without substituting population moments into the criterion. -/
theorem gaussianPaperMinimizer_offDiagonal_tendsto
    (lag : Bool) (L R : ℕ → GaussianSeedPath → M₂)
    (hFit : GaussianPaperNormalizedFit lag L R)
    (hL : ∀ T : ℕ, AEMeasurable (fun ω => L T ω 0 1) μ)
    (hR : ∀ T : ℕ, AEMeasurable (R T) μ) :
    TendstoInDistribution (fun (T : ℕ) ω => Real.sqrt T*L T ω 0 1)
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 (if lag then 650/289 else 11/4)) := by
  let c₀ := paperOffDiagonalCurvature lag rightTransition
  let c (T : ℕ) (ω : GaussianSeedPath) := paperOffDiagonalCurvature lag (R T ω)
  let Y (T : ℕ) (ω : GaussianSeedPath) := Real.sqrt T*L T ω 0 1
  let X (T : ℕ) (ω : GaussianSeedPath) := Y T ω*c T ω
  let ν := gaussianReal 0 (if lag then 26/25 else 11)
  have hpos : 0 < c₀ := by cases lag <;> norm_num [c₀, paperOffDiagonalCurvature_true]
  have hY (T : ℕ) : AEMeasurable (Y T) μ := (hL T).const_mul _
  have hc (T : ℕ) : AEMeasurable (c T) μ := by
    have h₀ := (Matrix.measurable_apply (i := (0 : Fin 2)) (j := (0 : Fin 2))).comp_aemeasurable (hR T)
    have h₁ := (Matrix.measurable_apply (i := (1 : Fin 2)) (j := (1 : Fin 2))).comp_aemeasurable (hR T)
    cases lag
    · simp only [c, paperOffDiagonalCurvature, Bool.false_eq_true, ite_false]
      exact h₀.add (h₁.const_mul _)
    · simp only [c, paperOffDiagonalCurvature, ite_true]
      exact (h₀.const_mul _).add (h₁.const_mul _)
  have hX : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ => μ) ν :=
    gaussianPaperMinimizer_curvatureScaled_tendsto lag L R hFit (fun T => (hY T).mul (hc T))
  have hcont : Continuous (paperOffDiagonalCurvature lag) := by
    have h₀ := (continuous_id : Continuous (id : M₂ → M₂)).matrix_elem 0 0
    have h₁ := (continuous_id : Continuous (id : M₂ → M₂)).matrix_elem 1 1
    cases lag
    · exact h₀.add (h₁.const_mul (4 : ℝ))
    · exact (h₀.const_mul (16/25 : ℝ)).add (h₁.const_mul (4/25 : ℝ))
  have hC : TendstoInMeasure μ c atTop (fun _ => c₀) := by
    exact tendstoInMeasure_map_at_const (E := M₂) (F := ℝ) (X := R) (x := rightTransition)
      (g := paperOffDiagonalCurvature lag) (gaussianPaperMinimizer_right_tendsto lag L R hFit)
      hcont.continuousAt
  let F (T : ℕ) (ω : GaussianSeedPath) := X T ω / max (c₀/2) (c T ω)
  have hf : Continuous (fun z : ℝ × ℝ => z.1 / max (c₀/2) z.2) :=
    continuous_fst.div (continuous_const.max continuous_snd)
      (fun z => ne_of_gt (lt_of_lt_of_le (by positivity : 0 < c₀/2) (le_max_left _ _)))
  have hmax : max (c₀/2) c₀ = c₀ := max_eq_right (by linarith)
  have hF : TendstoInDistribution F atTop (fun x : ℝ => x/c₀) (fun _ => μ) ν := by
    simpa only [F, id_eq, hmax] using
      hX.continuous_comp_prodMk_of_tendstoInMeasure_const hf hC hc
  have hE : TendstoInMeasure μ (Y-F) atTop (0 : GaussianSeedPath → ℝ) := by
    apply tendstoInMeasure_iff_measureReal_dist.mpr
    intro ε hε
    have htail := tendstoInMeasure_iff_measureReal_dist.mp hC (c₀/2) (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun T => measureReal_mono ?_) htail
    intro ω hω
    by_cases h : c₀/2 ≤ c T ω
    · have hne : c T ω ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < c₀/2) h)
      have he : F T ω = Y T ω := by
        dsimp only [F,X]
        rw [max_eq_right h, mul_div_cancel_right₀ _ hne]
      change ε ≤ dist (Y T ω-F T ω) 0 at hω
      rw [he,sub_self,dist_self] at hω
      exact (not_le_of_gt hε hω).elim
    · change c₀/2 ≤ dist (c T ω) c₀
      rw [Real.dist_eq, abs_of_nonpos (by linarith only [lt_of_not_ge h,hpos])]
      linarith only [lt_of_not_ge h]
  have h := tendstoInDistribution_of_tendstoInMeasure_sub Y (fun x : ℝ => x/c₀) hF hE hY
  have hm : ν.map (fun x : ℝ => x/c₀) = gaussianReal 0 (if lag then 650/289 else 11/4) := by
    rw [show (fun x : ℝ => x/c₀) = fun x => c₀⁻¹*x by funext x; rw [div_eq_mul_inv,mul_comm]]
    dsimp only [ν]
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    cases lag <;> norm_num [c₀,paperOffDiagonalCurvature_true]
  refine ⟨hY,aemeasurable_id,?_⟩
  have hlim := h.tendsto
  have he : (⟨ν.map (fun x : ℝ => x/c₀),inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (if lag then 650/289 else 11/4)).map id,inferInstance⟩ := by
    apply Subtype.ext
    simpa only [Measure.map_id] using hm
  rw [he] at hlim
  exact hlim

end

end PoetFormal.DynamicMatrixFactor
