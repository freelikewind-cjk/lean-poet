import PoetFormal.DCCCorrelationStationaryLaw

/-! Uniform convergence of the second-stage objective to its stationary
population risk on the joint correlation-parameter triangle. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ProbabilityTheory

namespace PoetFormal.DCC

noncomputable section

private def populationLossEnvelope (k : ℤ) : ℝ :=
  correlationCovarianceEnvelopeConstant*(9/10 : ℝ)^k.natAbs

private theorem populationLossEnvelope_summable : Summable populationLossEnvelope := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9/10) (by norm_num)).mul_left
    correlationCovarianceEnvelopeConstant
  constructor <;> simpa only [populationLossEnvelope,Int.natAbs_neg,Int.natAbs_natCast] using h

private theorem centeredCorrelationAverage_eq (p : CorrelationQmlParam) {n : ℕ} (hn : 0 < n)
    (ω : SeedPath 3) :
    centeredAverage biasPathLaw (fun k : Fin n => biasStationaryCorrelationLoss p ((k.val : ℤ)+1)) ω =
      biasStationaryCorrelationAverage p n ω-biasCorrelationPopulationRisk p := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold centeredAverage biasStationaryCorrelationAverage
  simp only [← biasCorrelationPopulationRisk_eq_integral p,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hn']

theorem biasStationaryCorrelationAverage_meanSquare (p : CorrelationQmlParam) {n : ℕ} (hn : 0 < n) :
    (∫ ω, (biasStationaryCorrelationAverage p n ω-biasCorrelationPopulationRisk p)^2 ∂biasPathLaw) ≤
      (∑' z : ℤ, populationLossEnvelope z)/(n : ℝ) := by
  simp_rw [← centeredCorrelationAverage_eq p hn]
  rw [centeredAverage_square_integral biasPathLaw _ (fun k => biasStationaryCorrelationLoss_memLp p ((k.val : ℤ)+1))]
  have hSum : (∑ k : Fin n, ∑ j : Fin n, cov[biasStationaryCorrelationLoss p ((j.val : ℤ)+1),
      biasStationaryCorrelationLoss p ((k.val : ℤ)+1); biasPathLaw]) ≤ (n : ℝ)*∑' z : ℤ, populationLossEnvelope z := by
    calc
      _ ≤ ∑ k : Fin n, ∑ j : Fin n, populationLossEnvelope ((j.val : ℤ)-(k.val : ℤ)) := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro j _
        have h := biasStationaryCorrelationLoss_covariance_decay p ((j.val : ℤ)+1) ((k.val : ℤ)+1)
        rw [show (j.val : ℤ)+1-((k.val : ℤ)+1) = (j.val : ℤ)-(k.val : ℤ) by omega] at h
        exact (le_abs_self _).trans h
      _ ≤ ∑ _k : Fin n, ∑' z : ℤ, populationLossEnvelope z := by
        apply Finset.sum_le_sum
        intro k _
        let f : Fin n ↪ ℤ := ⟨fun j => (j.val : ℤ)-(k.val : ℤ),by
          intro a b h
          apply Fin.ext
          change (a.val : ℤ)-(k.val : ℤ) = (b.val : ℤ)-(k.val : ℤ) at h
          omega⟩
        change (∑ j : Fin n, populationLossEnvelope (f j)) ≤ _
        calc
          _ = ∑ z ∈ (Finset.univ.map f), populationLossEnvelope z := by simp only [Finset.sum_map]
          _ ≤ _ := populationLossEnvelope_summable.sum_le_tsum _ (fun _ _ => by
            unfold populationLossEnvelope
            have h := correlationCovarianceEnvelopeConstant_nonneg
            positivity)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right hSum (sq_nonneg _)).trans_eq ?_
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn']

theorem biasStationaryCorrelationAverage_tendsto (p : CorrelationQmlParam) :
    TendstoInMeasure biasPathLaw (biasStationaryCorrelationAverage p) atTop (fun _ => biasCorrelationPopulationRisk p) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  let D := ∑' z : ℤ, populationLossEnvelope z
  have hlim : Tendsto (fun n : ℕ => D/(n : ℝ)/ε^2) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_const_div_atTop_nhds_zero_nat D).div_const (ε^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let X (ω : SeedPath 3) := biasStationaryCorrelationAverage p n ω-biasCorrelationPopulationRisk p
  have hI : Integrable (fun ω => (X ω)^2) biasPathLaw := by
    simp_rw [X,← centeredCorrelationAverage_eq p hn]
    exact centeredAverage_square_integrable biasPathLaw _ (fun k => biasStationaryCorrelationLoss_memLp p ((k.val : ℤ)+1))
  have hsub : {ω | ε ≤ ‖X ω‖} ⊆ {ω | ε^2 ≤ (X ω)^2} := by
    intro ω h
    change ε ≤ |X ω| at h
    change ε^2 ≤ (X ω)^2
    rw [← sq_abs (X ω)]
    exact pow_le_pow_left₀ hε.le h 2
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (X ω)) hI (ε^2)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_)
  simpa only [mul_comm] using h.trans (biasStationaryCorrelationAverage_meanSquare p hn)

set_option maxHeartbeats 600000 in
private theorem rawWindow_parameter_error (p q : CorrelationQmlParam) (n : ℕ) (t : ℤ) (ω : SeedPath 3) :
    ‖biasCorrelationRawWindow p n t ω-biasCorrelationRawWindow q n t ω‖ ≤
      256*(|p.val.1-q.val.1|+|p.val.2-q.val.2|) := by
  obtain ⟨_,hb,_,hbB⟩ := correlationQmlParam_bounds p
  let D := |p.val.1-q.val.1|+|p.val.2-q.val.2|
  induction n generalizing t with
  | zero =>
    simp only [biasCorrelationRawWindow,sub_self,norm_zero]
    positivity
  | succ n ih =>
    let Q := biasCorrelationRawWindow p n (t-1) ω
    let R := biasCorrelationRawWindow q n (t-1) ω
    let S := biasDccTarget (425/3208)
    let z := biasShockPath (t-1) ω
    let H := Matrix.vecMulVec z z
    have hEq : biasCorrelationRawWindow p (n+1) t ω-biasCorrelationRawWindow q (n+1) t ω =
        p.val.2 • (Q-R)+(p.val.1-q.val.1) • (H-S)+(p.val.2-q.val.2) • (R-S) := by
      ext i j
      simp only [Q,R,S,H,z,biasCorrelationRawWindow,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    have h1 : ‖H-S‖ ≤ 64 := (norm_sub_le H S).trans (by
      have h := shockOuter_norm_le_of_abs_le_four z (biasCorrelationShock_abs_le_four (t-1) ω)
      linarith only [h,biasCorrelationReferenceTarget_opNorm_le])
    have h2 : ‖R-S‖ ≤ 64 := (norm_sub_le R S).trans (by
      have h := biasCorrelationRawWindow_norm q n (t-1) ω
      change ‖R‖ ≤ 32 at h
      linarith only [h,biasCorrelationReferenceTarget_opNorm_le])
    have hRec : p.val.2*‖Q-R‖ ≤ (3/4)*(256*D) :=
      mul_le_mul hbB (ih (t-1)) (norm_nonneg _) (by norm_num)
    rw [hEq]
    calc
      _ ≤ ‖p.val.2 • (Q-R)‖+‖(p.val.1-q.val.1) • (H-S)‖+‖(p.val.2-q.val.2) • (R-S)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (3/4)*(256*D)+|p.val.1-q.val.1| * 64+|p.val.2-q.val.2| * 64 := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
        exact add_le_add (add_le_add hRec (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = _ := by dsimp only [D]; ring

theorem biasStationaryCorrelationRaw_parameter_error (p q : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    ‖biasStationaryCorrelationRaw p t ω-biasStationaryCorrelationRaw q t ω‖ ≤ 512*dist p q := by
  have h := ((biasStationaryCorrelationRaw_tendsto p t ω).sub (biasStationaryCorrelationRaw_tendsto q t ω)).norm
  have hB := le_of_tendsto h (Eventually.of_forall fun n => rawWindow_parameter_error p q n t ω)
  have h1 : |p.val.1-q.val.1| ≤ dist p q := by
    rw [Subtype.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  have h2 : |p.val.2-q.val.2| ≤ dist p q := by
    rw [Subtype.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_right _ _
  linarith only [hB,h1,h2]

def correlationParameterLossConstant : ℝ := 8397312*correlationNormalizationConstant*512

private theorem correlationParameterLossConstant_nonneg : 0 ≤ correlationParameterLossConstant := by
  have h := correlationNormalizationConstant_nonneg
  unfold correlationParameterLossConstant
  positivity

theorem biasStationaryCorrelationLoss_parameter_error (p q : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    |biasStationaryCorrelationLoss p t ω-biasStationaryCorrelationLoss q t ω| ≤
      correlationParameterLossConstant*dist p q := by
  have hR := pairCorrelation_error (biasStationaryCorrelationRaw p t ω) (biasStationaryCorrelationRaw q t ω)
    (biasStationaryCorrelationRaw_floor p t ω) (biasStationaryCorrelationRaw_floor q t ω)
    (biasStationaryCorrelationRaw_norm q t ω)
  have hx := biasCorrelationShock_abs_le_four t ω 0
  have hy := biasCorrelationShock_abs_le_four t ω 1
  have h := pairGaussianCorrelationLoss_error_256 (biasStationaryCorrelation_det_floor p t ω)
    (biasStationaryCorrelation_det_floor q t ω) hx hy hx hy
  simp only [sub_self,abs_zero,add_zero] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (hR.trans
    (mul_le_mul_of_nonneg_left (biasStationaryCorrelationRaw_parameter_error p q t ω)
      correlationNormalizationConstant_nonneg)) (by norm_num))).trans_eq
    (by unfold correlationParameterLossConstant; ring)

theorem biasCorrelationPopulationRisk_parameter_error (p q : CorrelationQmlParam) :
    |biasCorrelationPopulationRisk p-biasCorrelationPopulationRisk q| ≤ correlationParameterLossConstant*dist p q := by
  unfold biasCorrelationPopulationRisk
  rw [← integral_sub ((biasStationaryCorrelationLoss_memLp p 0).integrable (by norm_num))
    ((biasStationaryCorrelationLoss_memLp q 0).integrable (by norm_num)),← Real.norm_eq_abs]
  have h (ω : SeedPath 3) : ‖biasStationaryCorrelationLoss p 0 ω-biasStationaryCorrelationLoss q 0 ω‖ ≤
      correlationParameterLossConstant*dist p q := by
    simpa only [Real.norm_eq_abs] using biasStationaryCorrelationLoss_parameter_error p q 0 ω
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := biasPathLaw) (Eventually.of_forall h)

theorem biasCorrelationPopulationRisk_continuous : Continuous biasCorrelationPopulationRisk := by
  let K : NNReal := ⟨correlationParameterLossConstant,correlationParameterLossConstant_nonneg⟩
  have h : LipschitzWith K biasCorrelationPopulationRisk := LipschitzWith.of_dist_le_mul fun p q => by
    change dist (biasCorrelationPopulationRisk p) (biasCorrelationPopulationRisk q) ≤
      correlationParameterLossConstant*dist p q
    simpa only [Real.dist_eq] using biasCorrelationPopulationRisk_parameter_error p q
  exact h.continuous

theorem biasStationaryCorrelationAverage_parameter_error (p q : CorrelationQmlParam) (n : ℕ) (ω : SeedPath 3) :
    |biasStationaryCorrelationAverage p n ω-biasStationaryCorrelationAverage q n ω| ≤
      correlationParameterLossConstant*dist p q := by
  cases n with
  | zero =>
    simp only [biasStationaryCorrelationAverage,Nat.cast_zero,inv_zero,zero_mul,sub_self,abs_zero]
    exact mul_nonneg correlationParameterLossConstant_nonneg dist_nonneg
  | succ n =>
    have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold biasStationaryCorrelationAverage
    rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    have h : |∑ t : Fin (n+1), (biasStationaryCorrelationLoss p ((t.val : ℤ)+1) ω-
        biasStationaryCorrelationLoss q ((t.val : ℤ)+1) ω)| ≤
        ((n+1 : ℕ) : ℝ)*(correlationParameterLossConstant*dist p q) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (s := Finset.univ) fun t _ =>
        biasStationaryCorrelationLoss_parameter_error p q ((t.val : ℤ)+1) ω).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq (by field_simp [hn])

theorem biasStationaryCorrelationAverage_uniform {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => biasPathLaw.real {ω | ∃ p : CorrelationQmlParam,
      ε ≤ |biasStationaryCorrelationAverage p n ω-biasCorrelationPopulationRisk p|}) atTop (𝓝 0) := by
  classical
  let L := correlationParameterLossConstant
  let r := ε/(4*(L+1))
  have hL : 0 ≤ L := correlationParameterLossConstant_nonneg
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨S,_,hS,hCover⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set CorrelationQmlParam)) hr
  let F := hS.toFinset
  let E (n : ℕ) (p : CorrelationQmlParam) : Set (SeedPath 3) := {ω |
    ε/2 ≤ |biasStationaryCorrelationAverage p n ω-biasCorrelationPopulationRisk p|}
  have hE (p : CorrelationQmlParam) : Tendsto (fun n => biasPathLaw.real (E n p)) atTop (𝓝 0) := by
    simpa only [E,Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp (biasStationaryCorrelationAverage_tendsto p) _ (half_pos hε))
  have hSum : Tendsto (fun n => ∑ p ∈ F, biasPathLaw.real (E n p)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum F (fun p _ => hE p)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_) hSum
  refine (measureReal_mono (s₂ := ⋃ p ∈ F, E n p) ?_ (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le F _)
  rintro ω ⟨p,hp⟩
  obtain ⟨q,hqS,hq⟩ := Set.mem_iUnion₂.mp (hCover (Set.mem_univ p))
  have hd : dist p q < r := hq
  refine Set.mem_iUnion₂.mpr ⟨q,hS.mem_toFinset.mpr hqS,?_⟩
  let U (w : CorrelationQmlParam) := biasStationaryCorrelationAverage w n ω
  let V := biasCorrelationPopulationRisk
  have h1 : |U p-U q| ≤ L*dist p q := biasStationaryCorrelationAverage_parameter_error p q n ω
  have h2 : |V q-V p| ≤ L*dist p q := by
    simpa only [dist_comm q p] using biasCorrelationPopulationRisk_parameter_error q p
  have hTri : |U p-V p| ≤ |U p-U q|+|U q-V q|+|V q-V p| := by
    rw [show U p-V p = ((U p-U q)+(U q-V q))+(V q-V p) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hp' : ε ≤ |U p-V p| := hp
  change ε/2 ≤ |U q-V q|
  have hD := mul_le_mul_of_nonneg_left hd.le hL
  have hEq : 4*(L+1)*r = ε := by
    dsimp only [r]
    field_simp [show L+1 ≠ 0 by positivity]
  linarith only [hp',h1,h2,hTri,hD,hEq,hr]

end
end PoetFormal.DCC
