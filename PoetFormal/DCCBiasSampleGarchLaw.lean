import PoetFormal.DCCBiasSampleGarchPopulation
import PoetFormal.MixingSampleMean

/-! A covariance envelope for the bounded stationary Gaussian criterion
gives a weak law and consistency of the actual finite-data fit. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ProbabilityTheory

namespace PoetFormal.DCC

noncomputable section

private theorem loss_measurable_seed_past (i : Fin 2) (θ : MarginalQmlParam) (s : ℤ) :
    Measurable[seedPast 3 (s+1)] (biasMarginalQmlPeriodLoss i θ s) := by
  have h : biasVaryingReturnPast (s+1) ≤ seedPast 3 (s+1) := by
    rw [biasVaryingReturnPast_eq]
    exact biasShockPast_le _
  have hMono : biasVaryingReturnPast s ≤ biasVaryingReturnPast (s+1) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    have hj' : j ∈ Set.Iic ((s+1)-1) := Set.mem_Iic.mpr (by
      have := Set.mem_Iic.mp hj
      omega)
    exact le_iSup_of_le j (le_iSup_of_le hj' le_rfl)
  have hV := (biasMarginalQmlPrediction_measurable_past i θ s).mono (hMono.trans h) le_rfl
  have hX : Measurable[biasVaryingReturnPast (s+1)] (biasVaryingReturn s) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le s (le_iSup_of_le (Set.mem_Iic.mpr (by omega)) le_rfl))
  have hx := (measurable_pi_apply i).comp (hX.mono h le_rfl)
  exact hV.log.add ((hx.pow_const 2).div hV)

private def eraseSeedPast (s : ℤ) (ω : SeedPath 3) : SeedPath 3 :=
  fun j => if s ≤ j then ω j else (0,false,fun _ => false)

private theorem eraseSeedPast_measurable (s : ℤ) :
    Measurable[Mixing.futureSigma (fun t (ω : SeedPath 3) => ω t) s] (eraseSeedPast s) := by
  letI : MeasurableSpace (SeedPath 3) := Mixing.futureSigma (fun t (ω : SeedPath 3) => ω t) s
  apply Measurable.of_eval
  intro j
  by_cases h : s ≤ j
  · have hM : Measurable (fun ω : SeedPath 3 => ω j) := measurable_iff_comap_le.mpr
      (le_iSup_of_le j (le_iSup_of_le (Set.mem_Ici.mpr h) le_rfl))
    simpa only [eraseSeedPast,ite_eq_left h] using hM
  · simpa only [eraseSeedPast,ite_eq_right h] using
      (measurable_const : Measurable (fun _ : SeedPath 3 => ((0,false,fun _ => false) : CopySeed 3)))

private theorem finiteLp_of_abs_le {f : SeedPath 3 → ℝ} (hf : Measurable f) {c : ℝ}
    (h : ∀ ω, |f ω| ≤ c) : MemLp f 2 biasPathLaw :=
  (memLp_const c).mono' hf.aestronglyMeasurable (Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs] using h ω)

private theorem abs_integral_le_constant (f : SeedPath 3 → ℝ) (c : ℝ) (h : ∀ ω, |f ω| ≤ c) :
    |∫ ω, f ω ∂biasPathLaw| ≤ c := by
  rw [← Real.norm_eq_abs]
  have h' : ∀ᵐ ω ∂biasPathLaw, ‖f ω‖ ≤ c := Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs] using h ω
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const h'

private theorem abs_covariance_le_bounded {F G : SeedPath 3 → ℝ} {K L : ℝ} (hK : 0 ≤ K)
    (hF : MemLp F 2 biasPathLaw) (hG : MemLp G 2 biasPathLaw)
    (hFb : ∀ ω, |F ω| ≤ K) (hGb : ∀ ω, |G ω| ≤ L) :
    |cov[F,G; biasPathLaw]| ≤ 2*K*L := by
  rw [covariance_eq_sub hF hG]
  have hA := abs_integral_le_constant (F*G) (K*L) (fun ω => by
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul (hFb ω) (hGb ω) (abs_nonneg _) hK)
  have hB := abs_integral_le_constant F K hFb
  have hC := abs_integral_le_constant G L hGb
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hA (mul_le_mul hB hC (abs_nonneg _) hK)).trans_eq (by ring)

set_option maxHeartbeats 750000 in
private theorem abs_loss_covariance_le_ordered (i : Fin 2) (θ : MarginalQmlParam) (s t : ℤ) (hst : s ≤ t) :
    |cov[biasMarginalQmlPeriodLoss i θ s,biasMarginalQmlPeriodLoss i θ t; biasPathLaw]| ≤
      5000*(3/4 : ℝ)^(t-s).natAbs := by
  let F := biasMarginalQmlPeriodLoss i θ s
  let G := biasMarginalQmlPeriodLoss i θ t
  have hFb := biasMarginalQmlPeriodLoss_abs_le i θ s
  have hGb := biasMarginalQmlPeriodLoss_abs_le i θ t
  have hF := finiteLp_of_abs_le (biasMarginalQmlPeriodLoss_measurable i θ s) hFb
  have hG := finiteLp_of_abs_le (biasMarginalQmlPeriodLoss_measurable i θ t) hGb
  change |cov[F,G; biasPathLaw]| ≤ _
  by_cases he : s = t
  · rw [he,sub_self,Int.natAbs_zero,pow_zero,mul_one]
    exact (abs_covariance_le_bounded (by norm_num) hF hG hFb hGb).trans (by norm_num)
  have hlt : s < t := lt_of_le_of_ne hst he
  let k := (t-(s+1)).toNat
  have hk : (k : ℤ) = t-(s+1) := Int.toNat_of_nonneg (by omega)
  let H (ω : SeedPath 3) := G (eraseSeedPast (s+1) ω)
  let future := Mixing.futureSigma (fun j (ω : SeedPath 3) => ω j) (s+1)
  have hHm : Measurable[future] H := (biasMarginalQmlPeriodLoss_measurable i θ t).comp (eraseSeedPast_measurable (s+1))
  have hFuture_le : future ≤ (MeasurableSpace.pi : MeasurableSpace (SeedPath 3)) := by
    unfold future
    exact iSup_le fun j => iSup_le fun _ => (measurable_pi_apply (X := fun _ : ℤ => CopySeed 3) j).comap_le
  have hH := finiteLp_of_abs_le (hHm.mono hFuture_le le_rfl) (fun ω => hGb (eraseSeedPast (s+1) ω))
  have hd : Disjoint (Set.Iic s) (Set.Ici (s+1)) := by
    rw [Set.disjoint_left]
    intro j hj₁ hj₂
    have := Set.mem_Iic.mp hj₁
    have := Set.mem_Ici.mp hj₂
    omega
  have hInd : Indep (seedPast 3 (s+1)) future biasPathLaw := by
    have hh := indep_iSup_of_disjoint (fun j : ℤ =>
      (measurable_pi_apply (X := fun _ : ℤ => CopySeed 3) j).comap_le)
      (IIDSourceProcess.independent biasSeedLaw) hd
    simpa only [seedPast,add_sub_cancel_right,future,biasPathLaw] using hh
  have hFh : IndepFun F H biasPathLaw := indep_of_indep_of_le hInd
    (loss_measurable_seed_past i θ s).comap_le hHm.comap_le
  have hZero := hFh.covariance_eq_zero hF hH
  have hCov : cov[F,G-H; biasPathLaw] = cov[F,G; biasPathLaw] := by
    rw [covariance_sub_right hF hG hH,hZero,sub_zero]
  have hErr (ω : SeedPath 3) : |(G-H) ω| ≤ (152+36*(k : ℝ))*(1/2 : ℝ)^k := by
    have ha := biasMarginalQmlPeriodLoss_forgets_seed_past i θ (s+1) ω (eraseSeedPast (s+1) ω)
      (fun j hj => (ite_eq_left hj).symm) k
    rwa [show s+1+(k : ℤ) = t by omega] at ha
  have hExp (m : ℕ) : (152+36*(m : ℝ))*(1/2 : ℝ)^m ≤ 152*(3/4 : ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ,pow_succ,pow_succ]
      have hcoef : (152+36*((m : ℝ)+1))*(1/2) ≤ (3/4)*(152+36*(m : ℝ)) := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith only [hm]
      calc
        _ = ((152+36*((m : ℝ)+1))*(1/2))*(1/2 : ℝ)^m := by ring
        _ ≤ ((3/4)*(152+36*(m : ℝ)))*(1/2 : ℝ)^m := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (3/4)*((152+36*(m : ℝ))*(1/2 : ℝ)^m) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 3/4)).trans_eq (by ring)
  have hlag : (t-s).natAbs = k+1 := by omega
  rw [← hCov,hlag,pow_succ]
  have hh := abs_covariance_le_bounded (by norm_num : (0 : ℝ) ≤ 11) hF (hG.sub hH) hFb hErr
  have hpow : 0 ≤ (3/4 : ℝ)^k := by positivity
  nlinarith only [hh,hExp k,hpow]

theorem biasMarginalQmlPeriodLoss_covariance_decay (i : Fin 2) (θ : MarginalQmlParam) (s t : ℤ) :
    |cov[biasMarginalQmlPeriodLoss i θ s,biasMarginalQmlPeriodLoss i θ t; biasPathLaw]| ≤
      5000*(3/4 : ℝ)^(s-t).natAbs := by
  rcases le_total s t with h | h
  · simpa only [show (s-t).natAbs = (t-s).natAbs from by rw [← Int.natAbs_neg (t-s)]; ring_nf] using
      abs_loss_covariance_le_ordered i θ s t h
  · rw [covariance_comm]
    exact abs_loss_covariance_le_ordered i θ t s h

private def lossEnvelope (z : ℤ) : ℝ := 5000*(3/4 : ℝ)^z.natAbs

private theorem lossEnvelope_summable : Summable lossEnvelope := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).mul_left (5000 : ℝ)
  constructor <;> simpa only [lossEnvelope,Int.natAbs_neg,Int.natAbs_natCast] using hs

private def centeredLossAverage (i : Fin 2) (θ : MarginalQmlParam) (n : ℕ) : SeedPath 3 → ℝ :=
  centeredAverage biasPathLaw (fun k : Fin n => biasMarginalQmlPeriodLoss i θ ((k.val : ℤ)+1))

private theorem centeredLossAverage_eq (i : Fin 2) (θ : MarginalQmlParam) {n : ℕ} (hn : 0 < n) (ω : SeedPath 3) :
    centeredLossAverage i θ n ω = biasMarginalQmlStationaryAverage i θ n ω-biasMarginalQmlPopulationRisk i θ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold centeredLossAverage centeredAverage biasMarginalQmlStationaryAverage marginalQmlStationaryLoss
  simp only [← biasMarginalQmlPopulationRisk_eq_integral i θ,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => biasMarginalQmlPeriodLoss i θ ((k : ℤ)+1) ω)]
  simp only [biasMarginalQmlPeriodLoss,biasMarginalQmlPrediction]
  field_simp [hn']

private theorem period_loss_memLp (i : Fin 2) (θ : MarginalQmlParam) (t : ℤ) :
    MemLp (biasMarginalQmlPeriodLoss i θ t) 2 biasPathLaw :=
  finiteLp_of_abs_le (biasMarginalQmlPeriodLoss_measurable i θ t) (biasMarginalQmlPeriodLoss_abs_le i θ t)

theorem biasMarginalQmlStationaryAverage_meanSquare (i : Fin 2) (θ : MarginalQmlParam) {n : ℕ} (hn : 0 < n) :
    (∫ ω, (biasMarginalQmlStationaryAverage i θ n ω-biasMarginalQmlPopulationRisk i θ)^2 ∂biasPathLaw) ≤
      (∑' z : ℤ, lossEnvelope z)/(n : ℝ) := by
  simp_rw [← centeredLossAverage_eq i θ hn]
  unfold centeredLossAverage
  rw [centeredAverage_square_integral biasPathLaw _ (fun k => period_loss_memLp i θ ((k.val : ℤ)+1))]
  have hSum : (∑ k : Fin n, ∑ j : Fin n, cov[biasMarginalQmlPeriodLoss i θ ((j.val : ℤ)+1),
      biasMarginalQmlPeriodLoss i θ ((k.val : ℤ)+1); biasPathLaw]) ≤ (n : ℝ)*∑' z : ℤ, lossEnvelope z := by
    calc
      _ ≤ ∑ k : Fin n, ∑ j : Fin n, lossEnvelope ((j.val : ℤ)-(k.val : ℤ)) := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro j _
        have h := biasMarginalQmlPeriodLoss_covariance_decay i θ ((j.val : ℤ)+1) ((k.val : ℤ)+1)
        rw [show (j.val : ℤ)+1-((k.val : ℤ)+1) = (j.val : ℤ)-(k.val : ℤ) by omega] at h
        exact (le_abs_self _).trans h
      _ ≤ ∑ _k : Fin n, ∑' z : ℤ, lossEnvelope z := by
        apply Finset.sum_le_sum
        intro k _
        let f : Fin n ↪ ℤ := ⟨fun j => (j.val : ℤ)-(k.val : ℤ),by
          intro a b h
          apply Fin.ext
          change (a.val : ℤ)-(k.val : ℤ) = (b.val : ℤ)-(k.val : ℤ) at h
          omega⟩
        change (∑ j : Fin n, lossEnvelope (f j)) ≤ _
        calc
          _ = ∑ z ∈ (Finset.univ.map f), lossEnvelope z := by simp only [Finset.sum_map]
          _ ≤ _ := lossEnvelope_summable.sum_le_tsum _ (fun _ _ => by unfold lossEnvelope; positivity)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right hSum (sq_nonneg _)).trans_eq ?_
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn']

/-- A pointwise weak law for this stationary GARCH criterion. -/
theorem biasMarginalQmlStationaryAverage_tendsto (i : Fin 2) (θ : MarginalQmlParam) :
    TendstoInMeasure biasPathLaw (biasMarginalQmlStationaryAverage i θ) atTop (fun _ => biasMarginalQmlPopulationRisk i θ) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  let D := ∑' z : ℤ, lossEnvelope z
  have hlim : Tendsto (fun n : ℕ => D/(n : ℝ)/ε^2) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_const_div_atTop_nhds_zero_nat D).div_const (ε^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let X (ω : SeedPath 3) := biasMarginalQmlStationaryAverage i θ n ω-biasMarginalQmlPopulationRisk i θ
  have hI : Integrable (fun ω => (X ω)^2) biasPathLaw := by
    change Integrable (fun ω => (biasMarginalQmlStationaryAverage i θ n ω-biasMarginalQmlPopulationRisk i θ)^2) _
    simp_rw [← centeredLossAverage_eq i θ hn]
    exact centeredAverage_square_integrable biasPathLaw _ (fun k : Fin n => period_loss_memLp i θ ((k.val : ℤ)+1))
  have hsub : {ω | ε ≤ ‖X ω‖} ⊆ {ω | ε^2 ≤ (X ω)^2} := by
    intro ω h
    change ε ≤ |X ω| at h
    change ε^2 ≤ (X ω)^2
    rw [← sq_abs (X ω)]
    exact pow_le_pow_left₀ hε.le h 2
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (X ω)) hI (ε^2)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_)
  simpa only [mul_comm] using h.trans (biasMarginalQmlStationaryAverage_meanSquare i θ hn)

/-- Every exact minimizer of the actual initialized sample objective is
consistent for the marginal GARCH coefficients in the two-coordinate model. -/
theorem biasMarginalQmlEstimator_tendsto (i : Fin 2)
    (fit : ∀ n : ℕ, (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n) :
    TendstoInMeasure biasPathLaw (fun n ω => fit n (biasMarginalQmlSample i n ω)) atTop
      (fun _ => trueMarginalQmlParam) :=
  biasMarginalQmlEstimator_tendsto_of_pointwise i fit hFit (biasMarginalQmlStationaryAverage_tendsto i)

theorem exists_consistent_marginalQmlEstimator (i : Fin 2) :
    ∃ fit : ∀ n : ℕ, (Fin n → ℝ) → MarginalQmlParam,
      (∀ n, Measurable (fit n)) ∧
      (∀ n (x : ℕ → ℝ) θ, marginalQmlLoss (fit n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n) ∧
      TendstoInMeasure biasPathLaw (fun n ω => fit n (biasMarginalQmlSample i n ω)) atTop
        (fun _ => trueMarginalQmlParam) := by
  choose f hm hFit using exists_marginalQmlEstimator
  exact ⟨f,hm,hFit,biasMarginalQmlEstimator_tendsto i f hFit⟩

theorem biasMarginalQmlVariance_error (i : Fin 2) (θ : MarginalQmlParam) (ω : SeedPath 3) (k : ℕ) :
    |marginalQmlVariance θ (fun j : ℕ => biasVaryingReturn ((j : ℤ)+1) ω i) k -
        biasVaryingVariance ((k : ℤ)+1) ω i| ≤ 3*(1/2 : ℝ)^k+14*dist θ trueMarginalQmlParam := by
  let x (t : ℤ) := biasVaryingReturn t ω i
  let U := marginalQmlVariance θ (fun j : ℕ => x ((j : ℤ)+1)) k
  let V := biasMarginalQmlPrediction i θ ((k : ℤ)+1) ω
  let W := biasMarginalQmlPrediction i trueMarginalQmlParam ((k : ℤ)+1) ω
  rw [← biasMarginalQmlPrediction_true]
  change |U-W| ≤ _
  rw [← sub_add_sub_cancel U V W]
  exact (abs_add_le _ _).trans (add_le_add
    (marginalQmlVariance_initialization_error θ x (biasVaryingReturn_sq_le_two i ω) k)
    (marginalQmlStationaryVariance_parameter_error θ trueMarginalQmlParam x
      (biasVaryingReturn_sq_le_two i ω) ((k : ℤ)+1)))

theorem biasMarginalQmlVariance_terminal_tendsto (i : Fin 2)
    (fit : ∀ n : ℕ, (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n) :
    TendstoInMeasure biasPathLaw (fun n ω =>
      marginalQmlVariance (fit n (biasMarginalQmlSample i n ω))
        (fun j : ℕ => biasVaryingReturn ((j : ℤ)+1) ω i) n - biasVaryingVariance ((n : ℤ)+1) ω i)
        atTop (fun _ => (0 : ℝ)) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  have hδ : 0 < ε/28 := by positivity
  have h := tendstoInMeasure_iff_measureReal_dist.mp (biasMarginalQmlEstimator_tendsto i fit hFit) (ε/28) hδ
  have hInit : Tendsto (fun n : ℕ => 3*(1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (3 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [hInit (Iio_mem_nhds (half_pos hε))] with n hn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  let θ := fit n (biasMarginalQmlSample i n ω)
  have hE := biasMarginalQmlVariance_error i θ ω n
  change ε ≤ ‖marginalQmlVariance θ (fun j : ℕ => biasVaryingReturn ((j : ℤ)+1) ω i) n -
    biasVaryingVariance ((n : ℤ)+1) ω i-0‖ at hω
  rw [sub_zero,Real.norm_eq_abs] at hω
  change ε/28 ≤ dist θ trueMarginalQmlParam
  change 3*(1/2 : ℝ)^n < ε/2 at hn
  linarith only [hω,hE,hn]

end
end PoetFormal.DCC
