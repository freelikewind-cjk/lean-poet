import PoetFormal.DCCJointPath

/-! The coupled two-sided packet history preserves the conditional law of the full
stationary state. Given a finite protected prefix, a packet-past event only
changes its mass: the law of every subsequent protected bit uses the same
transition, and the coupling samples the remaining trajectory given those bits. -/

open MeasureTheory ProbabilityTheory Filter Preorder
open scoped ENNReal NNReal Matrix MeasureTheory

namespace PoetFormal.DCC

noncomputable section

private abbrev TerminalPrefix (n : ℕ) := Finset.Iic n → BiasInnovationSeed

private theorem terminal_packet_past_mono {n m : ℕ} (hn : n ≤ m) :
    seedPast 3 ((n : ℤ)+1) ≤ seedPast 3 ((m : ℤ)+1) := by
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  apply le_iSup_of_le j
  exact le_iSup_of_le (show j ∈ Set.Iic (((m : ℤ)+1)-1) from
    Set.mem_Iic.mpr (by have h := Set.mem_Iic.mp hj; omega)) le_rfl

private theorem terminal_packet_next_mass (m : ℕ) (A : Set (SeedPath 3))
    (hA : MeasurableSet[seedPast 3 ((m : ℤ)+1)] A) (s : TerminalPrefix (m+1)) :
    ((biasPathLaw.restrict A).map (frestrictLe (m+1) ∘ originalPairPath)).real {s} =
      ((biasPathLaw.restrict A).map (frestrictLe m ∘ originalPairPath)).real
        {truncatePairHistory (Nat.le_succ m) s} *
        biasInnovationTransitionWeight (historyLast (truncatePairHistory (Nat.le_succ m) s)).1
          (historyLast s) := by
  let p (j : ℕ) := biasPairSeed (j : ℤ)
  let h := truncatePairHistory (Nat.le_succ m) s
  let r := historyLast s
  let f (ω : SeedPath 3) := seedIndicator r (p (m+1) ω)
  have hR : Measurable (p (m+1)) := biasPairSeed_measurable _
  have hM := seedPast_le 3 ((m : ℤ)+1)
  have hPfx := originalPairPrefix_measurable_past m
  have hf : Integrable f biasPathLaw := by
    have he : f = ((p (m+1)) ⁻¹' {r}).indicator (1 : SeedPath 3 → ℝ) := by
      funext w
      by_cases hw : p (m+1) w = r <;> simp [f,seedIndicator,Set.indicator_apply,hw]
    exact he ▸ (integrable_const (1 : ℝ)).indicator (hR (measurableSet_singleton _))
  have hCond : biasPathLaw[f | seedPast 3 ((m : ℤ)+1)] =ᵐ[biasPathLaw] fun w =>
      biasInnovationTransitionMean (p m w).1 (seedIndicator r) := by
    simpa only [f,p,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using
      biasPairSeed_condMean_seedPast ((m : ℤ)+1) (seedIndicator r)
  have hStep := pairPrefix_next_mass (biasPathLaw.restrict A) p m hM hPfx hR h r
    ((condExp_restrict_ae_eq_restrict hM hA hf).trans (ae_restrict_of_ae hCond))
  have hEq : (frestrictLe (m+1) ∘ originalPairPath) ⁻¹' {s} =
      (fun w => (pairPrefix p m w,p (m+1) w)) ⁻¹' {(h,r)} := by
    ext w
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · intro hw
      exact ⟨congrArg (truncatePairHistory (Nat.le_succ m)) hw,congrArg historyLast hw⟩
    · rintro ⟨hw,hw'⟩
      funext i
      have hi := Finset.mem_Iic.mp i.property
      by_cases hj : i.val ≤ m
      · exact congrFun hw ⟨i.val,Finset.mem_Iic.mpr hj⟩
      · have hi' : i.val = m+1 := by omega
        have he : i = ⟨m+1,Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext hi'
        subst i
        exact hw'
  rw [measureReal_def,Measure.map_apply
    ((measurable_frestrictLe (m+1)).comp originalPairPath_measurable) (measurableSet_singleton _),hEq]
  have hMap : Measurable (fun w => (pairPrefix p m w,p (m+1) w)) := (hPfx.mono hM le_rfl).prodMk hR
  rw [measureReal_def,Measure.map_apply hMap (measurableSet_singleton _)] at hStep
  exact hStep

/-- On each protected prefix atom, restriction to older packet observations
changes the entire future protected trajectory law by a single scalar. -/
private theorem terminal_packet_atom_restriction (n : ℕ) (A : Set (SeedPath 3))
    (hA : MeasurableSet[seedPast 3 ((n : ℤ)+1)] A) (s : TerminalPrefix n) :
    let C := (frestrictLe n ∘ originalPairPath) ⁻¹' {s}
    ∃ c : ℝ≥0, (biasPathLaw.restrict (A ∩ C)).map originalPairPath =
      c • (biasPathLaw.restrict C).map originalPairPath := by
  intro C
  let P := biasPathLaw
  let Z := A ∩ C
  let c := Real.toNNReal (P.real Z / P.real C)
  let F (j : ℕ) := frestrictLe j ∘ originalPairPath
  have hF (j : ℕ) : Measurable (F j) := (measurable_frestrictLe j).comp originalPairPath_measurable
  have hC : MeasurableSet[seedPast 3 ((n : ℤ)+1)] C :=
    originalPairPrefix_measurable_past n (measurableSet_singleton _)
  have hc : (c : ℝ)*P.real C = P.real Z := by
    rw [Real.coe_toNNReal _ (div_nonneg measureReal_nonneg measureReal_nonneg)]
    by_cases hz : P.real C = 0
    · have hZ : P.real Z = 0 := le_antisymm
        ((measureReal_mono (Set.inter_subset_right : Z ⊆ C) (measure_ne_top _ _)).trans_eq hz)
        measureReal_nonneg
      simp [hz,hZ]
    · exact div_mul_cancel₀ _ hz
  have hMass (m : ℕ) (hm : n ≤ m) (r : TerminalPrefix m) :
      ((P.restrict Z).map (F m)).real {r} = (c : ℝ)*((P.restrict C).map (F m)).real {r} := by
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [measureReal_def,Measure.map_apply (hF n) (measurableSet_singleton _),
        Measure.restrict_apply ((hF n) (measurableSet_singleton _))]
      by_cases hr : r = s
      · subst r
        change (P (C ∩ Z)).toReal = (c : ℝ)*(P (C ∩ C)).toReal
        rw [Set.inter_eq_right.mpr (Set.inter_subset_right : Z ⊆ C),Set.inter_self]
        exact hc.symm
      · have hdis : Disjoint ((F n) ⁻¹' {r}) C :=
          (Set.disjoint_singleton.2 hr).preimage (F n)
        rw [Set.disjoint_iff_inter_eq_empty.mp
          (hdis.mono_right (Set.inter_subset_right : Z ⊆ C)),Set.disjoint_iff_inter_eq_empty.mp hdis]
        simp
    | succ m hm ih =>
      have hM := terminal_packet_past_mono hm
      rw [terminal_packet_next_mass m Z (hM _ (hA.inter hC)) r,
        terminal_packet_next_mass m C (hM _ hC) r,ih,mul_assoc]
  have hMaps (m : ℕ) (hm : n ≤ m) :
      (P.restrict Z).map (F m) = c • (P.restrict C).map (F m) := by
    apply ext_iff_measureReal_singleton.2
    intro r
    rw [measureReal_nnreal_smul_apply]
    exact hMass m hm r
  refine ⟨c,map_frestrictLe_eq_imp_eq _ _ fun m => ?_⟩
  have hEq (m : ℕ) (hm : n ≤ m) :
      ((P.restrict Z).map originalPairPath).map (frestrictLe m) =
        (c • (P.restrict C).map originalPairPath).map (frestrictLe m) := by
    rw [Measure.map_smul _ (measurable_frestrictLe _).aemeasurable,Measure.map_map (measurable_frestrictLe _) originalPairPath_measurable,
      Measure.map_map (measurable_frestrictLe _) originalPairPath_measurable]
    exact hMaps m hm
  by_cases hm : n ≤ m
  · exact hEq m hm
  · let cut := truncatePairHistory (le_of_not_ge hm)
    have hcut : Measurable cut := Measurable.of_discrete
    have he : (frestrictLe m : (ℕ → BiasInnovationSeed) → TerminalPrefix m) = cut ∘ frestrictLe n := rfl
    rw [he,← Measure.map_map hcut (measurable_frestrictLe _),← Measure.map_map hcut (measurable_frestrictLe _),hEq n le_rfl]

private theorem terminal_coupled_rectangle (d : ℕ) (U : Set (SeedPath 3))
    (D : Set (ℕ → FullBiasCompactState d)) (hU : MeasurableSet U) (hD : MeasurableSet D) :
    fullBiasCoupledPathLaw d (U ×ˢ D) =
      ∫⁻ z, conditionOnPairPath d z D ∂(biasPathLaw.restrict U).map originalPairPath := by
  rw [lintegral_map ((conditionOnPairPath d).measurable_coe hD) originalPairPath_measurable,
    fullBiasCoupledPathLaw,Measure.compProd_apply_prod hU hD]
  rfl

private theorem terminal_coupled_atom_map (d n : ℕ) (A : Set (SeedPath 3))
    (hA : MeasurableSet[seedPast 3 ((n : ℤ)+1)] A) (s : TerminalPrefix n) :
    let C := (frestrictLe n ∘ originalPairPath) ⁻¹' {s}
    let C' := (frestrictLe n ∘ fullPairPath (d := d)) ⁻¹' {s}
    ∃ c : ℝ≥0, ∀ B : Set (ℕ → FullBiasCompactState d), MeasurableSet B →
      ((fullBiasCoupledPathLaw d).restrict ((A ∩ C) ×ˢ B)).map Prod.snd =
        c • (fullBiasPathLaw d).restrict (C' ∩ B) := by
  intro C C'
  let S := (frestrictLe n : (ℕ → BiasInnovationSeed) → TerminalPrefix n) ⁻¹' {s}
  have hS : MeasurableSet S := (measurable_frestrictLe n) (measurableSet_singleton _)
  have hC : MeasurableSet C := originalPairPath_measurable hS
  obtain ⟨c,hc⟩ := terminal_packet_atom_restriction n A hA s
  let P := fullBiasPathLaw d
  let K := conditionOnPairPath d
  let : IsMarkovKernel K := by unfold K conditionOnPairPath; infer_instance
  have hLaw : biasPathLaw.map originalPairPath = P.map fullPairPath := (fullBiasPathLaw_pairSeeds d).symm
  have hKernel (E : Set (ℕ → FullBiasCompactState d)) (hE : MeasurableSet E) :
      (∫⁻ z in S, K z E ∂P.map fullPairPath) = P (C' ∩ E) := by
    have hh := congrArg (fun ν : Measure ((ℕ → BiasInnovationSeed) × (ℕ → FullBiasCompactState d)) =>
      ν (S ×ˢ E)) (compProd_map_condDistrib (μ := P) (fullPairPath_measurable d).aemeasurable aemeasurable_id)
    change (P.map fullPairPath ⊗ₘ K) (S ×ˢ E) = (P.map (fun x => (fullPairPath x,x))) (S ×ˢ E) at hh
    have hG : Measurable (fun x : ℕ → FullBiasCompactState d => (fullPairPath x,x)) :=
      (fullPairPath_measurable d).prodMk measurable_id
    rw [Measure.compProd_apply_prod hS hE,Measure.map_apply hG (hS.prod hE)] at hh
    exact hh
  refine ⟨c,fun B hB => ?_⟩
  ext D hD
  have hE := hD.inter hB
  have heq : (Prod.snd : SeedPath 3 × (ℕ → FullBiasCompactState d) → _) ⁻¹' D ∩
      ((A ∩ C) ×ˢ B) = (A ∩ C) ×ˢ (D ∩ B) := by ext x; exact and_left_comm
  rw [Measure.map_apply measurable_snd hD,Measure.restrict_apply (measurable_snd hD),heq,
    terminal_coupled_rectangle d _ _ ((seedPast_le 3 _ _ hA).inter hC) hE,hc,lintegral_smul_measure]
  have hPull : (biasPathLaw.restrict C).map originalPairPath =
      (biasPathLaw.map originalPairPath).restrict S := (Measure.restrict_map originalPairPath_measurable hS).symm
  rw [hPull,hLaw,hKernel _ hE,Measure.smul_apply,Measure.restrict_apply hD]
  congr 2
  exact Set.inter_left_comm _ _ _

set_option maxHeartbeats 900000 in
/-- Additional observations of the two-sided packet past cannot change a
one-step conditional moment from the stationary full-state trajectory. -/
theorem fullBiasCoupledPast_condExp_snd (d n : ℕ) {f g : (ℕ → FullBiasCompactState d) → ℝ}
    (hfM : Measurable f) (hf : Integrable f (fullBiasPathLaw d))
    (hg : Measurable[fullBiasHistorySigma d n] g)
    (hCond : (fullBiasPathLaw d)[f | fullBiasHistorySigma d n] =ᵐ[fullBiasPathLaw d] g) :
    (fullBiasCoupledPathLaw d)[fun w => f w.2 | fullBiasCoupledPast d n] =ᵐ[fullBiasCoupledPathLaw d]
      fun w => g w.2 := by
  classical
  let P := fullBiasCoupledPathLaw d
  let ν := fullBiasPathLaw d
  let gm := g ∘ (Prod.snd : SeedPath 3 × (ℕ → FullBiasCompactState d) → _)
  let fm := f ∘ (Prod.snd : SeedPath 3 × (ℕ → FullBiasCompactState d) → _)
  have hgI : Integrable g ν := integrable_condExp.congr hCond
  have hSnd := fullBiasCoupledPathLaw_snd d
  have hgm : Integrable gm P := hSnd.integrable_comp_of_integrable hgI
  have hfm : Integrable fm P := hSnd.integrable_comp_of_integrable hf
  have hN := fullBiasHistorySigma_le d n
  have hM := fullBiasCoupledPast_le d n
  have hPred : Measurable[fullBiasCoupledPast d n] gm := hg.comp (@measurable_snd _ _
    (seedPast 3 ((n : ℤ)+1)) (fullBiasHistorySigma d n))
  have hRect (A : Set (SeedPath 3)) (B : Set (ℕ → FullBiasCompactState d))
      (hA : MeasurableSet[seedPast 3 ((n : ℤ)+1)] A) (hB : MeasurableSet[fullBiasHistorySigma d n] B) :
      ∫ w in A ×ˢ B, gm w ∂P = ∫ w in A ×ˢ B, fm w ∂P := by
    let C (s : TerminalPrefix n) := (frestrictLe n ∘ originalPairPath) ⁻¹' {s}
    let C' (s : TerminalPrefix n) := (frestrictLe n ∘ fullPairPath (d := d)) ⁻¹' {s}
    let E (s : TerminalPrefix n) := (A ∩ C s) ×ˢ B
    have hE (s : TerminalPrefix n) : MeasurableSet (E s) :=
      ((seedPast_le 3 _ _ hA).inter (((measurable_frestrictLe n).comp originalPairPath_measurable)
        (measurableSet_singleton _))).prod (hN _ hB)
    have hDisj : Pairwise fun i j => Disjoint (E i) (E j) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun w hi hj => hij ?_
      exact (Set.mem_singleton_iff.mp hi.1.2).symm.trans (Set.mem_singleton_iff.mp hj.1.2)
    have hUnion : A ×ˢ B = ⋃ s, E s := by
      ext w
      constructor
      · intro hw
        exact Set.mem_iUnion.2 ⟨_,⟨⟨hw.1,rfl⟩,hw.2⟩⟩
      · intro hw
        obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hw
        exact ⟨hi.1.1,hi.2⟩
    rw [hUnion,integral_iUnion hE hDisj hgm.integrableOn,integral_iUnion hE hDisj hfm.integrableOn]
    apply tsum_congr
    intro s
    obtain ⟨c,hLaw⟩ := terminal_coupled_atom_map d n A hA s
    have hSlice := hLaw B (hN _ hB)
    have hH : MeasurableSet[fullBiasHistorySigma d n] (C' s ∩ B) :=
      ((fullPairPath_prefix_measurable d n) (measurableSet_singleton _)).inter hB
    have hG := integral_map (μ := P.restrict (E s)) measurable_snd.aemeasurable
      (hg.mono hN le_rfl).aestronglyMeasurable
    have hF := integral_map (μ := P.restrict (E s)) measurable_snd.aemeasurable hfM.aestronglyMeasurable
    change ((P.restrict (E s)).map Prod.snd) = (c : ℝ≥0∞) • ν.restrict (C' s ∩ B) at hSlice
    rw [hSlice,integral_smul_measure] at hG hF
    have he : ∫ z in C' s ∩ B, g z ∂ν = ∫ z in C' s ∩ B, f z ∂ν :=
      (integral_congr_ae (ae_restrict_of_ae hCond.symm)).trans (setIntegral_condExp hN hf hH)
    exact hG.symm.trans ((congrArg (fun x : ℝ => (c : ℝ≥0∞).toReal • x) he).trans hF)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hM hfm (fun _ _ _ => hgm.integrableOn)
    (fun S hS _ => ?_) hPred.stronglyMeasurable.aestronglyMeasurable).symm
  have hU : ∫ w, gm w ∂P = ∫ w, fm w ∂P := by
    simpa only [Set.univ_prod_univ,setIntegral_univ] using hRect Set.univ Set.univ .univ .univ
  induction S, hS using MeasurableSpace.induction_on_inter
    (@generateFrom_prod _ _ (seedPast 3 ((n : ℤ)+1)) (fullBiasHistorySigma d n)).symm
    (@isPiSystem_prod _ _ (seedPast 3 ((n : ℤ)+1)) (fullBiasHistorySigma d n)) with
  | empty => simp
  | basic S hS =>
      obtain ⟨A,hA,B,hB,rfl⟩ := hS
      exact hRect A B hA hB
  | compl S hS ih => rw [setIntegral_compl (hM _ hS) hgm,setIntegral_compl (hM _ hS) hfm,
      hU,ih (measure_lt_top _ _)]
  | iUnion S hDisj hS ih =>
      rw [integral_iUnion (fun i => hM _ (hS i)) hDisj hgm.integrableOn,
        integral_iUnion (fun i => hM _ (hS i)) hDisj hfm.integrableOn]
      exact tsum_congr fun i => ih i (measure_lt_top _ _)

end
end PoetFormal.DCC

