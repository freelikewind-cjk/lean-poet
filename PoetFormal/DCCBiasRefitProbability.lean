import PoetFormal.DCCBiasRefitRuns

/-! Both separating histories occur in the same sample. Independent
blocks of reset seeds give an explicit bound for absence of the pair. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

/-- Samples are indexed from one. A block has two runs of length len,
whose signs are false followed by true. -/
def biasPairedRunStart (len block : ℕ) : ℕ := 1+2*len*block

def biasResetHistoryHit {len : ℕ} (start : ℕ) (sign : Fin len → Bool) : Set (SeedPath 3) :=
  ⋂ i : Fin len, (fun ω : SeedPath 3 => ω ((start+i.val : ℕ) : ℤ)) ⁻¹' {biasResetPacket (sign i)}

def biasPairedRunHit (len block : ℕ) : Set (SeedPath 3) :=
  biasResetHistoryHit (biasPairedRunStart len block) (fun i : Fin (2*len) => decide (len ≤ i.val))

def biasPairedRunMiss (len blocks : ℕ) : Set (SeedPath 3) :=
  ⋂ k : Fin blocks, (biasPairedRunHit len k.val)ᶜ

def biasPairedRunProbability (len : ℕ) : ℝ≥0∞ :=
  ∏ i : Fin (2*len), biasSeedLaw {biasResetPacket (decide (len ≤ i.val))}

theorem biasPairedRunProbability_pos (len : ℕ) : 0 < biasPairedRunProbability len := by
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => (biasResetPacket_mass_pos _).ne')

private theorem biasPairedRunHit_measurable_from (len block : ℕ) {M : MeasurableSpace (SeedPath 3)}
    (h : ∀ i : Fin (2*len),
      Measurable[M] (fun ω : SeedPath 3 => ω ((biasPairedRunStart len block+i.val : ℕ) : ℤ))) :
    MeasurableSet[M] (biasPairedRunHit len block) :=
  MeasurableSet.iInter fun i => h i (measurableSet_singleton _)

theorem biasResetHistoryHit_measure {len : ℕ} (start : ℕ) (sign : Fin len → Bool) :
    biasPathLaw (biasResetHistoryHit start sign) = ∏ i, biasSeedLaw {biasResetPacket (sign i)} := by
  let t (i : Fin len) : ℤ := ((start+i.val : ℕ) : ℤ)
  have ht : Function.Injective t := by
    intro i j hij
    apply Fin.ext
    dsimp [t] at hij
    omega
  let B (i : Fin len) : Set (CopySeed 3) := {biasResetPacket (sign i)}
  let E (i : Fin len) := (fun ω : SeedPath 3 => ω (t i)) ⁻¹' B i
  have hM (i : Fin len) : MeasurableSet[MeasurableSpace.comap
      (fun ω : SeedPath 3 => ω (t i)) inferInstance] (E i) :=
    ⟨B i,measurableSet_singleton _,rfl⟩
  have hInd := (IIDSourceProcess.independent biasSeedLaw).precomp ht
  have h := hInd.meas_iInter hM
  change (IIDSourceProcess.law biasSeedLaw) (⋂ i, E i) = _ at h
  change (IIDSourceProcess.law biasSeedLaw) (⋂ i, E i) = ∏ i, biasSeedLaw (B i)
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  change (IIDSourceProcess.law biasSeedLaw) ((fun ω : SeedPath 3 => ω (t i)) ⁻¹' B i) = _
  rw [← Measure.map_apply (measurable_pi_apply (t i)) (show MeasurableSet (B i) from measurableSet_singleton _),
    IIDSourceProcess.eval_law]

theorem biasPairedRunHit_measure (len block : ℕ) :
    biasPathLaw (biasPairedRunHit len block) = biasPairedRunProbability len :=
  biasResetHistoryHit_measure (biasPairedRunStart len block) (fun i : Fin (2*len) => decide (len ≤ i.val))

theorem biasPairedRunProbability_le_one (len : ℕ) : biasPairedRunProbability len ≤ 1 := by
  rw [← biasPairedRunHit_measure len 0]
  exact prob_le_one

private theorem biasPairedRunMiss_succ (len m : ℕ) :
    biasPairedRunMiss len (m+1) = biasPairedRunMiss len m ∩ (biasPairedRunHit len m)ᶜ := by
  ext ω
  simp only [biasPairedRunMiss,Set.mem_iInter,Set.mem_inter_iff,Set.mem_compl_iff]
  constructor
  · intro h
    exact ⟨fun k => h k.castSucc,h (Fin.last m)⟩
  · rintro ⟨hf,hl⟩ k
    by_cases hk : k.val < m
    · exact hf ⟨k.val,hk⟩
    · have he : k.val = m := by omega
      simpa only [he] using hl

private theorem biasPairedRunMiss_measurable_past (len blocks : ℕ) :
    MeasurableSet[seedPast 3 ((biasPairedRunStart len blocks : ℕ) : ℤ)]
      (biasPairedRunMiss len blocks) := by
  unfold biasPairedRunMiss
  refine MeasurableSet.iInter fun k => (biasPairedRunHit_measurable_from len k.val (fun i => ?_)).compl
  apply measurable_iff_comap_le.mpr
  let t : ℤ := ((biasPairedRunStart len k.val+i.val : ℕ) : ℤ)
  have hk := Nat.mul_le_mul_left (2*len) (Nat.succ_le_of_lt k.isLt)
  rw [Nat.mul_succ] at hk
  have hNat : biasPairedRunStart len k.val + i.val < biasPairedRunStart len blocks := by
    unfold biasPairedRunStart
    have hi := i.isLt
    omega
  have ht : t ≤ ((biasPairedRunStart len blocks : ℕ) : ℤ)-1 := by
    apply Int.le_sub_one_iff.mpr
    dsimp only [t]
    exact_mod_cast hNat
  exact le_iSup_of_le t (le_iSup_of_le (Set.mem_Iic.mpr ht) le_rfl)

private theorem biasPairedRunHit_measurable_future (len block : ℕ) :
    MeasurableSet[Mixing.futureSigma (fun t (ω : SeedPath 3) => ω t)
      ((biasPairedRunStart len block : ℕ) : ℤ)] (biasPairedRunHit len block) := by
  refine biasPairedRunHit_measurable_from len block (fun i => ?_)
  apply measurable_iff_comap_le.mpr
  let t : ℤ := ((biasPairedRunStart len block+i.val : ℕ) : ℤ)
  have ht : ((biasPairedRunStart len block : ℕ) : ℤ) ≤ t := by dsimp [t]; omega
  exact le_iSup_of_le t (le_iSup_of_le (Set.mem_Ici.mpr ht) le_rfl)

private theorem biasPairedRunHit_measurable (len block : ℕ) :
    MeasurableSet (biasPairedRunHit len block) :=
  biasPairedRunHit_measurable_from len block (fun _ => measurable_pi_apply _)

theorem biasPairedRunMiss_measure (len m : ℕ) :
    biasPathLaw (biasPairedRunMiss len m) = (1-biasPairedRunProbability len)^m := by
  induction m with
  | zero => simp [biasPairedRunMiss]
  | succ m ih =>
    rw [biasPairedRunMiss_succ]
    let t : ℤ := ((biasPairedRunStart len m : ℕ) : ℤ)
    have hD : Disjoint (Set.Iic (t-1)) (Set.Ici t) := by
      rw [Set.disjoint_left]
      intro x hx hy
      change x ≤ t-1 at hx
      change t ≤ x at hy
      omega
    have hI := indep_iSup_of_disjoint (fun s : ℤ =>
      (measurable_pi_apply (X := fun _ : ℤ => CopySeed 3) s).comap_le)
      (IIDSourceProcess.independent biasSeedLaw) hD
    have hp := (hI.indepSet_of_measurableSet (biasPairedRunMiss_measurable_past len m)
      (biasPairedRunHit_measurable_future len m).compl).measure_inter_eq_mul
    change biasPathLaw (_ ∩ _) = biasPathLaw (biasPairedRunMiss len m)*
      biasPathLaw (biasPairedRunHit len m)ᶜ at hp
    rw [hp,ih,measure_compl (biasPairedRunHit_measurable len m) (measure_ne_top _ _),
      measure_univ,biasPairedRunHit_measure,pow_succ]

private theorem biasPairedRunMiss_measurable (len m : ℕ) : MeasurableSet (biasPairedRunMiss len m) :=
  MeasurableSet.iInter fun k : Fin m => (biasPairedRunHit_measurable len k.val).compl

theorem biasPairedRunHit_has_runs {len block : ℕ} (hLen : 0 < len) {ω : SeedPath 3}
    (hHit : ω ∈ biasPairedRunHit len block) (positive : Bool) (k : ℕ) (hk : k < len) :
    biasShockPath ((biasPairedRunStart len block+(if positive then len else 0)+k : ℕ) : ℤ) ω =
      biasInnovation positive true false := by
  apply biasShock_at_resetPacket
  have h := Set.mem_iInter.mp hHit
  cases positive
  · let j : Fin (2*len) := ⟨k,by omega⟩
    have hJ := h j
    change ω ((biasPairedRunStart len block+k : ℕ) : ℤ) =
      biasResetPacket (decide (len ≤ k)) at hJ
    simpa [Nat.not_le.mpr hk] using hJ
  · let j : Fin (2*len) := ⟨len+k,by omega⟩
    have hJ := h j
    change ω ((biasPairedRunStart len block+(len+k) : ℕ) : ℤ) =
      biasResetPacket (decide (len ≤ len+k)) at hJ
    simpa [Nat.add_assoc] using hJ

/-- Bound on simultaneous forecast accuracy after any warm-up period.
The fitted parameters may depend on the entire sample or on additional
assets. The exceptional set controls the estimated inputs and is charged
only once, independently of the number of separating blocks. -/
theorem biasDccRefit_full_simplex_accuracy_bound_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw)
    (fit : Ω → DCCInputs 2) (F : Ω → ℕ → Matrix (Fin 2) (Fin 2) ℝ) (bad : Set Ω)
    {len m warmup horizon : ℕ} (hlen : 0 < len)
    (hWindow : warmup+biasPairedRunStart len m ≤ horizon)
    {δ ε gap : ℝ} (hSmall : 6*(999999/1000000 : ℝ)^len+δ ≤ 1/160000000)
    (hGap : ε+gap ≤ 1/4000)
    (hFit : ∀ ω ∉ bad, let d := fit ω; 0 ≤ d.a ∧ 0 ≤ d.b ∧ d.a+d.b ≤ 1 ∧
      ‖d.target-biasDccTarget (425/3208)‖ ≤ δ ∧ ‖d.initial‖ ≤ 3 ∧
      (∀ i, (1/25 : ℝ) ≤ d.initial i i) ∧ (∀ t, d.shock t = biasShockPath t (path ω)))
    (hClose : ∀ ω ∉ bad, ∀ t : ℕ, warmup < t → t ≤ horizon →
      ‖F ω t-conditionalCovariance (fun _ => 1) (rawState (fit ω) t)‖ ≤ ε) :
    μ.real {ω | ∀ t : ℕ, warmup < t → t ≤ horizon → ‖F ω t-biasTrueCovariance t (path ω)‖ < gap} ≤
      ((1-biasPairedRunProbability len)^m).toReal + μ.real bad := by
  let shift (p : SeedPath 3) (t : ℤ) := p (t+(warmup : ℤ))
  have hShift : MeasurePreserving shift biasPathLaw biasPathLaw :=
    ⟨by unfold shift; fun_prop, IIDSourceProcess.shift_law biasSeedLaw warmup⟩
  let miss := (shift ∘ path) ⁻¹' biasPairedRunMiss len m
  have hMiss : μ.real miss = ((1-biasPairedRunProbability len)^m).toReal := by
    unfold miss
    rw [(hShift.comp hLaw).measureReal_preimage (biasPairedRunMiss_measurable len m).nullMeasurableSet,
      measureReal_def, biasPairedRunMiss_measure]
  refine (measureReal_mono (s₂ := miss ∪ bad) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (le_of_eq hMiss) le_rfl))
  intro ω hω
  by_contra! hOutside
  have hNoMiss : shift (path ω) ∉ biasPairedRunMiss len m := fun h => hOutside (Or.inl h)
  have hNoBad : ω ∉ bad := fun h => hOutside (Or.inr h)
  have hFound : ∃ k : Fin m, shift (path ω) ∈ biasPairedRunHit len k.val := by
    simpa only [biasPairedRunMiss, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not] using hNoMiss
  obtain ⟨k,hHit⟩ := hFound
  obtain ⟨ha,hb,hab,hS,hI,hId,hShock⟩ := hFit ω hNoBad
  let start := warmup+biasPairedRunStart len k.val
  have hRun (positive : Bool) (j : ℕ) (hj : j < len) :
      (fit ω).shock (start+(if positive then len else 0)+j) = biasInnovation positive true false := by
    rw [hShock]
    let i : Fin (2*len) := ⟨(if positive then len else 0)+j, by cases positive <;> simp <;> omega⟩
    have hPkt := Set.mem_iInter.mp hHit i
    change (shift (path ω)) ((biasPairedRunStart len k.val+i.val : ℕ) : ℤ) =
      biasResetPacket (decide (len ≤ i.val)) at hPkt
    have hSign : decide (len ≤ i.val) = positive := by
      cases positive <;> simp [i, Nat.not_le.mpr hj]
    rw [hSign] at hPkt
    apply biasShock_at_resetPacket
    have hTime : ((biasPairedRunStart len k.val+i.val : ℕ) : ℤ)+(warmup : ℤ) =
        ((start+(if positive then len else 0)+j : ℕ) : ℤ) := by
      cases positive <;> simp [i, start, Nat.cast_add] <;> ring
    change path ω (((biasPairedRunStart len k.val+i.val : ℕ) : ℤ)+(warmup : ℤ)) = _ at hPkt
    rwa [hTime] at hPkt
  obtain ⟨t,ht,hEnd,hMissErr⟩ := biasDccRefit_paired_runs_gap_full_simplex (fit ω) (path ω)
    ha hb hab hS hI hId hShock hlen hSmall start hRun
  have ht₀ : warmup < t := by
    dsimp [start, biasPairedRunStart] at ht
    omega
  have hk := Nat.mul_le_mul_left (2*len) (Nat.succ_le_of_lt k.isLt)
  rw [Nat.mul_succ] at hk
  have ht₁ : t ≤ horizon := by
    dsimp [start, biasPairedRunStart] at hEnd hWindow
    omega
  have hApprox := hClose ω hNoBad t ht₀ ht₁
  have hGood := hω t ht₀ ht₁
  let R := conditionalCovariance (fun _ => 1) (rawState (fit ω) t)
  let V := biasTrueCovariance t (path ω)
  have hTri := norm_add_le (R-F ω t) (F ω t-V)
  rw [sub_add_sub_cancel, norm_sub_rev R (F ω t)] at hTri
  change (1/4000 : ℝ) ≤ ‖R-V‖ at hMissErr
  linarith only [hMissErr,hTri,hApprox,hGood,hGap]

/-- The residual block uses the adaptive soft-threshold target and permits
the fitted coefficients and initialization to depend on the same sample. -/
def biasRefittedResidualBlock (n : ℕ) (ω : SeedPath 3) (a b c rate : ℝ)
    (initial : Matrix (Fin 2) (Fin 2) ℝ) : DCCVolatilityBlock 2 :=
  dccBlockFromGarch (biasGarchInput ω) a b
    (standardizedResidualTarget (biasGarchInput ω) n c rate) initial

theorem biasRefittedResidualBlock_covariance (n : ℕ) (ω : SeedPath 3) (a b c rate : ℝ)
    (initial : Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) :
    (biasRefittedResidualBlock n ω a b c rate initial).covariance t = conditionalCovariance (fun _ => 1)
      (rawState (biasRefittedResidualBlock n ω a b c rate initial).inputs t) := by
  have hStd : (biasGarchInput ω).stdev (t : ℤ) = fun _ => 1 := by
    funext i
    simp [MarginalGarchInputs.stdev,biasGarchInput]
  simp only [biasRefittedResidualBlock,DCCVolatilityBlock.covariance,dccBlockFromGarch,hStd]

private theorem biasPairedRun_end_le {len m : ℕ} (k : Fin m) (positive : Bool) :
    biasPairedRunStart len k.val + (if positive then len else 0) + len ≤
      biasPairedRunStart len m := by
  have hk := Nat.mul_le_mul_left (2*len) (Nat.succ_le_of_lt k.isLt)
  rw [Nat.mul_succ] at hk
  cases positive <;> simp only [Bool.false_eq_true,ite_false,ite_true,biasPairedRunStart] <;> omega

set_option maxHeartbeats 600000 in
/-- Finite-sample probability that all fitted correlations are accurate,
including the prediction made after seeing observation n. -/
theorem biasDccRefit_sample_max_gap_tail {len m n : ℕ} (hlen : 0 < len) (hn : 0 < n)
    (hWindow : biasPairedRunStart len m ≤ n+1)
    (a b C : SeedPath 3 → ℝ) (initial : SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    {B Cmax rate δ : ℝ} (hB₁ : B < 1) (hδ : 0 < δ)
    (hSmall : 6*B^len+2*δ ≤ 1/160000000) (hr : 0 ≤ rate) (hThreshold : 8*Cmax*rate ≤ δ)
    (hC : ∀ ω, 0 ≤ C ω ∧ C ω ≤ Cmax)
    (hFit : ∀ ω, 0 ≤ a ω ∧ 0 ≤ b ω ∧ a ω+b ω ≤ 1 ∧ b ω ≤ B ∧ ‖initial ω‖ ≤ 3) :
    biasPathLaw.real {ω | ∀ t : ℕ, 0 < t → t ≤ n+1 →
      ‖(biasRefittedResidualBlock n ω (a ω) (b ω) (C ω) rate (initial ω)).covariance t -
        biasTrueCovariance t ω‖ < 1/4000} ≤
      ((1-biasPairedRunProbability len)^m).toReal + 1088/((n : ℝ)*δ^2) := by
  let E : Set (SeedPath 3) := {ω | δ <
    ‖standardizedShockTarget (biasGarchInput ω) n-biasDccTarget (425/3208)‖}
  have hMiss : biasPathLaw.real (biasPairedRunMiss len m) =
      ((1-biasPairedRunProbability len)^m).toReal := by
    rw [measureReal_def,biasPairedRunMiss_measure]
  have hTail : biasPathLaw.real E ≤ 1088/((n : ℝ)*δ^2) := biasSampleTarget_opNorm_tail hn hδ
  refine (measureReal_mono (s₂ := biasPairedRunMiss len m ∪ E) ?_ (measure_ne_top _ _)).trans ?_
  · intro ω hω
    by_contra hBad
    have hMiss' : ω ∉ biasPairedRunMiss len m := fun h => hBad (Or.inl h)
    have hE : ω ∉ E := fun h => hBad (Or.inr h)
    have hFound : ∃ k : Fin m, ω ∈ biasPairedRunHit len k.val := by
      simpa only [biasPairedRunMiss,Set.mem_iInter,Set.mem_compl_iff,not_forall,not_not] using hMiss'
    obtain ⟨k,hHit⟩ := hFound
    obtain ⟨ha,hb,hAB,hB,hI⟩ := hFit ω
    let block := biasRefittedResidualBlock n ω (a ω) (b ω) (C ω) rate (initial ω)
    let W := standardizedShockTarget (biasGarchInput ω) n
    let S := standardizedResidualTarget (biasGarchInput ω) n (C ω) rate
    have hW : ‖W-biasDccTarget (425/3208)‖ ≤ δ := le_of_not_gt hE
    have hS : ‖S-biasDccTarget (425/3208)‖ ≤ 2*δ := by
      rw [← sub_add_sub_cancel S W (biasDccTarget (425/3208))]
      have hThreshold' : 8*C ω*rate ≤ δ :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC ω).2 (by norm_num)) hr).trans hThreshold
      have hSW : ‖S-W‖ ≤ δ := (biasResidualTarget_threshold_error_le n ω (hC ω).1 hr).trans hThreshold'
      exact (norm_add_le _ _).trans ((add_le_add hSW hW).trans_eq (by ring))
    have hShock (t : ℕ) : block.inputs.shock t = biasShockPath t ω := biasGarchInput_standardized ω t
    let start (positive : Bool) := biasPairedRunStart len k.val + (if positive then len else 0)
    have hRuns (positive : Bool) (i : ℕ) (hi : i < len) :
        block.inputs.shock (start positive+i) = biasInnovation positive true false := by
      rw [hShock]
      exact biasPairedRunHit_has_runs hlen hHit positive i hi
    obtain ⟨positive,hGap⟩ := biasDccRefit_two_runs_gap block.inputs ω ha hb hAB hB hB₁
      hS hI hShock hlen hSmall start hRuns
    let t := start positive+len
    have ht : 0 < t := by dsimp [t,start,biasPairedRunStart]; omega
    have ht' : t ≤ n+1 := (biasPairedRun_end_le (len := len) k positive).trans hWindow
    have hGood : ‖block.covariance t-biasTrueCovariance (t : ℤ) ω‖ < 1/4000 := hω t ht ht'
    have hCov : block.covariance t = conditionalCovariance (fun _ => 1) (rawState block.inputs t) :=
      biasRefittedResidualBlock_covariance n ω (a ω) (b ω) (C ω) rate (initial ω) t
    rw [hCov] at hGood
    exact (not_lt_of_ge hGap) hGood
  · exact (measureReal_union_le _ _).trans (add_le_add (le_of_eq hMiss) hTail)

set_option maxHeartbeats 600000 in
/-- The probability of accurate prediction at every sample time goes to
zero, even when the same sample is used to choose both DCC coefficients. -/
theorem biasDccRefit_sample_max_gap_probability_tendsto_zero
    (a b C : ℕ → SeedPath 3 → ℝ) (initial : ℕ → SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (rate : ℕ → ℝ) {B Cmax : ℝ} (hB₀ : 0 ≤ B) (hB₁ : B < 1)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hFit : ∀ n ω,
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖initial n ω‖ ≤ 3) :
    Tendsto (fun (n : ℕ) => biasPathLaw.real {ω | ∀ t : ℕ, 0 < t → t ≤ n+1 →
      ‖(biasRefittedResidualBlock n ω (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance t -
        biasTrueCovariance t ω‖ < 1/4000}) atTop (𝓝 0) := by
  let δ : ℝ := 1/640000000
  have hδ : 0 < δ := by norm_num [δ]
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one hB₀ hB₁
  obtain ⟨len,hlen,hLength⟩ : ∃ len : ℕ, 0 < len ∧ B^len < (1/1920000000 : ℝ) := by
    have hv : ∀ᶠ len : ℕ in atTop, B^len < (1/1920000000 : ℝ) :=
      hPow (Iio_mem_nhds (by norm_num))
    exact ((eventually_gt_atTop (0 : ℕ)).and hv).exists
  have hSmall : 6*B^len+2*δ ≤ 1/160000000 := by dsimp [δ]; linarith only [hLength]
  let m (n : ℕ) := n/(2*len)
  have hD : 0 < 2*len := by omega
  have hWindow (n : ℕ) : biasPairedRunStart len (m n) ≤ n+1 := by
    have h := Nat.mul_div_le n (2*len)
    dsimp [biasPairedRunStart,m]
    omega
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun j => ⟨j*(2*len),fun n hn => ?_⟩
    exact (Nat.le_div_iff_mul_le hD).mpr hn
  let q : ℝ≥0∞ := 1-biasPairedRunProbability len
  have hq : q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (biasPairedRunProbability_pos len).ne'
  have hqreal : q.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal
      (hq.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hq
  have hMissLim : Tendsto (fun n => (q^m n).toReal) atTop (𝓝 0) := by
    simp only [ENNReal.toReal_pow]
    change Tendsto ((fun k : ℕ => q.toReal^k) ∘ m) atTop (𝓝 0)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hqreal).comp hm
  have hTailLim : Tendsto (fun (n : ℕ) => 1088/((n : ℝ)*δ^2)) atTop (𝓝 0) := by
    simpa only [div_div,zero_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (1088 : ℝ)).div_const (δ^2)
  have hMul : Tendsto (fun n => 8*Cmax*rate n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 8*Cmax)).mul hRate
  have hLim := hMissLim.add hTailLim
  rw [zero_add] at hLim
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hLim
  filter_upwards [hMul (Iio_mem_nhds hδ),eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  exact biasDccRefit_sample_max_gap_tail hlen hn₀ (hWindow n) (a n) (b n) (C n) (initial n)
    hB₁ hδ hSmall (hr n) (le_of_lt hn) (hC n) (hFit n)

/-- On the original residual recursion with known unit marginal variances,
some prediction has operator-norm error at least 1/4000 with probability
tending to one, uniformly over choices of the shared fitting rule. -/
theorem biasDccRefit_error_at_some_sample_time_probability_tendsto_one
    (a b C : ℕ → SeedPath 3 → ℝ) (initial : ℕ → SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (rate : ℕ → ℝ) {B Cmax : ℝ} (hB₀ : 0 ≤ B) (hB₁ : B < 1)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hFit : ∀ n ω,
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖initial n ω‖ ≤ 3) :
    Tendsto (fun (n : ℕ) => biasPathLaw.real {ω | ∃ t : ℕ, 0 < t ∧ t ≤ n+1 ∧ (1/4000 : ℝ) ≤
      ‖(biasRefittedResidualBlock n ω (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance t -
        biasTrueCovariance t ω‖}) atTop (𝓝 1) := by
  let G (n : ℕ) : Set (SeedPath 3) := {ω | ∀ t : ℕ, 0 < t → t ≤ n+1 →
    ‖(biasRefittedResidualBlock n ω (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance t -
      biasTrueCovariance t ω‖ < 1/4000}
  have hG : Tendsto (fun n => biasPathLaw.real (G n)) atTop (𝓝 0) :=
    biasDccRefit_sample_max_gap_probability_tendsto_zero a b C initial rate hB₀ hB₁ hr hRate hC hFit
  have hLower (n : ℕ) : 1-biasPathLaw.real (G n) ≤ biasPathLaw.real (G n)ᶜ := by
    have h := measureReal_union_le (μ := biasPathLaw) (G n) (G n)ᶜ
    rw [Set.union_compl_self,probReal_univ] at h
    linarith only [h]
  have hLim : Tendsto (fun n => biasPathLaw.real (G n)ᶜ) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hLower
      (fun _ => measureReal_le_one)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hG
  have hSet (n : ℕ) : (G n)ᶜ = {ω | ∃ t : ℕ, 0 < t ∧ t ≤ n+1 ∧ (1/4000 : ℝ) ≤
      ‖(biasRefittedResidualBlock n ω (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance t -
        biasTrueCovariance t ω‖} := by
    ext ω
    simp only [G,Set.mem_compl_iff,Set.mem_ofPred_eq,not_forall,not_lt,exists_prop]
  simpa only [hSet] using hLim

end
end PoetFormal.DCC
