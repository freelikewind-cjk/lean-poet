import PoetFormal.DynamicMatrixFactorTIPUPResult
import PoetFormal.MeasurableCompactMinimizer

/-! Measurable global minimizers of the actual second-stage objectives.
The zero-lag sample Gram matrix supplies coercivity whenever its determinant
and the determinant of the regression-moment matrix are nonzero. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Matrix Matrix.Norms.Frobenius BigOperators Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Pair" => M₂ × M₂
local notation "CriterionData" => M₄ × M₄ × M₄

private def paperSampleMatrix (x : ℕ → Fin 4 → ℝ) (T : ℕ) : Matrix (Fin 4) (Fin T) ℝ :=
  Matrix.of fun i s => x (s.val+1) i

theorem paperLagMoment_zero_gram (x : ℕ → Fin 4 → ℝ) (T : ℕ) :
    paperLagMoment x T 0 = (T : ℝ)⁻¹ • (paperSampleMatrix x T*(paperSampleMatrix x T)ᵀ) := by
  ext i j
  simp only [paperLagMoment,Nat.sub_zero,Nat.add_zero,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Matrix.vecMulVec_apply,Matrix.mul_apply,Matrix.transpose_apply,paperSampleMatrix,Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => x (t+1) i*x (t+1) j) T]

/-- The Gram factor of the actual sample gives a coercivity bound for the
inverse-Gram loss, on all samples where the Gram matrix is invertible. -/
theorem paperGram_inverseWeighted_energy (x : ℕ → Fin 4 → ℝ) (T : ℕ) (A : M₄)
    (hM : IsUnit (paperLagMoment x T 0).det) :
    let M := paperLagMoment x T 0
    let X := paperSampleMatrix x T
    let c : ℝ := (T : ℝ)⁻¹
    0 ≤ (A*M⁻¹*Aᵀ).trace ∧ ‖A‖^2 ≤ (c*‖X‖^2)*(A*M⁻¹*Aᵀ).trace := by
  let M := paperLagMoment x T 0
  let X := paperSampleMatrix x T
  let c : ℝ := (T : ℝ)⁻¹
  let Z := A*M⁻¹
  let H := Z*X
  have hGram : M = c • (X*Xᵀ) := paperLagMoment_zero_gram x T
  have hc : 0 ≤ c := by positivity
  have hA : A = c • (H*Xᵀ) := by
    have hZ : Z*M = A := by
      simp only [Z,Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul _ hM,Matrix.mul_one]
    rw [hGram,Matrix.mul_smul,← Matrix.mul_assoc] at hZ
    exact hZ.symm
  have hTrace : (A*M⁻¹*Aᵀ).trace = c*‖H‖^2 := by
    change (Z*Aᵀ).trace = _
    have he : Aᵀ = c • (X*Hᵀ) := by rw [hA,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose]
    rw [he,Matrix.mul_smul,← Matrix.mul_assoc,Matrix.trace_smul,smul_eq_mul]
    change c*(H*Hᵀ).trace = _
    rw [show (H*Hᵀ).trace = ‖H‖^2 by
      simpa only [Matrix.transpose_transpose,matrixFrobenius_eq_norm,Matrix.frobenius_norm_transpose] using
        trace_transpose_mul_eq_energy Hᵀ]
  have hNorm : ‖A‖ ≤ c*(‖H‖*‖X‖) := by
    rw [hA,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    have hMul := Matrix.frobenius_norm_mul H Xᵀ
    rw [Matrix.frobenius_norm_transpose] at hMul
    exact mul_le_mul_of_nonneg_left hMul hc
  refine ⟨?_,?_⟩
  · change 0 ≤ (A*M⁻¹*Aᵀ).trace
    rw [hTrace]
    exact mul_nonneg hc (sq_nonneg _)
  · change ‖A‖^2 ≤ (c*‖X‖^2)*(A*M⁻¹*Aᵀ).trace
    rw [hTrace]
    calc
      _ ≤ (c*(‖H‖*‖X‖))^2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
      _ = _ := by ring

private def coefficientCompactSet (n : ℕ) : Set Pair := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ n}

private theorem coefficientCompactSet_isCompact (n : ℕ) : IsCompact (coefficientCompactSet n) := by
  have hs : IsClosed (coefficientCompactSet n) :=
    (isClosed_eq continuous_fst.norm continuous_const).inter (isClosed_le continuous_snd.norm continuous_const)
  refine (isCompact_closedBall (0 : Pair) (1+(n : ℝ))).of_isClosed_subset hs ?_
  intro p hp
  change ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ n at hp
  rw [Metric.mem_closedBall,dist_zero_right,norm_prod_le_iff]
  exact ⟨by linarith only [hp.1,show (0 : ℝ) ≤ n from Nat.cast_nonneg n],by linarith only [hp.2]⟩

private theorem coefficientCompactSet_nonempty (n : ℕ) : (coefficientCompactSet n).Nonempty :=
  ⟨(leftTransition,0),norm_left_of_normalized _ leftTransition_normalized,
    by simp⟩

private def coefficientLoss (d : CriterionData) (p : Pair) : ℝ :=
  sampleProjectionLoss d.1 d.2.1 d.2.2 (transitionOfPair p.1 p.2)

private theorem coefficientLoss_continuous (d : CriterionData) : Continuous (coefficientLoss d) := by
  have hB : Continuous (fun p : Pair => transitionOfPair p.1 p.2) :=
    continuous_matrix fun i j =>
      (continuous_snd.matrix_elem (colIndex i) (colIndex j)).mul
        (continuous_fst.matrix_elem (rowIndex i) (rowIndex j))
  have hA := (hB.matrix_mul (continuous_const : Continuous fun _ : Pair => d.1)).sub
    (continuous_const : Continuous fun _ : Pair => d.2.1)
  exact ((hA.matrix_mul (continuous_const : Continuous fun _ : Pair => d.2.2)).matrix_mul
    hA.matrix_transpose).matrix_trace

set_option maxHeartbeats 700000 in
private theorem paperGram_sublevel_bound (x : ℕ → Fin 4 → ℝ) (T : ℕ) (G Y B : M₄)
    (hG : IsUnit G.det) (hM : IsUnit (paperLagMoment x T 0).det) {b : ℝ}
    (hf : sampleProjectionLoss G Y (paperLagMoment x T 0)⁻¹ B ≤ b) :
    ‖B‖ ≤ (Real.sqrt (((T : ℝ)⁻¹*‖paperSampleMatrix x T‖^2)*b)+‖Y‖)*‖G⁻¹‖ := by
  let X := paperSampleMatrix x T
  let c : ℝ := (T : ℝ)⁻¹
  let A := B*G-Y
  have hEnergy : ‖A‖^2 ≤ (c*‖X‖^2)*sampleProjectionLoss G Y (paperLagMoment x T 0)⁻¹ B :=
    (paperGram_inverseWeighted_energy x T A hM).2
  have hc : 0 ≤ c*‖X‖^2 := by positivity
  have hSquared : ‖A‖^2 ≤ (c*‖X‖^2)*b :=
    hEnergy.trans (mul_le_mul_of_nonneg_left hf hc)
  have hRoot : ‖A‖ ≤ Real.sqrt ((c*‖X‖^2)*b) := Real.le_sqrt_of_sq_le hSquared
  have hB : B = (A+Y)*G⁻¹ := by
    simp only [A,sub_add_cancel,Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hG,Matrix.mul_one]
  have hSum : ‖A+Y‖ ≤ Real.sqrt ((c*‖X‖^2)*b)+‖Y‖ :=
    (norm_add_le A Y).trans (add_le_add hRoot le_rfl)
  calc
    ‖B‖ = ‖(A+Y)*G⁻¹‖ := congrArg (fun M : M₄ => ‖M‖) hB
    _ ≤ ‖A+Y‖*‖G⁻¹‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (Real.sqrt ((c*‖X‖^2)*b)+‖Y‖)*‖G⁻¹‖ :=
      mul_le_mul_of_nonneg_right hSum (norm_nonneg G⁻¹)

/-- Both original coefficient objectives attain a global minimum on every
sample with the two required nonsingular moments. -/
theorem exists_paperGramGlobalMinimizer (x : ℕ → Fin 4 → ℝ) (T : ℕ) (G Y : M₄)
    (hG : IsUnit G.det) (hM : IsUnit (paperLagMoment x T 0).det) :
    ∃ L R : M₂, normalizedProjectionMinimizer G Y (paperLagMoment x T 0)⁻¹ L R := by
  let M := paperLagMoment x T 0
  let X := paperSampleMatrix x T
  let c : ℝ := (T : ℝ)⁻¹
  let d : CriterionData := (G,Y,M⁻¹)
  let f (p : Pair) := coefficientLoss d p
  let p₀ : Pair := (leftTransition,0)
  let K := Real.sqrt ((c*‖X‖^2)*f p₀)
  obtain ⟨n,hn⟩ := exists_nat_ge ((K+‖Y‖)*‖G⁻¹‖)
  have hSub (p : Pair) (hp : ‖p.1‖ = 1) (hf : f p ≤ f p₀) : p ∈ coefficientCompactSet n := by
    refine ⟨hp,?_⟩
    let B := transitionOfPair p.1 p.2
    have hB : ‖B‖ ≤ (K+‖Y‖)*‖G⁻¹‖ := paperGram_sublevel_bound x T G Y B hG hM hf
    have hnorm : ‖p.2‖ = ‖B‖ := by
      rw [show B = transitionOfPair p.1 p.2 from rfl,transitionOfPair_norm,hp,one_mul]
    change ‖p.2‖ ≤ (n : ℝ)
    rw [hnorm]
    exact hB.trans hn
  have hCont : Continuous f := coefficientLoss_continuous d
  obtain ⟨p,hp,hMin⟩ := (coefficientCompactSet_isCompact n).exists_isMinOn
    (coefficientCompactSet_nonempty n) hCont.continuousOn
  refine ⟨p.1,p.2,?_⟩
  refine ⟨normalized_left_of_norm _ hp.1,fun L R hL => ?_⟩
  let q := (L,R)
  change f p ≤ f q
  by_cases hq : f q ≤ f p₀
  · exact hMin (hSub q (norm_left_of_normalized L hL) hq)
  · have hp₀ : p₀ ∈ coefficientCompactSet n := ⟨norm_left_of_normalized _ leftTransition_normalized,by simp [p₀]⟩
    exact (hMin hp₀).trans (le_of_lt (lt_of_not_ge hq))

local instance {m n : ℕ} : MeasurableSpace (Matrix (Fin m) (Fin n) ℝ) := MeasurableSpace.pi

local instance {m n : ℕ} : SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin n → ℝ))

local instance {m n : ℕ} : BorelSpace (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (BorelSpace (Fin m → Fin n → ℝ))

private theorem coefficientLoss_measurable :
    Measurable (fun z : CriterionData × Pair => coefficientLoss z.1 z.2) := by
  have hB : Measurable (fun z : CriterionData × Pair => transitionOfPair z.2.1 z.2.2) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    exact ((Matrix.measurable_apply.comp (measurable_snd.comp measurable_snd)).mul
      (Matrix.measurable_apply.comp (measurable_fst.comp measurable_snd)) :
        Measurable (fun z : CriterionData × Pair => z.2.2 (colIndex i) (colIndex j) *
          z.2.1 (rowIndex i) (rowIndex j)))
  let A (z : CriterionData × Pair) := transitionOfPair z.2.1 z.2.2*z.1.1-z.1.2.1
  have hBG := matrix_mul_measurable _ _ hB (measurable_fst.comp measurable_fst)
  have hA : Measurable A := by
    apply Matrix.measurable_iff.mpr
    intro i j
    exact (Matrix.measurable_apply.comp hBG).sub
      (Matrix.measurable_apply.comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hAC := matrix_mul_measurable _ _ hA (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hACA := matrix_mul_measurable _ _ hAC (matrix_transpose_measurable _ hA)
  change Measurable (fun z : CriterionData × Pair => ∑ i : Fin 4, (A z*z.1.2.2*(A z)ᵀ) i i)
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (Matrix.measurable_apply (i := i) (j := i)).comp hACA

private theorem coefficientLoss_of_measurable {g : CriterionData → Pair} (hg : Measurable g) :
    Measurable (fun d => coefficientLoss d (g d)) := by
  change Measurable ((fun z : CriterionData × Pair => coefficientLoss z.1 z.2) ∘
    (fun d : CriterionData => (d,g d)))
  have hg' : Measurable (fun d : CriterionData => (d,g d)) := measurable_id.prodMk hg
  exact coefficientLoss_measurable.comp hg'

set_option maxHeartbeats 500000 in
private theorem coefficientCompact_measurableMinimizer (n : ℕ) :
    ∃ g : CriterionData → Pair, Measurable g ∧ (∀ d, g d ∈ coefficientCompactSet n) ∧
      ∀ d p, p ∈ coefficientCompactSet n → coefficientLoss d (g d) ≤ coefficientLoss d p := by
  let compactParameterSpace : CompactSpace (coefficientCompactSet n) :=
    isCompact_iff_compactSpace.mp (coefficientCompactSet_isCompact n)
  let parameterSpaceNonempty : Nonempty (coefficientCompactSet n) :=
    (coefficientCompactSet_nonempty n).to_subtype
  let parameterSpaceBorel : BorelSpace (coefficientCompactSet n) :=
    @Subtype.borelSpace Pair inferInstance inferInstance
      (inferInstanceAs (BorelSpace ((Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ))))
      (coefficientCompactSet n)
  have hc (d : CriterionData) : Continuous (fun p : coefficientCompactSet n => coefficientLoss d p.val) :=
    (coefficientLoss_continuous d).comp
      (continuous_subtype_val : Continuous (Subtype.val : coefficientCompactSet n → Pair))
  have hm (p : coefficientCompactSet n) : Measurable (fun d : CriterionData => coefficientLoss d p.val) :=
    coefficientLoss_of_measurable (g := fun _ => p.val) measurable_const
  obtain ⟨g,hg,hMin⟩ := @exists_measurable_compactMinimizer CriterionData (coefficientCompactSet n)
    inferInstance inferInstance compactParameterSpace inferInstance parameterSpaceNonempty
    inferInstance parameterSpaceBorel
    (fun d (p : coefficientCompactSet n) => coefficientLoss d p.val) hc hm
  exact ⟨fun d => (g d).val,measurable_subtype_coe.comp hg,fun d => (g d).property,
    fun d p hp => hMin d ⟨p,hp⟩⟩

set_option maxHeartbeats 850000 in
/-- A measurable global selector for the original objective. The compact exhaustion
places no deterministic bound on the estimator's right-hand coefficient. -/
theorem exists_measurable_normalizedProjectionMinimizer :
    ∃ g : CriterionData → Pair, Measurable g ∧ ∀ d : CriterionData,
      (∃ L R : M₂, normalizedProjectionMinimizer d.1 d.2.1 d.2.2 L R) →
        normalizedProjectionMinimizer d.1 d.2.1 d.2.2 (g d).1 (g d).2 := by
  classical
  choose g hg hFeasible hMin using coefficientCompact_measurableMinimizer
  let val (n : ℕ) (d : CriterionData) := coefficientLoss d (g n d)
  have hVal (n : ℕ) : Measurable (val n) := coefficientLoss_of_measurable (hg n)
  let Good (n : ℕ) (d : CriterionData) := ∀ k, val n d ≤ val k d
  have hGood (n : ℕ) : MeasurableSet {d | Good n d} := by
    have he : {d | Good n d} = ⋂ k, {d | val n d ≤ val k d} := by ext d; simp [Good]
    rw [he]
    exact MeasurableSet.iInter fun k => measurableSet_le (hVal n) (hVal k)
  let Active : Set CriterionData := ⋃ n, {d | Good n d}
  have hActive : MeasurableSet Active := MeasurableSet.iUnion hGood
  let Pick (d : CriterionData) (n : ℕ) := Good n d ∨ (d ∉ Active ∧ n = 0)
  have hPickMeas (n : ℕ) : MeasurableSet {d | Pick d n} := by
    by_cases hn : n = 0
    · have he : {d | Pick d n} = {d | Good n d} ∪ Activeᶜ := by ext d; simp [Pick,hn]
      rw [he]
      exact (hGood n).union hActive.compl
    · simpa only [Pick,hn,and_false,or_false] using hGood n
  have hPick (d : CriterionData) : ∃ n, Pick d n := by
    by_cases h : d ∈ Active
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr ⟨h,rfl⟩⟩
  let idx (d : CriterionData) := Nat.find (hPick d)
  let fit (d : CriterionData) : Pair := g (idx d) d
  have hFit : Measurable fit := Measurable.find hg hPickMeas hPick
  refine ⟨fit,hFit,fun d hex => ?_⟩
  obtain ⟨L,R,hLR⟩ := hex
  obtain ⟨n,hn⟩ := exists_nat_ge ‖R‖
  have hp : (L,R) ∈ coefficientCompactSet n := ⟨norm_left_of_normalized _ hLR.1,hn⟩
  have hOpt : Good n d := fun k => (hMin n d (L,R) hp).trans
    (hLR.2 (g k d).1 (g k d).2 (normalized_left_of_norm _ (hFeasible k d).1))
  have ha : d ∈ Active := Set.mem_iUnion.mpr ⟨n,hOpt⟩
  have hSelected : Good (idx d) d := (Nat.find_spec (hPick d)).resolve_right (fun h => h.1 ha)
  refine ⟨normalized_left_of_norm _ (hFeasible (idx d) d).1,fun L' R' hL' => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_ge ‖R'‖
  have hp' : (L',R') ∈ coefficientCompactSet k := ⟨norm_left_of_normalized _ hL',hk⟩
  exact (hSelected k).trans (hMin k d (L',R') hp')

private theorem gaussianTIPUPEstimatedFactor_measurable (T t : ℕ) (i : Fin 4) :
    Measurable (fun ω => estimatedFactorVector (gaussianTIPUPLoadingFit false)
      (gaussianTIPUPLoadingFit true) T ω t i) := by
  let L (ω : ObservationPath T) := (gaussianTIPUPOneSweep T ω).1
  let R (ω : ObservationPath T) := (gaussianTIPUPOneSweep T ω).2
  have hL : Measurable L := (gaussianTIPUPOneSweep_measurable T).fst
  have hR : Measurable R := (gaussianTIPUPOneSweep_measurable T).snd
  have hX : Measurable (fun ω : ObservationPath T => observedMatrix T t ω) :=
    observedTIPUPMode_measurable false T t
  have h := matrix_mul_measurable _ _ (matrix_mul_measurable _ _ (matrix_transpose_measurable _ hL) hX) hR
  unfold estimatedFactorVector
  simp only [gaussianTIPUPLoadingFit_eq_sweep,Bool.false_eq_true,ite_true,ite_false,
    factorVector,Matrix.smul_apply,smul_eq_mul]
  exact (Matrix.measurable_apply.comp h).const_mul _

private theorem gaussianTIPUPEstimatedLagMoment_measurable (T lag : ℕ) :
    Measurable (fun ω => paperLagMoment (estimatedFactorVector (gaussianTIPUPLoadingFit false)
      (gaussianTIPUPLoadingFit true) T ω) T lag) := by
  apply Matrix.measurable_iff.mpr
  intro i j
  simp only [paperLagMoment,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply]
  exact (Finset.measurable_sum _ fun t _ => (gaussianTIPUPEstimatedFactor_measurable T (t+lag+1) i).mul
    (gaussianTIPUPEstimatedFactor_measurable T (t+1) j)).const_mul _

set_option maxHeartbeats 650000 in
private theorem estimatedLagMoment_eq_of_sample_eq (fit₁ fit₂ : (T : ℕ) → ObservedLoadingFit T)
    (T lag : ℕ) (ω ω' : ObservationPath T)
    (hSample : ∀ s : Fin T, observedMatrix T (s.val+1) ω = observedMatrix T (s.val+1) ω') :
    paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag =
      paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω') T lag := by
  have hArrays : (fun s : Fin T => observedMatrix T (s.val+1) ω) =
      (fun s : Fin T => observedMatrix T (s.val+1) ω') := funext hSample
  have hFactor (t : ℕ) (ht₀ : 1 ≤ t) (ht₁ : t ≤ T) :
      estimatedFactorVector fit₁ fit₂ T ω t = estimatedFactorVector fit₁ fit₂ T ω' t := by
    let s : Fin T := ⟨t-1,by omega⟩
    have hs : s.val+1 = t := by dsimp [s]; omega
    have hObservation : observedMatrix T t ω = observedMatrix T t ω' := by
      simpa only [hs] using hSample s
    exact congrArg₂ (fun (sample : Fin T → Matrix (Fin (T+2)) (Fin (T+2)) ℝ)
      (value : Matrix (Fin (T+2)) (Fin (T+2)) ℝ) =>
        factorVector (((T+2 : ℕ) : ℝ)⁻¹ • ((fit₁ T sample)ᵀ * value * fit₂ T sample)))
      hArrays hObservation
  unfold paperLagMoment
  apply congrArg (fun A : M₄ => (T : ℝ)⁻¹ • A)
  apply Finset.sum_congr rfl
  intro t ht
  have hRange := Finset.mem_range.mp ht
  rw [hFactor (t+lag+1) (by omega) (by omega),hFactor (t+1) (by omega) (by omega)]

/-- The fits agree on every pair of paths that give the same observed sample. -/
def coefficientFitsUseObservedSample (L R : Bool → (T : ℕ) → ObservationPath T → M₂) : Prop :=
  ∀ lag T (ω ω' : ObservationPath T),
    (∀ s : Fin T, observedMatrix T (s.val+1) ω = observedMatrix T (s.val+1) ω') →
      L lag T ω = L lag T ω' ∧ R lag T ω = R lag T ω'

/-- The fitted iTIPUP factor series has measurable coefficient fits for both exact
weighted criteria, including every sample on which the criterion uses the inverse moments. -/
theorem gaussianTIPUP_exists_measurableGlobalFits :
    ∃ L R : Bool → (T : ℕ) → ObservationPath T → M₂,
      (∀ lag, ObservationPaperGlobalFit (gaussianTIPUPLoadingFit false) (gaussianTIPUPLoadingFit true)
        lag (L lag) (R lag)) ∧ (∀ lag T, Measurable (L lag T) ∧ Measurable (R lag T)) ∧
        coefficientFitsUseObservedSample L R := by
  obtain ⟨g,hg,hMin⟩ := exists_measurable_normalizedProjectionMinimizer
  let X (T : ℕ) (ω : ObservationPath T) :=
    estimatedFactorVector (gaussianTIPUPLoadingFit false) (gaussianTIPUPLoadingFit true) T ω
  let data (lag : Bool) (T : ℕ) (ω : ObservationPath T) : CriterionData :=
    let k : ℕ := if lag then 1 else 0
    (paperLagMoment (X T ω) T k,paperLagMoment (X T ω) T (k+1),(paperLagMoment (X T ω) T 0)⁻¹)
  refine ⟨fun lag T ω => (g (data lag T ω)).1,fun lag T ω => (g (data lag T ω)).2,?_,?_,?_⟩
  · intro lag
    dsimp only [ObservationPaperGlobalFit]
    intro T ω hM hG
    let d := data lag T ω
    exact hMin d (exists_paperGramGlobalMinimizer (X T ω) T d.1 d.2.1 hG hM)
  · intro lag T
    let k : ℕ := if lag then 1 else 0
    have hd : Measurable (data lag T) := (gaussianTIPUPEstimatedLagMoment_measurable T k).prodMk
      ((gaussianTIPUPEstimatedLagMoment_measurable T (k+1)).prodMk
        (real_matrix_inverse_measurable.comp (gaussianTIPUPEstimatedLagMoment_measurable T 0)))
    exact ⟨(hg.comp hd).fst,(hg.comp hd).snd⟩
  · intro lag T ω ω' hSample
    let k : ℕ := if lag then 1 else 0
    have h (j : ℕ) : paperLagMoment (X T ω) T j = paperLagMoment (X T ω') T j :=
      estimatedLagMoment_eq_of_sample_eq _ _ T j ω ω' hSample
    have hd : data lag T ω = data lag T ω' := by
      change (paperLagMoment (X T ω) T k,paperLagMoment (X T ω) T (k+1),
        (paperLagMoment (X T ω) T 0)⁻¹) = _
      have hd' : data lag T ω' =
          (paperLagMoment (X T ω') T k,paperLagMoment (X T ω') T (k+1),
            (paperLagMoment (X T ω') T 0)⁻¹) := rfl
      rw [hd',h k,h (k+1),h 0]
    exact ⟨congrArg (fun d => (g d).1) hd,congrArg (fun d => (g d).2) hd⟩

/-- The strong-signal Gaussian counterexample has actual measurable global fits
for both original objectives. The positive definite innovation covariance and
the failure of the published covariance order refer to the same Gaussian law. -/
theorem gaussianTIPUP_constructedFits_variance_reversal :
    Tendsto (fun T : ℕ => ((T : ℝ)^(1/4 : ℝ) + Real.sqrt ((T+2 : ℕ) : ℝ)) /
      ((T+2 : ℕ) : ℝ)) atTop (𝓝 0) ∧
    (∀ i, |autoregression i| < 1) ∧
    (∀ t : ℕ, (Matrix.of fun i j : Fin 4 =>
      ∫ ω, ω (some t,i) * ω (some t,j) ∂gaussianSeedLaw).PosDef) ∧
    (∀ t appendixConvention,
      ¬ (paperExpectedSandwich gaussianSeedLaw true appendixConvention (gaussianFactor t) -
          paperExpectedSandwich gaussianSeedLaw false false (gaussianFactor t)).PosSemidef) ∧
    ∃ L R : Bool → (T : ℕ) → ObservationPath T → M₂,
      (∀ lag, ObservationPaperGlobalFit (gaussianTIPUPLoadingFit false) (gaussianTIPUPLoadingFit true)
        lag (L lag) (R lag)) ∧ (∀ lag T, Measurable (L lag T) ∧ Measurable (R lag T)) ∧
      coefficientFitsUseObservedSample L R ∧
      (let θ (lag : Bool) (T : ℕ) (ω : ObservationPath T) := Real.sqrt T *
        (alignObservedCoefficientPair (gaussianTIPUPRotation false T ω)
          (gaussianTIPUPRotation true T ω) (L lag T ω) (R lag T ω)).1 0 1
       TendstoInDistribution (θ false) atTop (id : ℝ → ℝ) observationLaw (gaussianReal 0 (11/4)) ∧
       TendstoInDistribution (θ true) atTop (id : ℝ → ℝ) observationLaw (gaussianReal 0 (650/289)) ∧
       (650/289 : ℝ) - 11/4 = -579/1156 ∧ (650/289 : ℝ) < 11/4) := by
  have hStable (i : Fin 4) : |autoregression i| < 1 := by
    fin_cases i <;> norm_num [autoregression]
  have hCov (t : ℕ) : (Matrix.of fun i j : Fin 4 =>
      ∫ ω, ω (some t,i) * ω (some t,j) ∂gaussianSeedLaw) = Matrix.diagonal innovationVariance := by
    ext i j
    rw [Matrix.of_apply, gaussianInnovation_second]
    simp [innovationSecondMoment, Matrix.diagonal, eq_comm]
  have hPos (t : ℕ) : (Matrix.of fun i j : Fin 4 =>
      ∫ ω, ω (some t,i) * ω (some t,j) ∂gaussianSeedLaw).PosDef := by
    rw [hCov, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [innovationVariance]
  obtain ⟨L,R,hFit,hMeas,hSample⟩ := gaussianTIPUP_exists_measurableGlobalFits
  exact ⟨observedSequence_strong_signal,hStable,hPos,paperRemark8_gaussian_population_witness,
    L,R,hFit,hMeas,hSample,gaussianTIPUP_variance_reversal L R hFit hMeas⟩

end
end PoetFormal.DynamicMatrixFactor
