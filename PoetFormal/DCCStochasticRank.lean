import PoetFormal.DCCJointSampleCovariance
import PoetFormal.DCCLatentRank

/-! Stochastic rank selection with the original varying-volatility pair,
the joint auxiliary DCC path and independent observed and latent scores. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace PoetFormal.DCC

noncomputable section

private abbrev JointNoisePath (d : ℕ) := SeedPath 3 × (ℕ → FullBiasCompactState d)

/-- The residual panel before adding either factor, including the original
protected pair in its return scale. -/
def fullBiasMixedNoisePanel {d : ℕ} (T : ℕ) (w : JointNoisePath d) : Matrix (Fin T) (Fin (2+d)) ℝ :=
  Matrix.of fun t i => match finSumFinEquiv.symm i with
  | Sum.inl j => biasVaryingReturn ((t.val : ℤ)+1) w.1 j
  | Sum.inr j => fullBiasCompactShock (w.2 (t.val+1)) (Sum.inr j)

private def auxiliaryMask (d : ℕ) (i : Fin (2+d)) : ℝ :=
  Sum.elim (fun _ : Fin 2 => 0) (fun _ : Fin d => 1) (finSumFinEquiv.symm i)

private theorem auxiliaryMask_norm_le (d : ℕ) : ‖Matrix.diagonal (auxiliaryMask d)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
  intro i
  unfold auxiliaryMask
  cases finSumFinEquiv.symm i <;> simp

private theorem auxiliaryMask_population (d : ℕ) :
    Matrix.diagonal (auxiliaryMask d)*fullBiasPopulationGram d*Matrix.diagonal (auxiliaryMask d) =
      Matrix.diagonal (auxiliaryMask d) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [auxiliaryMask]
  cases hI : (finSumFinEquiv.symm i : Fin 2 ⊕ Fin d) with
  | inl k => simp [Matrix.diagonal_apply, auxiliaryMask, hI]
  | inr k =>
    cases hJ : (finSumFinEquiv.symm j : Fin 2 ⊕ Fin d) with
    | inl l =>
      have hij : i ≠ j := fun h => by rw [h] at hI; exact Sum.inr_ne_inl (hI.symm.trans hJ)
      simp [hij]
    | inr l =>
      have hij : k = l ↔ i = j := by
        constructor
        · intro he
          apply finSumFinEquiv.symm.injective
          simp [hI, hJ, he]
        · intro he
          rw [he, hJ] at hI
          exact (Sum.inr.inj hI).symm
      have hP : fullBiasPopulationGram d i j = (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
        change Matrix.fromBlocks (biasDccTarget (425/3208)) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)
          (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
        rw [hI, hJ]
        rfl
      simp [hP, Matrix.one_apply, Matrix.diagonal_apply, hij, auxiliaryMask, hI]

private def protectedPanel {d : ℕ} (T : ℕ) (ω : SeedPath 3) : Matrix (Fin T) (Fin (2+d)) ℝ :=
  Matrix.of fun t i => Sum.elim (biasVaryingReturn ((t.val : ℤ)+1) ω) (fun _ : Fin d => 0) (finSumFinEquiv.symm i)

private theorem protectedPanel_gram_norm_le {d T : ℕ} (hT : 0 < T) (ω : SeedPath 3) :
    ‖dccColumnGram (protectedPanel (d := d) T ω)‖ ≤ 4 := by
  let V := protectedPanel (d := d) T ω
  rw [dccColumnGram_norm]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hF : matrixEntrySquareSum V ≤ (T : ℝ)*4 := by
    unfold matrixEntrySquareSum
    calc
      _ ≤ ∑ _ : Fin T, (4:ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        let f (i : Fin 2 ⊕ Fin d) := (Sum.elim (biasVaryingReturn ((t.val : ℤ)+1) ω) (fun _ : Fin d => 0) i)^2
        change (∑ i : Fin (2+d), f (finSumFinEquiv.symm i)) ≤ _
        rw [Equiv.sum_comp finSumFinEquiv.symm f, Fintype.sum_sum_type]
        simp only [f, Sum.elim_inl, Sum.elim_inr, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero, add_zero]
        have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2)))
          (fun i _ => biasVaryingReturn_sq_le_two i ω ((t.val : ℤ)+1))
        simpa using h.trans_eq (by norm_num : (∑ _ : Fin 2, (2:ℝ)) = 4)
      _ = _ := by simp
  have hV : ‖V‖^2 ≤ (T : ℝ)*4 :=
    (pow_le_pow_left₀ (norm_nonneg _) (matrix_opNorm_le_frobenius V) 2).trans (by rwa [matrixFrobenius_sq])
  exact (inv_mul_le_iff₀ hT').2 (by simpa only [mul_comm (4:ℝ)] using hV)

private theorem maskedColumnGram {N T : ℕ} (U : Matrix (Fin T) (Fin N) ℝ) (a : Fin N → ℝ) :
    dccColumnGram (U*Matrix.diagonal a) = Matrix.diagonal a*dccColumnGram U*Matrix.diagonal a := by
  change (T : ℝ)⁻¹ • ((U*Matrix.diagonal a)ᵀ*(U*Matrix.diagonal a)) =
    Matrix.diagonal a*((T : ℝ)⁻¹ • (Uᵀ*U))*Matrix.diagonal a
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- Replacing the two protected columns by the original bounded varying
returns leaves a uniform Gram bound when the standardized sample Gram is close. -/
theorem fullBiasMixedNoisePanel_gram_norm_le {d T : ℕ} (hT : 0 < T) (w : JointNoisePath d)
    (h : ‖dccColumnGram (fullBiasStandardizedPanel T w.2)-fullBiasPopulationGram d‖ ≤ 1) :
    ‖dccColumnGram (fullBiasMixedNoisePanel T w)‖ ≤ 12 := by
  let D := Matrix.diagonal (auxiliaryMask d)
  let U := fullBiasStandardizedPanel T w.2
  let V := protectedPanel (d := d) T w.1
  let A := dccColumnGram U
  let P := fullBiasPopulationGram d
  have hD : ‖D‖ ≤ 1 := auxiliaryMask_norm_le d
  have hDP : D*P*D = D := auxiliaryMask_population d
  have hU : fullBiasMixedNoisePanel T w = U*D+V := by
    ext t i
    rw [Matrix.add_apply, Matrix.mul_diagonal]
    change (match finSumFinEquiv.symm i with
      | Sum.inl j => biasVaryingReturn ((t.val : ℤ)+1) w.1 j
      | Sum.inr j => fullBiasCompactShock (w.2 (t.val+1)) (Sum.inr j)) =
      fullBiasCompactShock (w.2 (t.val+1)) (finSumFinEquiv.symm i)*auxiliaryMask d i+V t i
    unfold V protectedPanel auxiliaryMask
    cases hI : (finSumFinEquiv.symm i : Fin 2 ⊕ Fin d) <;> simp [Matrix.of_apply, hI]
  have hPert : ‖D*(A-P)*D‖ ≤ 1 := by
    calc
      _ ≤ (‖D‖*‖A-P‖)*‖D‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1*1)*1 := mul_le_mul (mul_le_mul hD h (norm_nonneg _) zero_le_one) hD
        (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hA : ‖dccColumnGram (U*D)‖ ≤ 2 := by
    rw [maskedColumnGram]
    change ‖D*A*D‖ ≤ 2
    have he : D*A*D = D*(A-P)*D+D := by rw [Matrix.mul_sub, Matrix.sub_mul, hDP, sub_add_cancel]
    rw [he]
    exact (norm_add_le _ _).trans (by linarith)
  have hV : ‖dccColumnGram V‖ ≤ 4 := protectedPanel_gram_norm_le hT _
  have hSq : ‖U*D+V‖^2 ≤ 2*(‖U*D‖^2+‖V‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖U*D‖-‖V‖)])
  rw [hU, dccColumnGram_norm]
  refine (mul_le_mul_of_nonneg_left hSq (by positivity)).trans ?_
  rw [show (T : ℝ)⁻¹*(2*(‖U*D‖^2+‖V‖^2)) =
    2*((T : ℝ)⁻¹*‖U*D‖^2+(T : ℝ)⁻¹*‖V‖^2) by ring, ← dccColumnGram_norm, ← dccColumnGram_norm]
  linarith

/-- Data for a finite rank-selection sample. The inner sign vector is
latent and the outer sign vector is observed. -/
abbrev FullBiasRankSample (d T : ℕ) := (JointNoisePath d × SignState T) × SignState T

private def signSampleLaw (T : ℕ) : Measure (SignState T) := uniformOn (Set.univ : Set (SignState T))

private instance (T : ℕ) : IsProbabilityMeasure (signSampleLaw T) := by unfold signSampleLaw; infer_instance

def fullBiasRankSampleLaw (d T : ℕ) : Measure (FullBiasRankSample d T) :=
  ((fullBiasCoupledPathLaw d).prod (signSampleLaw T)).prod (signSampleLaw T)

instance (d T : ℕ) : IsProbabilityMeasure (fullBiasRankSampleLaw d T) := by
  unfold fullBiasRankSampleLaw
  infer_instance

/-- The actual mixed observation, with one latent score sampled
independently of the noise and the observed score. -/
def fullBiasRankObservation {d T : ℕ} (a b : Fin (2+d) → ℝ) (w : FullBiasRankSample d T) :
    Matrix (Fin T) (Fin (2+d)) ℝ :=
  fullBiasMixedNoisePanel T w.1.1+Matrix.vecMulVec (signVector w.1.2) b+Matrix.vecMulVec (signVector w.2) a

theorem fullBiasRankObservation_protected {d T : ℕ} (a b : Fin (2+d) → ℝ)
    (w : FullBiasRankSample d T) (t : Fin T) (i : Fin 2)
    (hi : b (finSumFinEquiv (Sum.inl i)) = 0) :
    fullBiasRankObservation a b w t (finSumFinEquiv (Sum.inl i)) =
      signVector w.2 t*a (finSumFinEquiv (Sum.inl i))+biasVaryingReturn ((t.val : ℤ)+1) w.1.1.1 i := by
  simp only [fullBiasRankObservation, fullBiasMixedNoisePanel, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply, Equiv.symm_apply_apply, hi, mul_zero, add_zero]
  exact add_comm _ _

theorem fullBiasRankSampleLaw_path (d T : ℕ) :
    MeasurePreserving (fun w : FullBiasRankSample d T => w.1.1.2) (fullBiasRankSampleLaw d T) (fullBiasPathLaw d) := by
  have h1 : MeasurePreserving (Prod.fst : FullBiasRankSample d T → JointNoisePath d × SignState T)
      (fullBiasRankSampleLaw d T) ((fullBiasCoupledPathLaw d).prod (signSampleLaw T)) :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have h2 : MeasurePreserving (Prod.fst : JointNoisePath d × SignState T → JointNoisePath d)
      ((fullBiasCoupledPathLaw d).prod (signSampleLaw T)) (fullBiasCoupledPathLaw d) :=
    ⟨measurable_fst, Measure.fst_prod⟩
  exact ((fullBiasCoupledPathLaw_snd d).comp h2).comp h1

theorem signScoreOverlap_tail {d T : ℕ} (hT : 0 < T) :
    (fullBiasRankSampleLaw d T).real {w | (1/2 : ℝ) ≤ |dccScoreOverlap (signVector w.2) (signVector w.1.2)|} ≤
      4/(T : ℝ) := by
  let μ := (fullBiasCoupledPathLaw d).prod (signSampleLaw T)
  let u (w : JointNoisePath d × SignState T) := signVector w.2
  let q (w : FullBiasRankSample d T) := dccScoreOverlap (signVector w.2) (signVector w.1.2)
  have hm (t : Fin T) : Measurable (fun w => u w t) :=
    (Measurable.of_discrete : Measurable (fun s : SignState T => signVector s t)).comp measurable_snd
  have hB (w : JointNoisePath d × SignState T) (t : Fin T) : |u w t| ≤ 1 := by
    unfold u
    rw [signVector_abs]
  have hI : Integrable (fun w => (q w)^2) (fullBiasRankSampleLaw d T) :=
    signedFactorAverage_square_integrable μ hT u hm hB
  have hMean : (∫ w, (q w)^2 ∂fullBiasRankSampleLaw d T) ≤ 1/(T : ℝ) := by
    change (∫ w, (signedFactorAverage (u w.1) w.2)^2 ∂μ.prod (uniformOn Set.univ)) ≤ _
    have h := signedFactorAverage_square_integral_le μ hT u hm hB
    simpa only [one_pow] using h
  have hS : {w | (1/2 : ℝ) ≤ |q w|} ⊆ {w | (1/4 : ℝ) ≤ (q w)^2} := by
    intro w hw
    change (1/2 : ℝ) ≤ |q w| at hw
    change (1/4 : ℝ) ≤ (q w)^2
    rw [← sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ |q w|+1/2 by positivity)]
  have hh := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun w => sq_nonneg (q w)) hI (1/4 : ℝ)
  refine (measureReal_mono hS (measure_ne_top _ _)).trans ?_
  calc
    _ ≤ (1/(T : ℝ))/(1/4 : ℝ) := (le_div_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using hh.trans hMean)
    _ = _ := by ring

/-- For the actual OLS residual of the mixed panel, every positive
Onatski calibration iteration returns one, with explicit failure probability. -/
theorem fullBiasRankSelection_failure_tail {d T : ℕ} (hDT : 2+d ≤ T) (hT : 6 ≤ T)
    (a b : Fin (2+d) → ℝ) (hb : 24*dccRankOneDominance ≤ ∑ k, (b k)^2) :
    (fullBiasRankSampleLaw d T).real {w | ∃ n : ℕ,
      dccEdgeIterations (scalarFactorOLSResidual (fullBiasRankObservation a b w) (signVector w.2))
        2 (n+1) ≠ some 1} ≤ (d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ)+4/(T : ℝ) := by
  have ht : 0 < T := by omega
  let P := fullBiasRankSampleLaw d T
  let Z (w : FullBiasRankSample d T) := fullBiasMixedNoisePanel T w.1.1
  let F (w : FullBiasRankSample d T) := w.1.1.2
  let A : Set (ℕ → FullBiasCompactState d) := {v | (1:ℝ) ≤
      ‖dccColumnGram (fullBiasStandardizedPanel T v)-fullBiasPopulationGram d‖}
  let B : Set (FullBiasRankSample d T) := {w | (1/2:ℝ) ≤
    |dccScoreOverlap (signVector w.2) (signVector w.1.2)|}
  have hS : {w | ∃ n : ℕ, dccEdgeIterations
      (scalarFactorOLSResidual (fullBiasRankObservation a b w) (signVector w.2)) 2 (n+1) ≠ some 1}
      ⊆ F ⁻¹' A ∪ B := by
    rintro w ⟨n,hFail⟩
    by_contra hE
    have hRaw : ‖dccColumnGram (fullBiasStandardizedPanel T (F w))-fullBiasPopulationGram d‖ ≤ 1 :=
      (lt_of_not_ge fun hw => hE (Or.inl hw)).le
    have hNoise : ‖dccColumnGram (Z w)‖ ≤ 12 := fullBiasMixedNoisePanel_gram_norm_le ht _ hRaw
    let q := dccScoreOverlap (signVector w.2) (signVector w.1.2)
    have hq : |q| ≤ (1/2 : ℝ) := (lt_of_not_ge fun hw => hE (Or.inr hw)).le
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at hSq
    have hRetain : (1/2 : ℝ) ≤ 1-q^2 := by linarith
    have hGap : dccRankOneDominance*‖dccColumnGram (Z w)‖ ≤ (1-q^2)*∑ k, (b k)^2 := by
      calc
        _ ≤ dccRankOneDominance*12 := mul_le_mul_of_nonneg_left hNoise dccRankOneDominance_nonneg
        _ = (1/2 : ℝ)*(24*dccRankOneDominance) := by ring
        _ ≤ (1/2 : ℝ)*∑ k, (b k)^2 := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right hRetain (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hX : rankOneScoreNormalized (signVector w.2) := by simp [rankOneScoreNormalized, signVector_sq]
    have hF : rankOneScoreNormalized (signVector w.1.2) := by simp [rankOneScoreNormalized, signVector_sq]
    exact hFail (dccEdgeIterations_eq_one_of_observed_latent hDT hT (Z w) _ _ a b hX hF hGap n)
  have hA : P.real (F ⁻¹' A) ≤ (d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ) := by
    have hp := fullBiasRankSampleLaw_path d T
    have hMap := Measure.le_map_apply (μ := P) hp.measurable.aemeasurable A
    rw [show P.map F = fullBiasPathLaw d from hp.map_eq] at hMap
    refine (ENNReal.toReal_mono (measure_ne_top _ _) hMap).trans ?_
    change (fullBiasPathLaw d).real {v | (1:ℝ) ≤
      ‖dccColumnGram (fullBiasStandardizedPanel T v)-fullBiasPopulationGram d‖} ≤ _
    simpa only [one_pow, div_one] using fullBiasStandardizedGram_opNorm_tail (d := d) ht (ε := 1) (by norm_num)
  have hB : P.real B ≤ 4/(T : ℝ) := signScoreOverlap_tail ht
  exact (measureReal_mono hS (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hA hB))

/-- Unit loadings on the first `m` auxiliary coordinates and zero loading
on both protected coordinates. -/
def fullBiasSparseLatentLoading (d m : ℕ) (i : Fin (2+d)) : ℝ :=
  Sum.elim (fun _ : Fin 2 => 0) (fun j : Fin d => if j.val < m then 1 else 0) (finSumFinEquiv.symm i)

theorem fullBiasSparseLatentLoading_protected (d m : ℕ) (i : Fin 2) :
    fullBiasSparseLatentLoading d m (finSumFinEquiv (Sum.inl i)) = 0 := by
  simp [fullBiasSparseLatentLoading]

theorem fullBiasSparseLatentLoading_energy {d m : ℕ} (hm : m ≤ d) :
    (∑ i, (fullBiasSparseLatentLoading d m i)^2) = (m : ℝ) := by
  let f (i : Fin 2 ⊕ Fin d) : ℝ :=
    (Sum.elim (fun _ : Fin 2 => 0) (fun j : Fin d => if j.val < m then 1 else 0) i)^2
  change (∑ i : Fin (2+d), f (finSumFinEquiv.symm i)) = _
  rw [Equiv.sum_comp finSumFinEquiv.symm f, Fintype.sum_sum_type]
  simp only [f, Sum.elim_inl, Sum.elim_inr, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero, zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (if i < m then (1:ℝ) else 0)^2)]
  have hR : (Finset.range d).filter (fun i => i < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have he (i : ℕ) : (if i < m then (1:ℝ) else 0)^2 = if i<m then 1 else 0 := by
    by_cases h : i < m <;> simp [h]
  simp_rw [he]
  rw [← Finset.sum_filter, hR]
  simp

theorem fullBiasSparseRankSelection_failure_tail {d T m : ℕ} (hDT : 2+d ≤ T) (hT : 6 ≤ T)
    (hm : m ≤ d) (hEnergy : 24*dccRankOneDominance ≤ (m : ℝ)) (a : Fin (2+d) → ℝ) :
    (fullBiasRankSampleLaw d T).real {w | ∃ n : ℕ,
      dccEdgeIterations (scalarFactorOLSResidual (fullBiasRankObservation a (fullBiasSparseLatentLoading d m) w)
        (signVector w.2)) 2 (n+1) ≠ some 1} ≤
      (d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ)+4/(T : ℝ) := by
  apply fullBiasRankSelection_failure_tail hDT hT
  rwa [fullBiasSparseLatentLoading_energy hm]

end
end PoetFormal.DCC
