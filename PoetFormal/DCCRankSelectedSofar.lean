import PoetFormal.DCCStochasticRank

/-! Joint rank selection and SOFAR residual extraction on the same mixed sample. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace PoetFormal.DCC

noncomputable section

private theorem signColumnSum_abs_le {T : ℕ} (x : Fin T → ℝ) (hx : ∀ t, |x t| = 1)
    (z : Fin T → ℝ) {M : ℝ} (hz : ∀ t, |z t| ≤ M) :
    |∑ t, x t*z t| ≤ (T : ℝ)*M := by
  calc
    _ ≤ ∑ t, |x t*z t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin T, M := Finset.sum_le_sum fun t _ => by simpa [abs_mul, hx] using hz t
    _ = _ := by simp

/-- A fixed nonzero loading suffices for a rank-one SOFAR witness at a
penalty that also excludes every column having only bounded noise. -/
theorem rankOneSofarMin_ne_zero_of_sign_latent {N T : ℕ} (hT : 0 < T)
    (Z : Matrix (Fin T) (Fin N) ℝ) (x f : SignState T) (a b : Fin N → ℝ)
    {M : ℝ} (hM : 0 < M) (i : Fin N) (hZ : ∀ t, |Z t i| ≤ M) (hb : b i = 4*M)
    (hq : |dccScoreOverlap (signVector x) (signVector f)| ≤ 1/2)
    {bHat : Fin N → ℝ} {fHat : Fin T → ℝ}
    (hMin : IsRankOneSofarMin (scalarFactorOLSResidual
      (Z+Matrix.vecMulVec (signVector f) b+Matrix.vecMulVec (signVector x) a) (signVector x))
      ((T : ℝ)*M) bHat fHat) : bHat ≠ 0 := by
  let X := signVector x
  let F := signVector f
  let q := dccScoreOverlap X F
  let c := scalarFactorOLS Z X i
  have hTp : 0 < (T : ℝ) := by exact_mod_cast hT
  have hX : rankOneScoreNormalized X := by simp [X, rankOneScoreNormalized, signVector_sq]
  have hF : rankOneScoreNormalized F := by simp [F, rankOneScoreNormalized, signVector_sq]
  have hq' : |q| ≤ 1/2 := hq
  have hqq : q^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg q) hq' 2
  have hSum : (∑ t, F t*X t) = (T : ℝ)*q := by
    unfold q dccScoreOverlap
    simp_rw [mul_comm (F _) (X _)]
    field_simp
  have hc : |c| ≤ M := by
    change |(∑ t, X t*Z t i)/(T : ℝ)| ≤ M
    rw [abs_div, abs_of_pos hTp, div_le_iff₀ hTp, mul_comm M]
    exact signColumnSum_abs_le X (signVector_abs x) (fun t => Z t i) hZ
  have hFZ : -(T : ℝ)*M ≤ ∑ t, F t*Z t i := by
    simpa only [neg_mul] using (abs_le.mp
      (signColumnSum_abs_le F (signVector_abs f) (fun t => Z t i) hZ)).1
  have hqc : q*c ≤ M/2 := by
    calc
      _ ≤ |q*c| := le_abs_self _
      _ = |q| * |c| := abs_mul _ _
      _ ≤ (1/2 : ℝ)*M := mul_le_mul hq' hc (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hPoint (t : Fin T) :
      F t*(Matrix.vecMulVec (residualLatentScore X F) b+scalarFactorOLSResidual Z X) t i =
      b i*(F t)^2-(b i*q+c)*(F t*X t)+F t*Z t i := by
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, residualLatentScore,
      scalarFactorOLSResidual, Matrix.of_apply]
    change F t*((F t-X t*q)*b i+(Z t i-X t*c)) = _
    ring
  refine rankOneSofarMin_loadings_ne_zero_of_witness hT (mul_nonneg hTp.le hM.le) hMin F hF i ?_
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [scalarFactorOLSResidual_add_latent hT Z X F a b hX]
  unfold rankOneSofarCross
  simp_rw [hPoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ t, (F t)^2) = (T : ℝ) from hF, hSum, hb]
  have hsignal := mul_le_mul_of_nonneg_left hqq (show 0 ≤ (T : ℝ)*(4*M) by positivity)
  have hnoise := mul_le_mul_of_nonneg_left hqc hTp.le
  have hTM : 0 < (T : ℝ)*M := mul_pos hTp hM
  nlinarith only [hsignal, hnoise, hFZ, hTM]

/-- Uniform magnitude bound for the original-scale noise in both parts of
the mixed return panel. -/
def fullBiasMixedNoiseBound : ℝ := 2+fullBiasShockRadius

theorem fullBiasMixedNoiseBound_pos : 0 < fullBiasMixedNoiseBound := by
  unfold fullBiasMixedNoiseBound
  linarith [fullBiasShockRadius_nonneg]

private theorem biasProtectedReturn_abs_le (ω : SeedPath 3) (t : ℤ) (i : Fin 2) :
    |biasVaryingReturn t ω i| ≤ (3/2 : ℝ) := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  exact (biasVaryingReturn_sq_le_two i ω t).trans (by norm_num)

theorem fullBiasMixedNoisePanel_abs_le {d T : ℕ} (w : FullBiasRankSample d T)
    (t : Fin T) (i : Fin (2+d)) : |fullBiasMixedNoisePanel T w.1.1 t i| ≤ fullBiasMixedNoiseBound := by
  unfold fullBiasMixedNoisePanel
  rw [Matrix.of_apply]
  cases finSumFinEquiv.symm i with
  | inl j =>
      exact (biasProtectedReturn_abs_le w.1.1.1 _ j).trans
        (by unfold fullBiasMixedNoiseBound; linarith [fullBiasShockRadius_nonneg])
  | inr j =>
      exact (fullBiasCompactShock_abs_le _ _).trans (by unfold fullBiasMixedNoiseBound; linarith)

/-- Constant-amplitude loadings on the designated weak-factor support. -/
def fullBiasScaledLatentLoading (d m : ℕ) (i : Fin (2+d)) : ℝ :=
  (4*fullBiasMixedNoiseBound)*fullBiasSparseLatentLoading d m i

theorem fullBiasScaledLatentLoading_protected (d m : ℕ) (i : Fin 2) :
    fullBiasScaledLatentLoading d m (finSumFinEquiv (Sum.inl i)) = 0 := by
  rw [fullBiasScaledLatentLoading, fullBiasSparseLatentLoading_protected, mul_zero]

theorem fullBiasScaledLatentLoading_energy {d m : ℕ} (hm : m ≤ d) :
    (∑ i, (fullBiasScaledLatentLoading d m i)^2) = (4*fullBiasMixedNoiseBound)^2*(m : ℝ) := by
  simp_rw [fullBiasScaledLatentLoading, mul_pow, ← Finset.mul_sum, fullBiasSparseLatentLoading_energy hm]

/-- For every SOFAR global minimizer, every true zero-loading coordinate
is kept out of the estimated latent component. Its residual is exactly
the observed-factor projection of the noise. -/
theorem fullBiasSofar_zero_true_loading {d T : ℕ} (hT : 0 < T)
    (a b : Fin (2+d) → ℝ) (w : FullBiasRankSample d T) (i : Fin (2+d)) (hi : b i = 0)
    {bHat : Fin (2+d) → ℝ} {fHat : Fin T → ℝ}
    (hMin : IsRankOneSofarMin (scalarFactorOLSResidual (fullBiasRankObservation a b w) (signVector w.2))
      ((T : ℝ)*fullBiasMixedNoiseBound) bHat fHat) :
    bHat i = 0 ∧ ∀ t, scalarFactorOLSResidual (fullBiasRankObservation a b w) (signVector w.2) t i -
      fHat t*bHat i = fullBiasMixedNoisePanel T w.1.1 t i -
        signVector w.2 t*signedFactorAverage (fun s => fullBiasMixedNoisePanel T w.1.1 s i) w.2 := by
  have hx : rankOneScoreNormalized (signVector w.2) := by simp [rankOneScoreNormalized, signVector_sq]
  have hY (t : Fin T) : fullBiasRankObservation a b w t i =
      signVector w.2 t*a i+fullBiasMixedNoisePanel T w.1.1 t i := by
    simp only [fullBiasRankObservation, Matrix.add_apply, Matrix.vecMulVec_apply, hi, mul_zero, add_zero]
    exact add_comm _ _
  exact rankOneSofar_ols_residual_protected hT _ _ _ hx i (a i) hY fullBiasMixedNoiseBound_pos.le
    (fun t => fullBiasMixedNoisePanel_abs_le w t i) le_rfl hMin

/-- Simultaneous uniform-in-time control on all coordinates off the true
latent support, including the auxiliary coordinates used by full QML. -/
theorem fullBiasSofar_zero_loading_tail {d T : ℕ} (hT : 0 < T)
    (a b : Fin (2+d) → ℝ) (bHat : FullBiasRankSample d T → Fin (2+d) → ℝ)
    (fHat : FullBiasRankSample d T → Fin T → ℝ)
    (hMin : ∀ w, IsRankOneSofarMin (scalarFactorOLSResidual (fullBiasRankObservation a b w) (signVector w.2))
      ((T : ℝ)*fullBiasMixedNoiseBound) (bHat w) (fHat w)) {δ : ℝ} (hδ : 0 < δ) :
    (fullBiasRankSampleLaw d T).real {w | ∃ (i : Fin (2+d)) (t : Fin T),
      b i = 0 ∧ δ ≤ |scalarFactorOLSResidual (fullBiasRankObservation a b w) (signVector w.2) t i -
        fHat w t*bHat w i - fullBiasMixedNoisePanel T w.1.1 t i|} ≤
      (d+2 : ℝ)*fullBiasMixedNoiseBound^2/((T : ℝ)*δ^2) := by
  let ν := uniformOn (Set.univ : Set (SignState T))
  let J := (SeedPath 3 × (ℕ → FullBiasCompactState d)) × SignState T
  let μ := (fullBiasCoupledPathLaw d).prod ν
  let P := fullBiasRankSampleLaw d T
  let z (i : Fin (2+d)) (w : J) (t : Fin T) := fullBiasMixedNoisePanel T w.1 t i
  let c (i : Fin (2+d)) (w : FullBiasRankSample d T) := signedFactorAverage (z i w.1) w.2
  let A (i : Fin (2+d)) := {w : FullBiasRankSample d T | δ^2 ≤ (c i w)^2}
  have hz (i : Fin (2+d)) (t : Fin T) : Measurable (fun w : J => z i w t) := by
    dsimp only [z, fullBiasMixedNoisePanel, Matrix.of_apply]
    cases (finSumFinEquiv.symm i : Fin 2 ⊕ Fin d) with
    | inl j =>
        exact ((measurable_pi_apply j).comp (biasVaryingReturn_measurable _)).comp
          (measurable_fst.comp measurable_fst)
    | inr j =>
        have hTime : Measurable (fun p : ℕ → FullBiasCompactState d => p (t.val+1)) :=
          measurable_pi_apply (t.val+1)
        exact (fullBiasCompactShock_continuous (Sum.inr j)).measurable.comp
          (hTime.comp (measurable_snd.comp measurable_fst))
  have hZ (i : Fin (2+d)) (w : J) (t : Fin T) : |z i w t| ≤ fullBiasMixedNoiseBound :=
    fullBiasMixedNoisePanel_abs_le (w, fun _ => false) t i
  have hA (i : Fin (2+d)) : P.real (A i) ≤ fullBiasMixedNoiseBound^2/((T : ℝ)*δ^2) := by
    have hInt : Integrable (fun w => (c i w)^2) P :=
      signedFactorAverage_square_integrable μ hT (z i) (hz i) (hZ i)
    have hMean : (∫ w, (c i w)^2 ∂P) ≤ fullBiasMixedNoiseBound^2/(T : ℝ) :=
      signedFactorAverage_square_integral_le μ hT (z i) (hz i) (hZ i)
    have hh := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun w => sq_nonneg (c i w)) hInt (δ^2)
    have hh' : δ^2*P.real (A i) ≤ fullBiasMixedNoiseBound^2/(T : ℝ) := hh.trans hMean
    have hp : 0 < δ^2 := sq_pos_of_pos hδ
    rw [← div_div]
    exact (le_div_iff₀' hp).2 hh'
  calc
    _ ≤ P.real (⋃ i, A i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro w ⟨i,t,hi,he⟩
      refine Set.mem_iUnion.2 ⟨i,?_⟩
      change δ^2 ≤ (c i w)^2
      have hIdentity := (fullBiasSofar_zero_true_loading hT a b w i hi (hMin w)).2 t
      rw [hIdentity] at he
      have hErr : fullBiasMixedNoisePanel T w.1.1 t i - signVector w.2 t*c i w -
          fullBiasMixedNoisePanel T w.1.1 t i = -(signVector w.2 t*c i w) := by ring
      change δ ≤ |fullBiasMixedNoisePanel T w.1.1 t i - signVector w.2 t*c i w -
        fullBiasMixedNoisePanel T w.1.1 t i| at he
      rw [hErr, abs_neg, abs_mul, signVector_abs, one_mul] at he
      simpa only [sq_abs] using pow_le_pow_left₀ hδ.le he 2
    _ ≤ ∑ i, P.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ _ := (Finset.sum_le_sum fun i _ => hA i).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul, add_comm (2:ℝ), mul_div_assoc])

theorem fullBiasRankSampleLaw_protectedPath (d T : ℕ) :
    MeasurePreserving (fun w : FullBiasRankSample d T => w.1.1.1) (fullBiasRankSampleLaw d T) biasPathLaw := by
  let ν := uniformOn (Set.univ : Set (SignState T))
  let J := SeedPath 3 × (ℕ → FullBiasCompactState d)
  let μ := fullBiasCoupledPathLaw d
  have h1 : MeasurePreserving (Prod.fst : FullBiasRankSample d T → J × SignState T)
      (fullBiasRankSampleLaw d T) (μ.prod ν) := ⟨measurable_fst, Measure.fst_prod⟩
  have h2 : MeasurePreserving (Prod.fst : J × SignState T → J) (μ.prod ν) μ :=
    ⟨measurable_fst, Measure.fst_prod⟩
  exact ((fullBiasCoupledPathLaw_fst d).comp h2).comp h1

theorem fullBiasSofar_protected_tail {d T : ℕ} (hT : 0 < T)
    (a b : Fin (2+d) → ℝ) (hb : ∀ i : Fin 2, b (finSumFinEquiv (Sum.inl i)) = 0)
    (bHat : FullBiasRankSample d T → Fin (2+d) → ℝ)
    (fHat : FullBiasRankSample d T → Fin T → ℝ)
    (hMin : ∀ w, IsRankOneSofarMin (scalarFactorOLSResidual (fullBiasRankObservation a b w) (signVector w.2))
      ((T : ℝ)*fullBiasMixedNoiseBound) (bHat w) (fHat w)) {δ : ℝ} (hδ : 0 < δ) :
    (fullBiasRankSampleLaw d T).real {w | ∃ (i : Fin 2) (t : Fin T),
      δ ≤ |scalarFactorOLSResidual (fullBiasRankObservation a b w) (signVector w.2) t
        (finSumFinEquiv (Sum.inl i)) - fHat w t*bHat w (finSumFinEquiv (Sum.inl i)) -
        biasVaryingReturn ((t.val : ℤ)+1) w.1.1.1 i|} ≤ 2*(3/2 : ℝ)^2/((T : ℝ)*δ^2) := by
  let ν := uniformOn (Set.univ : Set (SignState T))
  let μ := (fullBiasCoupledPathLaw d).prod ν
  let rows (i : Fin 2) : Fin (2+d) := finSumFinEquiv (Sum.inl i)
  have hM : (3/2 : ℝ) ≤ fullBiasMixedNoiseBound := by
    unfold fullBiasMixedNoiseBound
    linarith [fullBiasShockRadius_nonneg]
  exact signedProtectedResidual_tail_product hT μ (fun w s => fullBiasRankObservation a b (w,s))
    rows (a ∘ rows) (fun w i t => biasVaryingReturn ((t.val : ℤ)+1) w.1.1 i)
    (fun w s i t => fullBiasRankObservation_protected a b (w,s) t i (hb i))
    (fun i t => ((measurable_pi_apply i).comp (biasVaryingReturn_measurable _)).comp
      (measurable_fst.comp measurable_fst)) (by norm_num)
    (fun w i t => biasProtectedReturn_abs_le w.1.1 _ i)
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)) hδ
    (fun w s => bHat (w,s)) (fun w s => fHat (w,s)) (fun w s => hMin (w,s))

/-- The estimator selects rank one, keeps a nonzero latent factor, and
estimates the two original protected residuals to uniform sample accuracy
on one event, for every choice of the SOFAR global solution. -/
theorem fullBiasSelectedSofar_failure_tail {d T m : ℕ} (hDT : 2+d ≤ T) (hT : 6 ≤ T)
    (hm : 0 < m) (hmd : m ≤ d)
    (hEnergy : 24*dccRankOneDominance ≤ (4*fullBiasMixedNoiseBound)^2*(m : ℝ))
    (a : Fin (2+d) → ℝ) (bHat : FullBiasRankSample d T → Fin (2+d) → ℝ)
    (fHat : FullBiasRankSample d T → Fin T → ℝ)
    (hMin : ∀ w, IsRankOneSofarMin
      (scalarFactorOLSResidual (fullBiasRankObservation a (fullBiasScaledLatentLoading d m) w) (signVector w.2))
      ((T : ℝ)*fullBiasMixedNoiseBound) (bHat w) (fHat w)) {δ : ℝ} (hδ : 0 < δ) :
    let U (w : FullBiasRankSample d T) :=
      scalarFactorOLSResidual (fullBiasRankObservation a (fullBiasScaledLatentLoading d m) w) (signVector w.2)
    (fullBiasRankSampleLaw d T).real {w |
      (∃ n : ℕ, dccEdgeIterations (U w) 2 (n+1) ≠ some 1) ∨ bHat w = 0 ∨
      ∃ (i : Fin 2) (t : Fin T), δ ≤
        |U w t (finSumFinEquiv (Sum.inl i)) - fHat w t*bHat w (finSumFinEquiv (Sum.inl i)) -
          biasVaryingReturn ((t.val : ℤ)+1) w.1.1.1 i|} ≤
      (d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ)+8/(T : ℝ)+2*(3/2 : ℝ)^2/((T : ℝ)*δ^2) := by
  intro U
  let P := fullBiasRankSampleLaw d T
  let b := fullBiasScaledLatentLoading d m
  let A := {w : FullBiasRankSample d T | ∃ n : ℕ, dccEdgeIterations (U w) 2 (n+1) ≠ some 1}
  let B := {w : FullBiasRankSample d T | (1/2 : ℝ) ≤ |dccScoreOverlap (signVector w.2) (signVector w.1.2)|}
  let C := {w : FullBiasRankSample d T | ∃ (i : Fin 2) (t : Fin T), δ ≤
    |U w t (finSumFinEquiv (Sum.inl i)) - fHat w t*bHat w (finSumFinEquiv (Sum.inl i)) -
      biasVaryingReturn ((t.val : ℤ)+1) w.1.1.1 i|}
  have ht : 0 < T := by omega
  let j : Fin d := ⟨0,hm.trans_le hmd⟩
  let i : Fin (2+d) := finSumFinEquiv (Sum.inr j)
  have hi : b i = 4*fullBiasMixedNoiseBound := by
    have hj : j.val < m := hm
    simp [b, i, fullBiasScaledLatentLoading, fullBiasSparseLatentLoading, hj]
  have hDom : {w : FullBiasRankSample d T | w ∈ A ∨ bHat w = 0 ∨ w ∈ C} ⊆ (A ∪ B) ∪ C := by
    rintro w (hw | hw | hw)
    · exact Or.inl (Or.inl hw)
    · refine Or.inl (Or.inr ?_)
      by_contra hbad
      change ¬ (1/2 : ℝ) ≤ |dccScoreOverlap (signVector w.2) (signVector w.1.2)| at hbad
      have hq := (lt_of_not_ge hbad).le
      exact rankOneSofarMin_ne_zero_of_sign_latent ht (fullBiasMixedNoisePanel T w.1.1) w.2 w.1.2 a b
        fullBiasMixedNoiseBound_pos i (fun t => fullBiasMixedNoisePanel_abs_le w t i) hi hq (hMin w) hw
    · exact Or.inr hw
  have hA : P.real A ≤ (d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ)+4/(T : ℝ) :=
    fullBiasRankSelection_failure_tail hDT hT a b (by rwa [fullBiasScaledLatentLoading_energy hmd])
  have hB : P.real B ≤ 4/(T : ℝ) := signScoreOverlap_tail ht
  have hC : P.real C ≤ 2*(3/2 : ℝ)^2/((T : ℝ)*δ^2) :=
    fullBiasSofar_protected_tail ht a b (fullBiasScaledLatentLoading_protected d m) bHat fHat hMin hδ
  calc
    _ ≤ P.real ((A ∪ B) ∪ C) := measureReal_mono hDom (measure_ne_top _ _)
    _ ≤ (P.real A+P.real B)+P.real C := (measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le A B) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

end
end PoetFormal.DCC
