import PoetFormal.DynamicMatrixFactorSampleScore
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Distributional ingredients for the off-diagonal score in Remark 8.
For that coordinate the predictor and response paths use disjoint Gaussian
seed coordinates, so the score has an exact finite-sample Gaussian mixture law. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

private abbrev seedBlockSigma (S : Set GaussianSeedIndex) : MeasurableSpace GaussianSeedPath :=
  ⨆ j ∈ S, MeasurableSpace.comap (fun ω : GaussianSeedPath => ω j) inferInstance

private theorem seedBlockSigma_mono {S T : Set GaussianSeedIndex} (h : S ⊆ T) :
    seedBlockSigma S ≤ seedBlockSigma T := by
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  exact le_iSup_of_le j (le_iSup_of_le (h hj) le_rfl)

private theorem seedBlockSigma_le (S : Set GaussianSeedIndex) :
    seedBlockSigma S ≤ (inferInstance : MeasurableSpace GaussianSeedPath) :=
  iSup_le fun j => iSup_le fun _ => (measurable_pi_apply j).comap_le

private theorem seedEval_measurable_block {S : Set GaussianSeedIndex} {j : GaussianSeedIndex}
    (hj : j ∈ S) : Measurable[seedBlockSigma S] (fun ω : GaussianSeedPath => ω j) :=
  Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))

private theorem seedBlock_indepFun {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {S T : Set GaussianSeedIndex} (hST : Disjoint S T)
    {X : GaussianSeedPath → E} {Y : GaussianSeedPath → F}
    (hX : Measurable[seedBlockSigma S] X) (hY : Measurable[seedBlockSigma T] Y) :
    IndepFun X Y gaussianSeedLaw := by
  rw [IndepFun_iff_Indep]
  have hi := (iIndepFun_iff_iIndep _ _ gaussianSeedLaw).mp seedIndependence
  refine indep_of_indep_of_le ?_ hX.comap_le hY.comap_le
  exact indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) hi hST

private def factorSeeds (t : ℕ) (i : Fin 4) : Set GaussianSeedIndex :=
  {j | j.2 = i ∧ (j.1 = none ∨ ∃ r < t, j.1 = some r)}

private theorem gaussianFactor_measurable_block (t : ℕ) (i : Fin 4) :
    Measurable[seedBlockSigma (factorSeeds t i)] (gaussianFactor t i) := by
  induction t with
  | zero => exact seedEval_measurable_block (show (none,i) ∈ factorSeeds 0 i from ⟨rfl, Or.inl rfl⟩)
  | succ t ih =>
    have hm : factorSeeds t i ⊆ factorSeeds (t+1) i := by
      rintro j ⟨h, hj|⟨r, hr, hj⟩⟩
      · exact ⟨h, Or.inl hj⟩
      · exact ⟨h, Or.inr ⟨r, by omega, hj⟩⟩
    have hnew : (some t,i) ∈ factorSeeds (t+1) i := ⟨rfl, Or.inr ⟨t, by omega, rfl⟩⟩
    exact (measurable_const.mul (ih.mono (seedBlockSigma_mono hm) le_rfl)).add
      (seedEval_measurable_block hnew)

theorem gaussianFactor_measurable (t : ℕ) (i : Fin 4) : Measurable (gaussianFactor t i) :=
  (gaussianFactor_measurable_block t i).mono (seedBlockSigma_le _) le_rfl

private def gaussianPastSeeds (t : ℕ) : Set GaussianSeedIndex :=
  {j | j.1 = none ∨ ∃ r < t, j.1 = some r}

/-- The seed information available at factor time t, before innovation t. -/
abbrev gaussianPast (t : ℕ) : MeasurableSpace GaussianSeedPath :=
  seedBlockSigma (gaussianPastSeeds t)

theorem gaussianPast_mono {s t : ℕ} (h : s ≤ t) : gaussianPast s ≤ gaussianPast t :=
  seedBlockSigma_mono fun _ hk => hk.imp_right fun ⟨r, hr, he⟩ => ⟨r, hr.trans_le h, he⟩

theorem gaussianPast_le (t : ℕ) : gaussianPast t ≤ (inferInstance : MeasurableSpace GaussianSeedPath) :=
  seedBlockSigma_le _

theorem gaussianFactor_measurable_past (t : ℕ) (i : Fin 4) :
    Measurable[gaussianPast t] (gaussianFactor t i) :=
  (gaussianFactor_measurable_block t i).mono (seedBlockSigma_mono fun _ h => h.2) le_rfl

theorem gaussianInnovationCoord_measurable_past {s t : ℕ} (h : s < t) (i : Fin 4) :
    Measurable[gaussianPast t] (fun ω : GaussianSeedPath => ω (some s,i)) :=
  seedEval_measurable_block (show (some s,i) ∈ gaussianPastSeeds t from Or.inr ⟨s,h,rfl⟩)

theorem gaussianPast_indep_innovation {E : Type*} [MeasurableSpace E] {t : ℕ}
    {X : GaussianSeedPath → E} (hX : Measurable[gaussianPast t] X) :
    IndepFun X (innovationVector t) gaussianSeedLaw := by
  let indices : Set GaussianSeedIndex := Set.range fun i : Fin 4 => (some t, i)
  have hm : Measurable[seedBlockSigma indices] (innovationVector t) := by
    let _ : MeasurableSpace GaussianSeedPath := seedBlockSigma indices
    exact measurable_pi_iff.mpr fun i => seedEval_measurable_block (Set.mem_range_self i)
  refine seedBlock_indepFun ?_ hX hm
  rw [Set.disjoint_left]
  rintro _ h ⟨i, rfl⟩
  rcases h with h | ⟨r, hr, he⟩
  · contradiction
  · have := Option.some.inj he
    omega

theorem gaussianFactor_indep_next (t : ℕ) (i j : Fin 4) :
    IndepFun (gaussianFactor t i) (fun ω => ω (some t,j)) gaussianSeedLaw := by
  refine seedBlock_indepFun (S := factorSeeds t i) (T := {(some t,j)}) ?_
    (gaussianFactor_measurable_block t i) (seedEval_measurable_block (Set.mem_singleton _))
  rw [Set.disjoint_left]
  intro k hk h
  obtain rfl := Set.mem_singleton_iff.mp h
  rcases hk.2 with h | ⟨r, hr, he⟩
  · contradiction
  · have := Option.some.inj he
    omega

private theorem seedEval_hasLaw (j : GaussianSeedIndex) :
    HasLaw (fun ω : GaussianSeedPath => ω j) (seedMarginal j) gaussianSeedLaw :=
  ⟨(measurable_pi_apply j).aemeasurable, seedGaussianLaw j⟩

/-- Each state has the same centered Gaussian law as the chosen initialization. -/
theorem gaussianFactor_hasLaw (t : ℕ) (i : Fin 4) :
    HasLaw (gaussianFactor t i) (gaussianReal 0 (Real.toNNReal (stationaryVariance i))) gaussianSeedLaw := by
  induction t with
  | zero => exact seedEval_hasLaw (none,i)
  | succ t ih =>
    let a := autoregression i
    have hind := (gaussianFactor_indep_next t i i).comp
      (φ := fun x : ℝ => a*x) (ψ := id) (measurable_const.mul measurable_id) measurable_id
    have hξ : HasLaw (fun ω => ω (some t,i)) (gaussianReal 0 (Real.toNNReal (innovationVariance i)))
        gaussianSeedLaw := seedEval_hasLaw (some t,i)
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind (gaussianReal_const_mul ih a) hξ
    have hv : NNReal.mk (a^2) (sq_nonneg a) * Real.toNNReal (stationaryVariance i) +
        Real.toNNReal (innovationVariance i) = Real.toNNReal (stationaryVariance i) := by
      have hi : 0 ≤ innovationVariance i := seedVariance_pos (some t,i) |>.le
      apply NNReal.eq
      push_cast
      rw [Real.coe_toNNReal _ (stationaryVariance_pos i).le, Real.coe_toNNReal _ hi]
      have h := stationarySecondMoment_fixedPoint i i
      simp only [stationarySecondMoment, innovationSecondMoment, ite_true] at h
      nlinarith [h]
    refine ⟨(gaussianFactor_measurable (t+1) i).aemeasurable, ?_⟩
    rw [show gaussianFactor (t+1) i = ((fun x : ℝ => a*x) ∘ gaussianFactor t i) +
      (id ∘ fun ω => ω (some t,i)) from rfl]
    simpa only [mul_zero, add_zero, hv] using hsum

private def scoreInput (j : Fin 2) : Fin 4 := ⟨2*j.val+1, by omega⟩
private def scoreOutput (j : Fin 2) : Fin 4 := ⟨2*j.val, by omega⟩

private def scoreMultiplier (lag : Bool) (j : Fin 2) : ℝ :=
  rightTransition j j * (if lag then autoregression (scoreInput j) else 1)

/-- The row for the first off-diagonal entry of A₁ uses only row-two
predictors and row-one innovations in the original score blocks. -/
private theorem score_regressor (lag rightLag : Bool) (x ε : Fin 4 → ℝ) :
    (∑ r, ε r * paperRegressor lag rightLag x 2 r) =
      ∑ j : Fin 2, scoreMultiplier lag j * x (scoreInput j) * ε (scoreOutput j) := by
  rw [paperOffDiagonal_regressor]
  cases lag <;>
    norm_num [
      rightTransition, autoregression, scoreMultiplier, scoreInput, scoreOutput,
      Fin.sum_univ_succ]

private def scoreSeed (lag : Bool) {n : ℕ} (p : Fin n × Fin 2) : GaussianSeedIndex :=
  (some (p.1.val + if lag then 2 else 1), scoreOutput p.2)

private theorem scoreSeed_injective (lag : Bool) (n : ℕ) :
    Function.Injective (scoreSeed lag : Fin n × Fin 2 → GaussianSeedIndex) := by
  intro p q h
  have ht := Option.some.inj (congrArg Prod.fst h)
  have hc := congrArg Fin.val (congrArg Prod.snd h)
  apply Prod.ext
  · exact Fin.ext (Nat.add_right_cancel ht)
  · apply Fin.ext
    change 2*p.2.val = 2*q.2.val at hc
    omega

private def scoreCoefficients (lag : Bool) (n : ℕ) (ω : GaussianSeedPath)
    (p : Fin n × Fin 2) : ℝ :=
  (Real.sqrt n)⁻¹ * scoreMultiplier lag p.2 * gaussianFactor (p.1.val+1) (scoreInput p.2) ω

private def scoreInnovations (lag : Bool) (n : ℕ) (ω : GaussianSeedPath)
    (p : Fin n × Fin 2) : ℝ := ω (scoreSeed lag p)

private def predictorSeedBlock : Set GaussianSeedIndex := {q | q.2.val % 2 = 1}

private theorem scoreCoefficients_measurable_block (lag : Bool) (n : ℕ) :
    Measurable[seedBlockSigma predictorSeedBlock] (scoreCoefficients lag n) := by
  let _ : MeasurableSpace GaussianSeedPath := seedBlockSigma predictorSeedBlock
  apply measurable_pi_iff.mpr
  intro p
  have hsubset : factorSeeds (p.1.val+1) (scoreInput p.2) ⊆ predictorSeedBlock := by
    intro q hq
    change q.2.val % 2 = 1
    rw [hq.1]
    change (2*p.2.val+1) % 2 = 1
    omega
  exact measurable_const.mul
    ((gaussianFactor_measurable_block _ _).mono (seedBlockSigma_mono hsubset) le_rfl)

private theorem scoreInnovations_measurable_block (lag : Bool) (n : ℕ) :
    Measurable[seedBlockSigma (Set.range (scoreSeed lag : Fin n × Fin 2 → _))]
      (scoreInnovations lag n) := by
  let _ : MeasurableSpace GaussianSeedPath :=
    seedBlockSigma (Set.range (scoreSeed lag : Fin n × Fin 2 → _))
  exact measurable_pi_iff.mpr fun p => seedEval_measurable_block (Set.mem_range_self p)

private theorem scoreBlocks_independent (lag : Bool) (n : ℕ) :
    IndepFun (scoreCoefficients lag n) (scoreInnovations lag n) gaussianSeedLaw := by
  refine seedBlock_indepFun ?_ (scoreCoefficients_measurable_block lag n)
    (scoreInnovations_measurable_block lag n)
  rw [Set.disjoint_left]
  rintro _ h ⟨p, rfl⟩
  change (2*p.2.val) % 2 = 1 at h
  omega

private theorem scoreInnovations_hasLaw (lag : Bool) (n : ℕ) :
    HasLaw (scoreInnovations lag n) (Measure.pi fun p => seedMarginal (scoreSeed lag p))
      gaussianSeedLaw := by
  refine ⟨((scoreInnovations_measurable_block lag n).mono (seedBlockSigma_le _) le_rfl).aemeasurable, ?_⟩
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (scoreSeed_injective lag n)

/-- The normalized sum of the paper's latent-factor scores for (A₁)₁₂. -/
def offDiagonalScore (lag : Bool) (n : ℕ) (ω : GaussianSeedPath) : ℝ :=
  ∑ p : Fin n × Fin 2, scoreCoefficients lag n ω p * scoreInnovations lag n ω p

theorem offDiagonalScore_measurable (lag : Bool) (n : ℕ) :
    Measurable (offDiagonalScore lag n) := by
  have hW := (scoreCoefficients_measurable_block lag n).mono (seedBlockSigma_le _) le_rfl
  have hZ := (scoreInnovations_measurable_block lag n).mono (seedBlockSigma_le _) le_rfl
  exact Finset.measurable_sum _ fun p _ =>
    ((measurable_pi_apply p).comp hW).mul ((measurable_pi_apply p).comp hZ)

theorem offDiagonalScore_eq_paper (lag rightLag : Bool) (n : ℕ) (ω : GaussianSeedPath) :
    offDiagonalScore lag n ω = (Real.sqrt n)⁻¹ *
      ∑ t : Fin n, ∑ r : Fin 4,
        ω (some (t.val + if lag then 2 else 1),r) *
          paperRegressor lag rightLag (fun i => gaussianFactor (t.val+1) i ω) 2 r := by
  simp_rw [score_regressor]
  rw [offDiagonalScore, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [scoreCoefficients, scoreInnovations, scoreSeed]
  ring

/-- Conditional variance of the score when the predictor path is given. -/
def offDiagonalScoreVariance (lag : Bool) (n : ℕ) (ω : GaussianSeedPath) : ℝ :=
  ∑ p : Fin n × Fin 2, (scoreCoefficients lag n ω p)^2 * seedVariance (scoreSeed lag p)

private theorem offDiagonalScoreVariance_measurable (lag : Bool) (n : ℕ) :
    Measurable (offDiagonalScoreVariance lag n) := by
  have hW := (scoreCoefficients_measurable_block lag n).mono (seedBlockSigma_le _) le_rfl
  exact Finset.measurable_sum _ fun p _ =>
    (((measurable_pi_apply p).comp hW).pow_const 2).mul measurable_const

private theorem offDiagonalScoreVariance_nonneg (lag : Bool) (n : ℕ) (ω : GaussianSeedPath) :
    0 ≤ offDiagonalScoreVariance lag n ω :=
  Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (seedVariance_pos (scoreSeed lag p)).le

/-- Each conditional variance depends only on two empirical second moments. -/
theorem offDiagonalScoreVariance_eq_averages (lag : Bool) (n : ℕ) (ω : GaussianSeedPath) :
    offDiagonalScoreVariance lag n ω =
      (if lag then 16/25 else 1) * ((n : ℝ)⁻¹ * ∑ t : Fin n, (gaussianFactor (t.val+1) 1 ω)^2) +
      (if lag then 1/40 else 5/8) * ((n : ℝ)⁻¹ * ∑ t : Fin n, (gaussianFactor (t.val+1) 3 ω)^2) := by
  have hsqrt : ((Real.sqrt (n : ℝ))⁻¹)^2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [offDiagonalScoreVariance, Fintype.sum_prod_type, Finset.sum_comm]
  have h (j : Fin 2) (t : Fin n) :
      (scoreCoefficients lag n ω (t,j))^2 * seedVariance (scoreSeed lag (t,j)) =
        ((scoreMultiplier lag j)^2 * innovationVariance (scoreOutput j) * (n : ℝ)⁻¹) *
          (gaussianFactor (t.val+1) (scoreInput j) ω)^2 := by
    simp only [scoreCoefficients, mul_pow, hsqrt, seedVariance, scoreSeed]
    ring
  simp_rw [h, ← Finset.mul_sum]
  cases lag <;>
    norm_num [scoreMultiplier, scoreInput, scoreOutput, innovationVariance, autoregression,
      rightTransition, Fin.sum_univ_succ]
  all_goals ring

private theorem gaussianLinear_charFun {J : Type*} [Fintype J] (v : J → ℝ≥0) (a : J → ℝ)
    (u : ℝ) :
    charFun ((Measure.pi fun j => gaussianReal 0 (v j)).map
      (fun x : J → ℝ => ∑ j, a j * x j)) u =
      Complex.exp (-(∑ j, ((a j : ℂ)^2 * (v j : ℂ))) * (u : ℂ)^2 / 2) := by
  classical
  let ν := Measure.pi fun j => gaussianReal 0 (v j)
  have hi : iIndepFun (fun j (x : J → ℝ) => a j * x j) ν :=
    iIndepFun_pi (X := fun j x => a j * x) (fun _ => by fun_prop)
  have hmap (j : J) :
      ν.map (fun x : J → ℝ => a j * x j) =
        gaussianReal 0 (NNReal.mk ((a j)^2) (sq_nonneg _) * v j) := by
    have hj : HasLaw (fun x : J → ℝ => x j) (gaussianReal 0 (v j)) ν :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    simpa only [mul_zero] using (gaussianReal_const_mul hj (a j)).map_eq
  change charFun (ν.map (fun x : J → ℝ => ∑ j, a j * x j)) u = _
  have ham (j : J) : AEMeasurable (fun x : J → ℝ => a j * x j) ν :=
    (measurable_const.mul (measurable_pi_apply j)).aemeasurable
  rw [congrFun (hi.charFun_map_fun_sum_eq_prod ham) u]
  simp only [Finset.prod_apply, hmap, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [mul_zero, zero_mul, zero_sub, neg_mul, neg_div, Finset.sum_neg_distrib,
    Finset.sum_div, Finset.sum_mul]

/-- The score's characteristic function is the exact finite-sample mixture
of centered Gaussian characteristic functions with the given conditional variance. -/
theorem offDiagonalScore_charFun (lag : Bool) (n : ℕ) (u : ℝ) :
    charFun (gaussianSeedLaw.map (offDiagonalScore lag n)) u =
      ∫ ω, Complex.exp (-(offDiagonalScoreVariance lag n ω : ℂ) * (u : ℂ)^2 / 2)
        ∂gaussianSeedLaw := by
  let J := Fin n × Fin 2
  let W := scoreCoefficients lag n
  let Z := scoreInnovations lag n
  let μ := gaussianSeedLaw.map W
  let ν := Measure.pi fun p : J => seedMarginal (scoreSeed lag p)
  let g (p : (J → ℝ) × (J → ℝ)) : ℂ :=
    Complex.exp ((u : ℂ) * ((∑ j, p.1 j * p.2 j : ℝ) : ℂ) * Complex.I)
  let k (w : J → ℝ) : ℂ := Complex.exp
    (-Complex.ofReal (∑ p : J, (w p)^2 * seedVariance (scoreSeed lag p)) * (u : ℂ)^2 / 2)
  have hWm : Measurable W :=
    (scoreCoefficients_measurable_block lag n).mono (seedBlockSigma_le _) le_rfl
  have hW : HasLaw W μ gaussianSeedLaw := ⟨hWm.aemeasurable, rfl⟩
  have hZ : HasLaw Z ν gaussianSeedLaw := scoreInnovations_hasLaw lag n
  have hpair := (scoreBlocks_independent lag n).hasLaw_prod hW hZ
  have hg : Measurable g := by unfold g; fun_prop
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.map_apply hWm]⟩
  have hgi : Integrable g (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by
      simp [g, Complex.norm_exp_mul_I]
  have hginner (w : J → ℝ) : (∫ z, g (w,z) ∂ν) = k w := by
    let v (p : J) := Real.toNNReal (seedVariance (scoreSeed lag p))
    have h := gaussianLinear_charFun v w u
    change charFun (ν.map (fun z => ∑ p, w p * z p)) u = _ at h
    rw [charFun_apply_real, integral_map (by fun_prop : Measurable (fun z : J → ℝ => ∑ p, w p * z p)).aemeasurable
      (by fun_prop)] at h
    simpa [g, k, v, Real.coe_toNNReal _ (seedVariance_pos _).le] using h
  rw [charFun_apply_real, integral_map (offDiagonalScore_measurable lag n).aemeasurable (by fun_prop)]
  change (∫ ω, (g ∘ (fun ω => (W ω,Z ω))) ω ∂gaussianSeedLaw) = _
  rw [hpair.integral_comp hg.aestronglyMeasurable, integral_prod _ hgi]
  simp_rw [hginner]
  have hk : Measurable k := by unfold k; fun_prop
  simpa only [Function.comp_apply, k, W, offDiagonalScoreVariance] using
    (hW.integral_comp hk.aestronglyMeasurable).symm

/-- The conditional variances average to the variance of the original
score in each lag convention for every positive sample size. -/
theorem offDiagonalScoreVariance_expected (lag : Bool) {n : ℕ} (hn : 0 < n) :
    (∫ ω, offDiagonalScoreVariance lag n ω ∂gaussianSeedLaw) =
      if lag then 26/25 else 11 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hi (i : Fin 4) (t : Fin n) :
      Integrable (fun ω => (gaussianFactor (t.val+1) i ω)^2) gaussianSeedLaw := by
    have h := gaussianFactor_memLp_two (t.val+1) i
    simpa only [pow_two] using (h.fun_mul h : MemLp _ 1 _).integrable le_rfl
  have hm (i : Fin 4) :
      (∫ ω, (n : ℝ)⁻¹ * ∑ t : Fin n, (gaussianFactor (t.val+1) i ω)^2 ∂gaussianSeedLaw) =
        stationaryVariance i := by
    have h (t : Fin n) : (∫ ω, (gaussianFactor (t.val+1) i ω)^2 ∂gaussianSeedLaw) =
        stationaryVariance i := by
      simpa only [pow_two, stationarySecondMoment, ite_true] using
        gaussianFactor_second (t.val+1) i i
    rw [integral_const_mul, integral_finsetSum _ (fun t _ => hi i t)]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hint (i : Fin 4) :
      Integrable (fun ω => (n : ℝ)⁻¹ * ∑ t : Fin n, (gaussianFactor (t.val+1) i ω)^2)
        gaussianSeedLaw :=
    (integrable_finsetSum _ fun t _ => hi i t).const_mul _
  simp_rw [offDiagonalScoreVariance_eq_averages]
  rw [integral_add ((hint 1).const_mul _) ((hint 3).const_mul _)]
  simp only [integral_const_mul, hm]
  cases lag <;> norm_num [stationaryVariance, innovationVariance, autoregression]

/-- Convergence of the conditional variance in probability implies the
corresponding scalar Gaussian limit for the actual latent-factor score. -/
theorem offDiagonalScore_tendsto_of_variance (lag : Bool) (v : ℝ≥0)
    (h : TendstoInMeasure gaussianSeedLaw (offDiagonalScoreVariance lag) atTop (fun _ => (v : ℝ))) :
    TendstoInDistribution (offDiagonalScore lag) atTop (id : ℝ → ℝ)
      (fun _ => gaussianSeedLaw) (gaussianReal 0 v) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (offDiagonalScore_measurable lag n).aemeasurable) aemeasurable_id fun u => ?_
  rw [Measure.map_id]
  let f (x : ℝ) : ℂ := Complex.exp
    (Complex.ofReal (-(max x 0) * u^2 / 2))
  have hf : Continuous f := by unfold f; fun_prop
  have hb (x : ℝ) : ‖f x‖ ≤ 1 := by
    rw [show f x = Complex.exp (Complex.ofReal (-(max x 0) * u^2 / 2)) from rfl,
      Complex.norm_exp, Complex.ofReal_re, ← Real.exp_zero, Real.exp_le_exp]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right x 0)) (sq_nonneg u))
      (by norm_num)
  let k : BoundedContinuousFunction ℝ ℂ := BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ 2 fun x y =>
    (dist_le_norm_add_norm (f x) (f y)).trans (by linarith [hb x, hb y])
  have hkm : Measurable (k : ℝ → ℂ) := k.continuous.measurable
  have hu n :
      (∫ x, k x ∂(gaussianSeedLaw.map (offDiagonalScoreVariance lag n))) =
      charFun (gaussianSeedLaw.map (offDiagonalScore lag n)) u := by
    rw [offDiagonalScore_charFun, integral_map
      (offDiagonalScoreVariance_measurable lag n).aemeasurable hkm.aestronglyMeasurable]
    congr with ω
    change f (offDiagonalScoreVariance lag n ω) = _
    simp [f, max_eq_left (offDiagonalScoreVariance_nonneg lag n ω)]
  have hv :
      (∫ x, k x ∂(gaussianSeedLaw.map (fun _ => (v : ℝ)))) =
      charFun (gaussianReal 0 v) u := by
    rw [integral_map aemeasurable_const hkm.aestronglyMeasurable,
      integral_const, probReal_univ, one_smul, charFun_gaussianReal]
    change f v = _
    simp [f, neg_div]
  have hd := h.tendstoInDistribution fun n =>
    (offDiagonalScoreVariance_measurable lag n).aemeasurable
  have hk := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hd.tendsto k
  simpa only [ProbabilityMeasure.coe_mk, hu, hv] using hk

end

end PoetFormal.DynamicMatrixFactor
