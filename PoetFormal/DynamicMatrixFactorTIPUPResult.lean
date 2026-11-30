import PoetFormal.DynamicMatrixFactorTIPUPAlignment
import PoetFormal.DynamicMatrixFactorObservedLimit

/-! From the actual finite-sample iTIPUP fit to the lag moments of the paper's
two objectives. All bounds concern the one fixed Gaussian counterexample. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem bounded_const (c : ℝ) : BoundedInProbability observationLaw (fun _ _ => c) := by
  intro δ hδ
  refine ⟨|c|+1,by positivity,Eventually.of_forall fun T => ?_⟩
  have h : {ω : ObservationPath T | |c|+1 < |c|} = ∅ := by ext ω; simp
  rw [h,measureReal_empty]
  exact hδ.le

private theorem sampleMeanSquare_le_pairEnergy (x : ℕ → ℝ) (T : ℕ) (hT : 1 < T) :
    sampleCoordinateMeanSquare x T ≤ 2*tipupPairEnergy T (fun t => (x t)^2) := by
  let n := T-1
  have hn : n+1 = T := by dsimp only [n]; omega
  have hLast : (x (n+1))^2 ≤ ∑ k ∈ Finset.range n, (x (k+2))^2 := by
    have hi : n-1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.range n) => sq_nonneg (x (k+2))) hi
    simpa only [show n-1+2 = n+1 by omega] using h
  have hSum : (∑ k ∈ Finset.range T, (x (k+1))^2) ≤
      ∑ k ∈ Finset.range n, ((x (k+1))^2+(x (k+2))^2) := by
    rw [← hn,Finset.sum_range_succ,Finset.sum_add_distrib]
    exact add_le_add le_rfl hLast
  have hInv : (T : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact inv_anti₀ hn' (Nat.cast_le.mpr (Nat.sub_le _ _))
  unfold sampleCoordinateMeanSquare tipupPairEnergy
  change (T : ℝ)⁻¹*_ ≤ 2*((n : ℝ)⁻¹*∑ k ∈ Finset.range n, ((x (k+1))^2+(x (k+2))^2)/2)
  rw [← Finset.sum_div]
  exact (mul_le_mul hInv hSum (Finset.sum_nonneg fun k _ => sq_nonneg (x (k+1)))
    (by positivity)).trans_eq (by ring)

private def tipupObservedNorm (T : ℕ) (ω : ObservationPath T) (t : ℕ) : ℝ :=
  ‖tipupScaledObservation false T ω t‖

private def tipupProjectedNoiseNorm (T : ℕ) (ω : ObservationPath T) (t : ℕ) : ℝ :=
  let U := coordinateLoading T
  ‖(((T+2 : ℕ) : ℝ)⁻¹) • (Uᵀ*observationNoise T t ω*U)‖

private def tipupObservationEnergy (T : ℕ) (ω : ObservationPath T) : ℝ :=
  sampleCoordinateMeanSquare (tipupObservedNorm T ω) T

private def tipupNoiseEnergy (T : ℕ) (ω : ObservationPath T) : ℝ :=
  sampleCoordinateMeanSquare (tipupProjectedNoiseNorm T ω) T

private theorem tipupObservationEnergy_bounded :
    BoundedInProbability observationLaw tipupObservationEnergy := by
  apply tipupBounded_of_eventual_le (tipupBounded_mul (bounded_const 2)
    (gaussianTIPUP_scaledObservation_energy_bounded false))
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with T hT ω
  have hO : 0 ≤ tipupObservationEnergy T ω := sampleCoordinateMeanSquare_nonneg _ _
  rw [abs_of_nonneg hO,abs_of_nonneg (by
    unfold tipupPairEnergy; positivity)]
  exact sampleMeanSquare_le_pairEnergy (tipupObservedNorm T ω) T hT

private theorem tipupProjectedNoiseNorm_moment (T t : ℕ) :
    (∫ ω, (tipupProjectedNoiseNorm T ω t)^2 ∂observationLaw T) =
      4 / (((T+2 : ℕ) : ℝ)^2) := by
  simp only [tipupProjectedNoiseNorm,← matrixFrobenius_eq_norm,matrixFrobenius_sq,matrixEntrySquareSum]
  exact trueLoadingProjection_noise_energy T t

private theorem tipupNoiseEnergy_scaled_bounded :
    BoundedInProbability observationLaw (fun T ω => (T : ℝ)^2*tipupNoiseEnergy T ω) := by
  apply tipupBounded_of_mean (C := 4) (by norm_num)
  · intro T ω
    exact mul_nonneg (sq_nonneg _) (sampleCoordinateMeanSquare_nonneg _ _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
    have hi (t : ℕ) : Integrable (fun ω => (tipupProjectedNoiseNorm T ω t)^2) (observationLaw T) := by
      by_contra h
      have he := tipupProjectedNoiseNorm_moment T t
      rw [integral_undef h] at he
      exact (ne_of_gt (by positivity : 0 < 4/(((T+2 : ℕ) : ℝ)^2))) he.symm
    have hj : Integrable (tipupNoiseEnergy T) (observationLaw T) :=
      (integrable_finsetSum _ fun t _ => hi (t+1)).const_mul _
    refine ⟨hj.const_mul _, ?_⟩
    have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp only [tipupNoiseEnergy,sampleCoordinateMeanSquare,integral_const_mul,
      integral_finsetSum _ (fun t _ => hi (t+1)),tipupProjectedNoiseNorm_moment,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [← mul_assoc (T : ℝ)⁻¹,inv_mul_cancel₀ ht,one_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
    push_cast
    nlinarith only [show (0 : ℝ) ≤ T from Nat.cast_nonneg T]

private theorem tipupNoiseEnergy_bounded : BoundedInProbability observationLaw tipupNoiseEnergy := by
  apply tipupBounded_of_eventual_le tipupNoiseEnergy_scaled_bounded
  filter_upwards [eventually_ge_atTop 1] with T hT ω
  have hN : 0 ≤ tipupNoiseEnergy T ω := sampleCoordinateMeanSquare_nonneg _ _
  rw [abs_of_nonneg hN,abs_of_nonneg (mul_nonneg (sq_nonneg _) hN)]
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact le_mul_of_one_le_left hN (by nlinarith only [hT',sq_nonneg ((T : ℝ)-1)])

private def tipupFrameError (columns : Bool) (T : ℕ) (ω : ObservationPath T) : ℝ :=
  let V := if columns then (gaussianTIPUPOneSweep T ω).2 else (gaussianTIPUPOneSweep T ω).1
  ‖V*gaussianTIPUPRotation columns T ω-coordinateLoading T‖

private theorem tipupFrameError_scaled_bounded (columns : Bool) :
    BoundedInProbability observationLaw (fun T ω => (T : ℝ)*tipupFrameError columns T ω) := by
  simpa only [tipupFrameError,gaussianTIPUPRotation,gaussianTIPUPLoadingFit_eq_sweep] using
    gaussianTIPUPOneSweep_alignment_rate columns

private def tipupErrorEnergyBound (T : ℕ) (ω : ObservationPath T) : ℝ :=
  128*((T : ℝ)*(tipupFrameError false T ω+tipupFrameError true T ω))^2*tipupObservationEnergy T ω+
    32*((T : ℝ)^2*tipupNoiseEnergy T ω)

private def tipupTrueEnergyBound (T : ℕ) (ω : ObservationPath T) : ℝ :=
  512*tipupObservationEnergy T ω+32*tipupNoiseEnergy T ω

private theorem tipupErrorEnergyBound_bounded : BoundedInProbability observationLaw tipupErrorEnergyBound := by
  have h := tipupBounded_add (tipupFrameError_scaled_bounded false) (tipupFrameError_scaled_bounded true)
  have hs : BoundedInProbability observationLaw
      (fun T ω => ((T : ℝ)*(tipupFrameError false T ω+tipupFrameError true T ω))^2) := by
    simpa only [pow_two,mul_add] using tipupBounded_mul h h
  exact tipupBounded_add
    (tipupBounded_mul (tipupBounded_mul (bounded_const 128) hs) tipupObservationEnergy_bounded)
    (tipupBounded_mul (bounded_const 32) tipupNoiseEnergy_scaled_bounded)

private theorem tipupTrueEnergyBound_bounded : BoundedInProbability observationLaw tipupTrueEnergyBound :=
  tipupBounded_add (tipupBounded_mul (bounded_const 512) tipupObservationEnergy_bounded)
    (tipupBounded_mul (bounded_const 32) tipupNoiseEnergy_bounded)

private theorem sampleMeanSquare_le_of_sq_le (x y z : ℕ → ℝ) (T : ℕ) (a b : ℝ)
    (h : ∀ t, (x t)^2 ≤ a*(y t)^2+b*(z t)^2) :
    sampleCoordinateMeanSquare x T ≤ a*sampleCoordinateMeanSquare y T+b*sampleCoordinateMeanSquare z T := by
  unfold sampleCoordinateMeanSquare
  calc
    _ ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (a*(y (t+1))^2+b*(z (t+1))^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h (t+1)) (by positivity)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]; ring

private def tipupEstimated (T : ℕ) (ω : ObservationPath T) :=
  estimatedFactorVector (gaussianTIPUPLoadingFit false) (gaussianTIPUPLoadingFit true) T ω

private def tipupTruth (T : ℕ) (ω : ObservationPath T) :=
  rotatedTrueFactorVector (gaussianTIPUPRotation false) (gaussianTIPUPRotation true) T ω

private theorem tipupFactorErrorEnergy_le (T : ℕ) (ω : ObservationPath T) (i : Fin 4) :
    (T : ℝ)^2*sampleCoordinateMeanSquare (fun t => tipupEstimated T ω t i-tipupTruth T ω t i) T ≤
    tipupErrorEnergyBound T ω := by
  let A := tipupFrameError false T ω+tipupFrameError true T ω
  let X := tipupObservedNorm T ω
  let N := tipupProjectedNoiseNorm T ω
  have hi (t : ℕ) : (tipupEstimated T ω t i-tipupTruth T ω t i)^2 ≤ 128*A^2*(X t)^2+32*(N t)^2 := by
    have hp : |tipupEstimated T ω t i-tipupTruth T ω t i| ≤ 4*(2*A*X t+N t) :=
      gaussianTIPUPFactor_coordinateError_le T t ω i
    have h := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at h
    exact h.trans (by nlinarith only [sq_nonneg (2*A*X t-N t)])
  calc
    _ ≤ (T : ℝ)^2*(128*A^2*tipupObservationEnergy T ω+32*tipupNoiseEnergy T ω) :=
      mul_le_mul_of_nonneg_left (sampleMeanSquare_le_of_sq_le _ X N T (128*A^2) 32 hi) (sq_nonneg _)
    _ = _ := by unfold tipupErrorEnergyBound; dsimp only [A]; ring

private theorem tipupTruth_coordinate_le (T t : ℕ) (ω : ObservationPath T) (i : Fin 4) :
    |tipupTruth T ω t i| ≤ 16*tipupObservedNorm T ω t+4*tipupProjectedNoiseNorm T ω t := by
  let U := coordinateLoading T
  let R₁ := gaussianTIPUPRotation false T ω
  let R₂ := gaussianTIPUPRotation true T ω
  let F := factorMatrix (fun j => gaussianFactor t j ω.1)
  let X := tipupScaledObservation false T ω t
  let c : ℝ := ((T+2 : ℕ) : ℝ)⁻¹
  let N := c • (Uᵀ*observationNoise T t ω*U)
  have hU : Uᵀ*U = 1 := coordinateLoading_orthonormal T
  have hUn : ‖U‖ ≤ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
    rw [← matrixFrobenius_eq_norm,← trace_transpose_mul_eq_energy,hU,Matrix.trace_one]
    norm_num
  have he : F = Uᵀ*X*U-N := by
    have h := trueLoadingProjection_eq T t ω
    change c • (Uᵀ*observedMatrix T t ω*U) = F+N at h
    rw [show Uᵀ*X*U = c • (Uᵀ*observedMatrix T t ω*U) by
      simp only [X,tipupScaledObservation,observedTIPUPMode,Bool.false_eq_true,ite_false,
        Matrix.mul_smul,Matrix.smul_mul,c],h,add_sub_cancel_right]
  have hX : ‖Uᵀ*X*U‖ ≤ 4*‖X‖ := by
    have hx : ‖Uᵀ*X‖ ≤ 2*‖X‖ := (Matrix.frobenius_norm_mul Uᵀ X).trans (by
      rw [Matrix.frobenius_norm_transpose]
      exact mul_le_mul_of_nonneg_right hUn (norm_nonneg _))
    exact (Matrix.frobenius_norm_mul _ _).trans
      ((mul_le_mul hx hUn (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hF := (norm_sub_le (Uᵀ*X*U) N).trans (add_le_add hX le_rfl)
  rw [← he] at hF
  have hRotation : ‖R₁*F*R₂ᵀ‖ = ‖F‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Matrix.mul_assoc,frobenius_sq_mul_orthonormal R₁ _ (gaussianTIPUPRotation_orthonormal false T ω),
      ← Matrix.frobenius_norm_transpose (F*R₂ᵀ),Matrix.transpose_mul,Matrix.transpose_transpose,
      frobenius_sq_mul_orthonormal R₂ _ (gaussianTIPUPRotation_orthonormal true T ω),
      Matrix.frobenius_norm_transpose]
  have hi := matrix_entry_abs_le_frobenius (R₁*F*R₂ᵀ) (rowIndex i) (colIndex i)
  rw [matrixFrobenius_eq_norm,hRotation] at hi
  change |(R₁*F*R₂ᵀ) (rowIndex i) (colIndex i)| ≤ 16*‖X‖+4*‖N‖
  exact (hi.trans hF).trans (by nlinarith only [norm_nonneg X,norm_nonneg N])

private theorem tipupTrueEnergy_le (T : ℕ) (ω : ObservationPath T) (i : Fin 4) :
    sampleCoordinateMeanSquare (fun t => tipupTruth T ω t i) T ≤ tipupTrueEnergyBound T ω := by
  apply sampleMeanSquare_le_of_sq_le
  intro t
  have h := pow_le_pow_left₀ (abs_nonneg _) (tipupTruth_coordinate_le T t ω i) 2
  rw [sq_abs] at h
  exact h.trans (by nlinarith only [sq_nonneg (16*tipupObservedNorm T ω t-4*tipupProjectedNoiseNorm T ω t)])

/-- Uniform sample mean-square reconstruction at the rate required by the
lag-moment argument. Both fitted loadings use the same observed window. -/
theorem gaussianTIPUPFactor_sampleSquaredError_bounded (i : Fin 4) :
    BoundedInProbability observationLaw (fun T ω => (T : ℝ)^2 *
      sampleCoordinateMeanSquare (fun t => tipupEstimated T ω t i-tipupTruth T ω t i) T) := by
  apply tipupBounded_of_eventual_le tipupErrorEnergyBound_bounded
  refine Eventually.of_forall fun T ω => ?_
  have h₁ : 0 ≤ (T : ℝ)^2 * sampleCoordinateMeanSquare
      (fun t => tipupEstimated T ω t i-tipupTruth T ω t i) T :=
    mul_nonneg (sq_nonneg _) (sampleCoordinateMeanSquare_nonneg _ _)
  have h := tipupFactorErrorEnergy_le T ω i
  rw [abs_of_nonneg h₁,abs_of_nonneg (h₁.trans h)]
  exact h

private theorem scaledSqrt_mul_le {t u v a b : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : t^2*u ≤ a) (h₂ : v ≤ b) :
    t*Real.sqrt (u*v) ≤ Real.sqrt (a*b) := by
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hu hv),Real.sq_sqrt (mul_nonneg ha hb),← mul_assoc]
  exact mul_le_mul h₁ h₂ hv ha

private theorem tipupCommonLagMoment_scaled_le (T lag : ℕ) (ω : ObservationPath T) (i j : Fin 4)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 1 ≤ T)
    (hE : tipupErrorEnergyBound T ω ≤ a) (hF : tipupTrueEnergyBound T ω ≤ b) :
    (T : ℝ)*|paperLagMoment (tipupEstimated T ω) T lag i j-
      paperLagMoment (tipupTruth T ω) T lag i j| ≤ 2*Real.sqrt (a*b)+a := by
  let truth (k : Fin 4) := sampleCoordinateMeanSquare (fun t => tipupTruth T ω t k) T
  let err (k : Fin 4) := sampleCoordinateMeanSquare (fun t => tipupEstimated T ω t k-tipupTruth T ω t k) T
  have hf (k : Fin 4) : truth k ≤ b := (tipupTrueEnergy_le T ω k).trans hF
  have he (k : Fin 4) : (T : ℝ)^2*err k ≤ a := (tipupFactorErrorEnergy_le T ω k).trans hE
  have hNonF (k : Fin 4) : 0 ≤ truth k := sampleCoordinateMeanSquare_nonneg _ _
  have hNonE (k : Fin 4) : 0 ≤ err k := sampleCoordinateMeanSquare_nonneg _ _
  have ht : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have ht' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have he' : err j ≤ a := (le_mul_of_one_le_left (hNonE j)
    (by nlinarith only [ht',sq_nonneg ((T : ℝ)-1)])).trans (he j)
  have h₁ := scaledSqrt_mul_le ht (hNonE i) (hNonF j) ha.le hb.le (he i) (hf j)
  have h₂ : (T : ℝ)*Real.sqrt (truth i*err j) ≤ Real.sqrt (a*b) := by
    rw [mul_comm (truth i)]
    exact scaledSqrt_mul_le ht (hNonE j) (hNonF i) ha.le hb.le (he j) (hf i)
  have h₃ := scaledSqrt_mul_le ht (hNonE i) (hNonE j) ha.le ha.le (he i) he'
  rw [← pow_two,Real.sqrt_sq ha.le] at h₃
  have h := mul_le_mul_of_nonneg_left
    (paperLagMoment_reconstruction_error (tipupTruth T ω) (tipupEstimated T ω) T lag i j) ht
  change _ ≤ (T : ℝ)*(Real.sqrt (err i*truth j)+Real.sqrt (truth i*err j)+Real.sqrt (err i*err j)) at h
  rw [mul_add,mul_add] at h
  exact h.trans (by linarith only [h₁,h₂,h₃])

private theorem paperRate_two_mul_nat_ge_one (lag T : ℕ) (hT : 2 ≤ T) :
    1 ≤ 2*(T : ℝ)*paperProposition3Rate lag T := by
  let t : ℝ := T
  let d : ℝ := ((T+2 : ℕ) : ℝ)
  have ht₂ : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  change 2 ≤ t at ht₂
  have ht : 0 < t := by linarith only [ht₂]
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdt : t ≤ d := by dsimp only [t,d]; push_cast; linarith
  have h2d : d ≤ 2*t := by dsimp only [t,d]; push_cast; exact by linarith only [ht₂]
  have hS : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hLower : 1/(2*t) ≤ paperProposition3Rate lag T := by
    calc
      _ ≤ 1/d := div_le_div_of_nonneg_left zero_le_one hd h2d
      _ ≤ Real.sqrt d/(d*Real.sqrt t) := by
        apply (div_le_div_iff₀ hd (mul_pos hd hS)).2
        rw [one_mul,mul_comm (Real.sqrt d) d]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdt) hd.le
      _ ≤ _ := by
        unfold paperProposition3Rate
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  exact (div_le_iff₀' (by positivity : 0 < 2*t)).1 hLower

/-- The sample-moment rate used by Yu et al. Proposition 3 now follows for the actual
one-sweep iTIPUP fits in this witness. The same full-sample rotations serve every lag. -/
theorem gaussianTIPUPLagMomentRate (lag : ℕ) :
    ObservationLagMomentRate (gaussianTIPUPLoadingFit false) (gaussianTIPUPLoadingFit true)
      (gaussianTIPUPRotation false) (gaussianTIPUPRotation true) lag := by
  intro δ hδ
  have hδ₂ : 0 < δ/2 := by positivity
  obtain ⟨a,ha,hA⟩ := tipupErrorEnergyBound_bounded (δ/2) hδ₂
  obtain ⟨b,hb,hB⟩ := tipupTrueEnergyBound_bounded (δ/2) hδ₂
  let M := 2*Real.sqrt (a*b)+a
  have hM : 0 < M := by positivity
  refine ⟨4*M,by positivity,?_⟩
  filter_upwards [hA,hB,eventually_ge_atTop (max 2 (2*lag))] with T hAT hBT hT
  have hT₂ : 2 ≤ T := (le_max_left _ _).trans hT
  have hTlag : 2*lag ≤ T := (le_max_right _ _).trans hT
  have ht : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  let BadA := {ω : ObservationPath T | a < |tipupErrorEnergyBound T ω|}
  let BadB := {ω : ObservationPath T | b < |tipupTrueEnergyBound T ω|}
  have hsub : {ω | ∃ i j, 4*M*paperProposition3Rate lag T <
      |(paperLagMomentByPairs (tipupEstimated T ω) T lag-
        paperLagMomentByPairs (tipupTruth T ω) T lag) i j|} ⊆ BadA ∪ BadB := by
    intro ω hω
    by_contra! h
    simp only [Set.mem_union,not_or,BadA,BadB,Set.mem_ofPred_eq,not_lt] at h
    obtain ⟨i,j,hij⟩ := hω
    have hEa : tipupErrorEnergyBound T ω ≤ a := (le_abs_self _).trans h.1
    have hFb : tipupTrueEnergyBound T ω ≤ b := (le_abs_self _).trans h.2
    have hn := tipupCommonLagMoment_scaled_le T lag ω i j ha hb (by omega) hEa hFb
    let y := tipupEstimated T ω
    let x := tipupTruth T ω
    let D := paperLagMomentByPairs y T lag-paperLagMomentByPairs x T lag
    let q := ((T-lag : ℕ) : ℝ)/(T : ℝ)
    have he : paperLagMoment y T lag-paperLagMoment x T lag = q • D := by
      rw [paperLagMoment_eq_byPairs,paperLagMoment_eq_byPairs,← smul_sub]
    have hc : (T : ℝ)*|paperLagMoment y T lag i j-paperLagMoment x T lag i j| =
        ((T-lag : ℕ) : ℝ)*|D i j| := by
      change (T : ℝ)*|(paperLagMoment y T lag-paperLagMoment x T lag) i j| = _
      rw [he,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by dsimp only [q]; positivity),← mul_assoc]
      simp only [q,mul_div_cancel₀ _ ht.ne']
    change (T : ℝ)*|paperLagMoment y T lag i j-paperLagMoment x T lag i j| ≤ M at hn
    rw [hc] at hn
    have hPairs : (T : ℝ) ≤ 2*((T-lag : ℕ) : ℝ) := by exact_mod_cast (show T ≤ 2*(T-lag) by omega)
    have hScale : (T : ℝ)*|D i j| ≤ 2*M := by
      exact (mul_le_mul_of_nonneg_right hPairs (abs_nonneg _)).trans (by linarith only [hn])
    have hRate := mul_le_mul_of_nonneg_left (paperRate_two_mul_nat_ge_one lag T hT₂) (by positivity : 0 ≤ 2*M)
    have hBound : (T : ℝ)*|D i j| ≤ (T : ℝ)*(4*M*paperProposition3Rate lag T) :=
      hScale.trans (by nlinarith only [hRate])
    exact (not_lt_of_ge (le_of_mul_le_mul_left hBound ht)) hij
  have hSplit : δ/2+δ/2 = δ := by ring
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le BadA BadB).trans (hSplit ▸ add_le_add hAT hBT))

theorem gaussianTIPUPAlignedCoefficientPair_measurable (T : ℕ) (L R : ObservationPath T → M₂)
    (hL : Measurable L) (hR : Measurable R) :
    Measurable (fun ω => alignObservedCoefficientPair (gaussianTIPUPRotation false T ω)
      (gaussianTIPUPRotation true T ω) (L ω) (R ω)) := by
  let L₁ (ω : ObservationPath T) := (gaussianTIPUPRotation false T ω)ᵀ*L ω*gaussianTIPUPRotation false T ω
  let R₁ (ω : ObservationPath T) := (gaussianTIPUPRotation true T ω)ᵀ*R ω*gaussianTIPUPRotation true T ω
  have h₁ := gaussianTIPUPRotation_measurable false T
  have h₂ := gaussianTIPUPRotation_measurable true T
  have hL₁ : Measurable L₁ := matrix_mul_measurable _ _
    (matrix_mul_measurable _ _ (matrix_transpose_measurable _ h₁) hL) h₁
  have hR₁ : Measurable R₁ := matrix_mul_measurable _ _
    (matrix_mul_measurable _ _ (matrix_transpose_measurable _ h₂) hR) h₂
  have hNeg (A : ObservationPath T → M₂) (hA : Measurable A) : Measurable (fun ω => -A ω) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    exact (Matrix.measurable_apply.comp hA).neg
  exact (hL₁.prodMk hR₁).ite (measurableSet_le measurable_const (Matrix.measurable_apply.comp hL₁))
    ((hNeg L₁ hL₁).prodMk (hNeg R₁ hR₁))

/-- Counterexample for the original weighted least-squares objectives after the
actual iTIPUP first stage. The first-stage rate is a theorem, with the coefficient
fits quantified over all measurable global minimizers. -/
theorem gaussianTIPUP_variance_reversal
    (L R : Bool → (T : ℕ) → ObservationPath T → M₂)
    (hFit : ∀ lag, ObservationPaperGlobalFit (gaussianTIPUPLoadingFit false) (gaussianTIPUPLoadingFit true)
      lag (L lag) (R lag))
    (hMeas : ∀ lag T, Measurable (L lag T) ∧ Measurable (R lag T)) :
    let θ (lag : Bool) (T : ℕ) (ω : ObservationPath T) := Real.sqrt T *
      (alignObservedCoefficientPair (gaussianTIPUPRotation false T ω)
        (gaussianTIPUPRotation true T ω) (L lag T ω) (R lag T ω)).1 0 1
    TendstoInDistribution (θ false) atTop (id : ℝ → ℝ) observationLaw (gaussianReal 0 (11/4)) ∧
    TendstoInDistribution (θ true) atTop (id : ℝ → ℝ) observationLaw (gaussianReal 0 (650/289)) ∧
    (650/289 : ℝ) - 11/4 = -579/1156 ∧ (650/289 : ℝ) < 11/4 :=
  observationAlignedGlobalFit_variance_reversal (gaussianTIPUPLoadingFit false)
    (gaussianTIPUPLoadingFit true) (gaussianTIPUPRotation false) (gaussianTIPUPRotation true) L R
    (gaussianTIPUPRotation_orthonormal false) (gaussianTIPUPRotation_orthonormal true)
    (fun k _ => gaussianTIPUPLagMomentRate k) hFit (fun lag T =>
      (gaussianTIPUPAlignedCoefficientPair_measurable T (L lag T) (R lag T)
        (hMeas lag T).1 (hMeas lag T).2).aemeasurable)

end
end PoetFormal.DynamicMatrixFactor
