import PoetFormal.DynamicMatrixFactorTIPUPSVD

/-! The same-sample perturbation of both sequential iTIPUP updates for the
Gaussian counterexample, using the literal Algorithm 1 sweep. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius BigOperators Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

theorem tipupBounded_of_eventual_le
    {X Y : (T : ℕ) → ObservationPath T → ℝ} (hY : BoundedInProbability observationLaw Y)
    (hXY : ∀ᶠ T in atTop, ∀ ω, |X T ω| ≤ |Y T ω|) :
    BoundedInProbability observationLaw X := by
  intro δ hδ
  obtain ⟨a,ha,h⟩ := hY δ hδ
  refine ⟨a,ha,?_⟩
  filter_upwards [h,hXY] with T hT hle
  exact (measureReal_mono (fun ω hw => lt_of_lt_of_le hw (hle ω)) (measure_ne_top _ _)).trans hT

private theorem tipupBounded_binary {X Y : (T : ℕ) → ObservationPath T → ℝ}
    (hX : BoundedInProbability observationLaw X) (hY : BoundedInProbability observationLaw Y)
    (f : ℝ → ℝ → ℝ) (hpos : ∀ a b, 0 < a → 0 < b → 0 < f a b)
    (hle : ∀ x y a b, |x| ≤ a → |y| ≤ b → |f x y| ≤ f a b) :
    BoundedInProbability observationLaw (fun T ω => f (X T ω) (Y T ω)) := by
  intro δ hδ
  have hp : 0 < δ/2 := by positivity
  obtain ⟨a,ha,hA⟩ := hX (δ/2) hp
  obtain ⟨b,hb,hB⟩ := hY (δ/2) hp
  refine ⟨f a b,hpos a b ha hb,?_⟩
  filter_upwards [hA,hB] with T haT hbT
  let A := {ω : ObservationPath T | a < |X T ω|}
  let B := {ω : ObservationPath T | b < |Y T ω|}
  have hsub : {ω | f a b < |f (X T ω) (Y T ω)|} ⊆ A ∪ B := by
    intro ω hω
    by_contra! h
    simp only [A,B,Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at h
    exact (not_lt_of_ge (hle _ _ _ _ h.1 h.2)) hω
  have hsplit : δ/2+δ/2 = δ := by ring
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le A B).trans (hsplit ▸ add_le_add haT hbT))

theorem tipupBounded_add {X Y : (T : ℕ) → ObservationPath T → ℝ}
    (hX : BoundedInProbability observationLaw X) (hY : BoundedInProbability observationLaw Y) :
    BoundedInProbability observationLaw (fun T ω => X T ω+Y T ω) :=
  tipupBounded_binary hX hY (·+·) (fun _ _ => add_pos)
    (fun _ _ _ _ hx hy => (abs_add_le _ _).trans (add_le_add hx hy))

theorem tipupBounded_mul {X Y : (T : ℕ) → ObservationPath T → ℝ}
    (hX : BoundedInProbability observationLaw X) (hY : BoundedInProbability observationLaw Y) :
    BoundedInProbability observationLaw (fun T ω => X T ω*Y T ω) :=
  tipupBounded_binary hX hY (·*·) (fun _ _ => mul_pos) (fun x y _ _ hx hy => by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx))

theorem tipupBounded_of_mean {X : (T : ℕ) → ObservationPath T → ℝ} {C : ℝ}
    (hC : 0 < C) (hn : ∀ T ω, 0 ≤ X T ω)
    (h : ∀ᶠ T in atTop, Integrable (X T) (observationLaw T) ∧
      (∫ ω, X T ω ∂observationLaw T) ≤ C) : BoundedInProbability observationLaw X := by
  intro δ hδ
  let a := C/δ
  have ha : 0 < a := div_pos hC hδ
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with T hT
  have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall (hn T)) hT.1 a
  have hsub : {ω | a < |X T ω|} ⊆ {ω | a ≤ X T ω} := by
    intro ω hω
    simpa only [Set.mem_ofPred_eq,abs_of_nonneg (hn T ω)] using (show a < |X T ω| from hω).le
  have hbound := (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((le_div_iff₀' ha).mpr (hmark.trans hT.2))
  simpa only [a, div_div_cancel₀ hC.ne'] using hbound

private theorem frobenius_meanSquare_of_entries {Ω : Type*} [MeasurableSpace Ω] {d e : ℕ}
    (μ : Measure Ω) (X : Ω → Matrix (Fin d) (Fin e) ℝ) (v : Fin d → Fin e → ℝ)
    (hi : ∀ i j, Integrable (fun ω => (X ω i j)^2) μ)
    (hv : ∀ i j, (∫ ω, (X ω i j)^2 ∂μ) = v i j) :
    Integrable (fun ω => ‖X ω‖^2) μ ∧ (∫ ω, ‖X ω‖^2 ∂μ) = ∑ i, ∑ j, v i j := by
  simp_rw [← matrixFrobenius_eq_norm, matrixFrobenius_sq, matrixEntrySquareSum]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j),hv]

private theorem normalizedTIPUPNoise_entry_square (columns : Bool) (T t : ℕ) (i j : Fin (T+2)) :
    Integrable (fun ω => (normalizedTIPUPNoise columns T ω t i j)^2) (observationLaw T) ∧
    (∫ ω, (normalizedTIPUPNoise columns T ω t i j)^2 ∂observationLaw T) =
      (((T+2 : ℕ) : ℝ)⁻¹)^2 := by
  let d : ℝ := ((T+2 : ℕ) : ℝ)
  let p := if columns then (j,i) else (i,j)
  have he (ω : ObservationPath T) : normalizedTIPUPNoise columns T ω t i j = d⁻¹*ω.2 t p := by
    cases columns <;> rfl
  have hLp := observationNoiseCoord_memLp_two T t p
  have hi : Integrable (fun ω : ObservationPath T => (ω.2 t p)^2) (observationLaw T) := by
    simpa only [pow_two] using ((hLp.fun_mul hLp) : MemLp _ 1 _).integrable le_rfl
  simp only [he,mul_pow,integral_const_mul,observationNoiseCoord_square,mul_one]
  exact ⟨hi.const_mul _,rfl⟩

private theorem normalizedNoise_submatrix_meanSquare (columns : Bool) (T t e : ℕ)
    (j : Fin e → Fin (T+2)) :
    let X (ω : ObservationPath T) := (normalizedTIPUPNoise columns T ω t).submatrix id j
    Integrable (fun ω => ‖X ω‖^2) (observationLaw T) ∧
    (∫ ω, ‖X ω‖^2 ∂observationLaw T) = (e : ℝ)/((T+2 : ℕ) : ℝ) := by
  intro X
  have h := frobenius_meanSquare_of_entries (observationLaw T) X
    (fun _ _ => (((T+2 : ℕ) : ℝ)⁻¹)^2)
    (fun i k => (normalizedTIPUPNoise_entry_square columns T t i (j k)).1)
    (fun i k => (normalizedTIPUPNoise_entry_square columns T t i (j k)).2)
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (((T+2 : ℕ) : ℝ)) ≠ 0 by positivity]

private theorem normalizedTIPUPNoise_projected_meanSquare (columns : Bool) (T t : ℕ) :
    let N (ω : ObservationPath T) := normalizedTIPUPNoise columns T ω t * coordinateLoading T
    Integrable (fun ω => ‖N ω‖^2) (observationLaw T) ∧
    (∫ ω, ‖N ω‖^2 ∂observationLaw T) = 2/((T+2 : ℕ) : ℝ) := by
  have he (ω : ObservationPath T) : normalizedTIPUPNoise columns T ω t * coordinateLoading T =
      (normalizedTIPUPNoise columns T ω t).submatrix id (loadingIndex T) := by
    ext i j
    simp [Matrix.mul_apply,Matrix.submatrix_apply,coordinateLoading_eq,mul_ite]
  simpa only [he,Nat.cast_ofNat] using normalizedNoise_submatrix_meanSquare columns T t 2 (loadingIndex T)

/-- Average of the endpoint energies over the pairs in the lag-one statistic. -/
def tipupPairEnergy (T : ℕ) (v : ℕ → ℝ) : ℝ :=
  ((T-1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (T-1), (v (t+1)+v (t+2))/2

private theorem tipupPairEnergy_mono (T : ℕ) {v w : ℕ → ℝ} (h : ∀ t, v t ≤ w t) :
    tipupPairEnergy T v ≤ tipupPairEnergy T w := by
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
  exact div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

private theorem tipupPairEnergy_mean_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℕ) (V : ℕ → Ω → ℝ) (hT : 1 < T) {C : ℝ}
    (hi : ∀ t, Integrable (V t) μ) (hC : ∀ t, (∫ ω, V t ω ∂μ) ≤ C) :
    Integrable (fun ω => tipupPairEnergy T (fun t => V t ω)) μ ∧
    (∫ ω, tipupPairEnergy T (fun t => V t ω) ∂μ) ≤ C := by
  let n := T-1
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by dsimp [n]; omega)
  have hs (t : ℕ) : Integrable (fun ω => (V (t+1) ω+V (t+2) ω)/2) μ :=
    ((hi _).add (hi _)).div_const _
  refine ⟨(integrable_finsetSum _ fun t _ => hs t).const_mul _, ?_⟩
  unfold tipupPairEnergy
  rw [integral_const_mul,integral_finsetSum _ (fun t _ => hs t)]
  simp_rw [integral_div,integral_add (hi _) (hi _)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ _t ∈ Finset.range n, C := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
      calc
        _ ≤ (C+C)/2 := div_le_div_of_nonneg_right (add_le_add (hC _) (hC _)) (by norm_num)
        _ = _ := by ring
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
      inv_mul_cancel₀ hn,one_mul]

private theorem lagOneCrossMoment_norm_le_pairEnergy {d e : ℕ}
    (X : ℕ → Matrix (Fin d) (Fin e) ℝ) (T : ℕ) :
    ‖tipupLagOneCrossMoment X X T‖ ≤ tipupPairEnergy T (fun t => ‖X t‖^2) := by
  let c : ℝ := ((T-1 : ℕ) : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  unfold tipupLagOneCrossMoment tipupPairEnergy
  rw [norm_smul,Real.norm_eq_abs,show |((T-1 : ℕ) : ℝ)⁻¹| = c from abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)) hc
  refine (Matrix.frobenius_norm_mul _ _).trans ?_
  rw [Matrix.frobenius_norm_transpose]
  nlinarith only [sq_nonneg (‖X (t+1)‖-‖X (t+2)‖)]

def tipupScaledObservation (columns : Bool) (T : ℕ) (ω : ObservationPath T) (t : ℕ) :=
  (((T+2 : ℕ) : ℝ)⁻¹) • observedTIPUPMode columns T ω t

private def tipupObservedSignal (columns : Bool) (T : ℕ) (ω : ObservationPath T) (t : ℕ) :=
  coordinateLoading T*tipupFactorMode columns (fun i => gaussianFactor t i ω.1)*(coordinateLoading T)ᵀ

private theorem tipupObservedSignal_energy (columns : Bool) (T t : ℕ) :
    let S (ω : ObservationPath T) := ‖tipupObservedSignal columns T ω t‖^2
    Integrable S (observationLaw T) ∧ (∫ ω, S ω ∂observationLaw T) ≤ 64 := by
  let F (ω : ObservationPath T) := tipupFactorMode columns (fun i => gaussianFactor t i ω.1)
  let U := coordinateLoading T
  have hU : Uᵀ*U = 1 := coordinateLoading_orthonormal T
  have he (ω : ObservationPath T) : ‖tipupObservedSignal columns T ω t‖^2 = ‖F ω‖^2 := by
    change ‖U*F ω*Uᵀ‖^2 = ‖F ω‖^2
    rw [Matrix.mul_assoc,frobenius_sq_mul_orthonormal U _ hU,
      ← Matrix.frobenius_norm_transpose (F ω*Uᵀ),Matrix.transpose_mul,Matrix.transpose_transpose,
      frobenius_sq_mul_orthonormal U _ hU, Matrix.frobenius_norm_transpose]
  have hFst : HasLaw (Prod.fst : ObservationPath T → GaussianSeedPath) gaussianSeedLaw
      (observationLaw T) := ⟨measurable_fst.aemeasurable,observationLaw_map_fst T⟩
  have hEntry (i : Fin 4) : Integrable (fun ω : ObservationPath T => (gaussianFactor t i ω.1)^2)
      (observationLaw T) ∧ (∫ ω : ObservationPath T, (gaussianFactor t i ω.1)^2 ∂observationLaw T) ≤ 16 := by
    have hLp := hFst.memLp_comp (gaussianFactor_memLp_two t i)
    have hInt : Integrable (fun ω : ObservationPath T => (gaussianFactor t i ω.1)^2) (observationLaw T) := by
      simpa only [pow_two,Function.comp_apply] using ((hLp.fun_mul hLp) : MemLp _ 1 _).integrable le_rfl
    refine ⟨hInt, ?_⟩
    change (∫ ω, ((fun x => gaussianFactor t i x ^ 2) ∘ Prod.fst) ω ∂observationLaw T) ≤ 16
    rw [hFst.integral_comp ((gaussianFactor_measurable t i).pow_const 2).aestronglyMeasurable,
      show (∫ x, gaussianFactor t i x ^ 2 ∂gaussianSeedLaw) = stationaryVariance i by
        simpa only [pow_two,stationarySecondMoment,ite_true] using gaussianFactor_second t i i]
    fin_cases i <;> norm_num [stationaryVariance,innovationVariance,autoregression]
  have hEntry' (i j : Fin 2) : Integrable (fun ω => (F ω i j)^2) (observationLaw T) ∧
      (∫ ω, (F ω i j)^2 ∂observationLaw T) ≤ 16 := by
    simp only [F,tipupFactorMode_apply]
    exact hEntry _
  have h := matrix_entry_square_integral_le (T := 1) (observationLaw T) F (L := 16)
    (fun i j => (hEntry' i j).1) (fun i j => by simpa using (hEntry' i j).2)
  change Integrable (fun ω => ‖tipupObservedSignal columns T ω t‖^2) (observationLaw T) ∧ _
  simp_rw [he]
  simpa only [← matrixFrobenius_eq_norm,matrixFrobenius_sq,Nat.cast_ofNat,Nat.cast_one,
    div_one,show (2 : ℝ)*2*16 = 64 by norm_num] using h

/-- The pair energy of the normalized observations is bounded in probability in
either orientation, uniformly in the growing observation dimension. -/
theorem gaussianTIPUP_scaledObservation_energy_bounded (columns : Bool) :
    BoundedInProbability observationLaw (fun T ω =>
      tipupPairEnergy T (fun t => ‖tipupScaledObservation columns T ω t‖^2)) := by
  let V (T t : ℕ) (ω : ObservationPath T) :=
    2*‖tipupObservedSignal columns T ω t‖^2 + 2*‖normalizedTIPUPNoise columns T ω t‖^2
  let Y (T : ℕ) (ω : ObservationPath T) := tipupPairEnergy T (fun t => V T t ω)
  have hY : BoundedInProbability observationLaw Y := by
    apply tipupBounded_of_mean (C := 130) (by norm_num)
    · intro T ω
      unfold Y tipupPairEnergy V
      positivity
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with T hT
      apply tipupPairEnergy_mean_le (observationLaw T) T (V T) hT
      · intro t
        have hS := tipupObservedSignal_energy columns T t
        have hN := normalizedNoise_submatrix_meanSquare columns T t (T+2) id
        change Integrable (fun ω => 2*‖tipupObservedSignal columns T ω t‖^2 +
          2*‖normalizedTIPUPNoise columns T ω t‖^2) (observationLaw T)
        exact (hS.1.const_mul _).add (hN.1.const_mul _)
      · intro t
        have hS := tipupObservedSignal_energy columns T t
        have hN := (normalizedNoise_submatrix_meanSquare columns T t (T+2) id).2
        change (∫ ω, ‖normalizedTIPUPNoise columns T ω t‖^2 ∂observationLaw T) =
          ((T+2 : ℕ) : ℝ)/((T+2 : ℕ) : ℝ) at hN
        change (∫ ω, V T t ω ∂observationLaw T) ≤ 130
        have hS' : Integrable (fun ω => 2*‖tipupObservedSignal columns T ω t‖^2) (observationLaw T) :=
          hS.1.const_mul _
        have hN' : Integrable (fun ω => 2*‖normalizedTIPUPNoise columns T ω t‖^2) (observationLaw T) :=
          (normalizedNoise_submatrix_meanSquare columns T t (T+2) id).1.const_mul _
        simp only [V,integral_add hS' hN',integral_const_mul,hN,div_self (by positivity : (((T+2 : ℕ) : ℝ)) ≠ 0)]
        linarith only [hS.2]
  apply tipupBounded_of_eventual_le hY
  refine Eventually.of_forall fun T ω => ?_
  have hnon (v : ℕ → ℝ) (hv : ∀ t, 0 ≤ v t) : 0 ≤ tipupPairEnergy T v := by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ =>
      div_nonneg (add_nonneg (hv _) (hv _)) (by norm_num))
  rw [abs_of_nonneg (hnon _ (fun _ => sq_nonneg _)),abs_of_nonneg (hnon _ (fun _ => by unfold V; positivity))]
  apply tipupPairEnergy_mono
  intro t
  have he : tipupScaledObservation columns T ω t = tipupObservedSignal columns T ω t +
      normalizedTIPUPNoise columns T ω t := normalized_observedTIPUPMode_eq columns T ω t
  have hNorm := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
    (tipupObservedSignal columns T ω t) (normalizedTIPUPNoise columns T ω t)) 2
  rw [he]
  unfold V
  nlinarith only [hNorm,sq_nonneg (‖tipupObservedSignal columns T ω t‖-
    ‖normalizedTIPUPNoise columns T ω t‖)]

private theorem gaussianTIPUP_projectedNoise_rate (columns : Bool) :
    BoundedInProbability observationLaw (fun T ω =>
      let N (t : ℕ) := normalizedTIPUPNoise columns T ω t*coordinateLoading T
      (T : ℝ)*‖tipupLagOneCrossMoment N N T‖) := by
  let V (T t : ℕ) (ω : ObservationPath T) :=
    ‖normalizedTIPUPNoise columns T ω t*coordinateLoading T‖^2
  let E (T : ℕ) (ω : ObservationPath T) := tipupPairEnergy T (fun t => V T t ω)
  have hE (T : ℕ) (ω : ObservationPath T) : 0 ≤ E T ω := by
    unfold E tipupPairEnergy V
    positivity
  have h : BoundedInProbability observationLaw (fun T ω => (T : ℝ)*E T ω) := by
    apply tipupBounded_of_mean (C := 2) (by norm_num)
    · exact fun T ω => mul_nonneg (Nat.cast_nonneg _) (hE T ω)
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with T hT
      have hv := tipupPairEnergy_mean_le (observationLaw T) T (V T) hT
        (fun t => (normalizedTIPUPNoise_projected_meanSquare columns T t).1)
        (fun t => (normalizedTIPUPNoise_projected_meanSquare columns T t).2.le)
      refine ⟨hv.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hv.2 (Nat.cast_nonneg T)).trans ?_
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),Nat.cast_add]
      linarith
  apply tipupBounded_of_eventual_le h
  refine Eventually.of_forall fun T ω => ?_
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hE T ω))]
  exact mul_le_mul_of_nonneg_left (lagOneCrossMoment_norm_le_pairEnergy _ T) (Nat.cast_nonneg _)

private theorem gaussianTIPUP_mixed_rate (columns factorFirst : Bool) :
    BoundedInProbability observationLaw (fun T ω =>
      let S := tipupObservedSignal columns T ω
      let N := normalizedTIPUPNoise columns T ω
      (T : ℝ)*‖if factorFirst then tipupLagOneCrossMoment S N T else tipupLagOneCrossMoment N S T‖) := by
  let C := ∑ i : Fin 4, stationaryVariance i
  have hC : 0 < C := Finset.sum_pos (fun i _ => stationaryVariance_pos i) (by simp)
  intro δ hδ
  let a := 1+C/δ
  have ha : 0 < a := by positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with T hT
  refine (tipupTerm_scaledTail hT (fun ω =>
    ‖if factorFirst then tipupLagOneCrossMoment (tipupObservedSignal columns T ω)
      (normalizedTIPUPNoise columns T ω) T else
      tipupLagOneCrossMoment (normalizedTIPUPNoise columns T ω) (tipupObservedSignal columns T ω) T‖)
    hC ha (gaussianTIPUP_mixed_frobenius_second columns T hT factorFirst)).trans ?_
  apply (div_le_iff₀ (sq_pos_of_pos ha)).2
  have ha' : 1 ≤ a := le_add_of_nonneg_right (div_nonneg hC.le hδ.le)
  have hg : C ≤ δ*a := by dsimp only [a]; field_simp; linarith only [hδ]
  exact hg.trans (mul_le_mul_of_nonneg_left (by nlinarith only [ha',sq_nonneg (a-1)]) hδ.le)

private theorem tipupLagOne_rightProjection_left_signal_eq {d e r : ℕ}
    (S N : ℕ → Matrix (Fin d) (Fin e) ℝ) (U : Matrix (Fin e) (Fin r) ℝ) (T : ℕ)
    (hS : ∀ t, S t*(U*Uᵀ) = S t) :
    tipupLagOneCrossMoment (fun t => S t*U) (fun t => N t*U) T = tipupLagOneCrossMoment S N T := by
  simp only [tipupLagOneCrossMoment,Matrix.transpose_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, ← Matrix.mul_assoc (S _),hS]

private theorem tipupLagOne_rightProjection_right_signal_eq {d e r : ℕ}
    (S N : ℕ → Matrix (Fin d) (Fin e) ℝ) (U : Matrix (Fin e) (Fin r) ℝ) (T : ℕ)
    (hS : ∀ t, S t*(U*Uᵀ) = S t) :
    tipupLagOneCrossMoment (fun t => N t*U) (fun t => S t*U) T = tipupLagOneCrossMoment N S T := by
  have he (t : ℕ) : (U*Uᵀ)*(S t)ᵀ = (S t)ᵀ := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using
      congrArg Matrix.transpose (hS t)
  simp only [tipupLagOneCrossMoment,Matrix.transpose_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ,he]

private def tipupTrueSignalMatrix (columns : Bool) (T : ℕ) (ω : ObservationPath T) :=
  coordinateLoading T * tipupSignalStatistic columns T ω.1 * (coordinateLoading T)ᵀ

private def tipupProjectedStatistic (columns : Bool)
    (V : (T : ℕ) → ObservationPath T → Matrix (Fin (T+2)) (Fin 2) ℝ)
    (T : ℕ) (ω : ObservationPath T) :=
  let X (t : ℕ) := observedTIPUPMode columns T ω t * V T ω
  tipupLagOneCrossMoment X X T

private theorem tipupProjectedStatistic_normalize (columns : Bool)
    (V : (T : ℕ) → ObservationPath T → Matrix (Fin (T+2)) (Fin 2) ℝ)
    (T : ℕ) (ω : ObservationPath T) :
    let X (t : ℕ) := tipupScaledObservation columns T ω t * V T ω
    ((((T+2 : ℕ) : ℝ)⁻¹)^2) • tipupProjectedStatistic columns V T ω = tipupLagOneCrossMoment X X T := by
  intro X
  simp only [X,tipupScaledObservation,Matrix.smul_mul,tipupLagOneCrossMoment_smul,pow_two,
    tipupProjectedStatistic]

private theorem gaussianTIPUP_trueProjected_remainder (columns : Bool) :
    BoundedInProbability observationLaw (fun T ω =>
      let X (t : ℕ) := tipupScaledObservation columns T ω t * coordinateLoading T
      (T : ℝ)*‖tipupLagOneCrossMoment X X T-tipupTrueSignalMatrix columns T ω‖) := by
  apply tipupBounded_of_eventual_le (tipupBounded_add
    (tipupBounded_add (gaussianTIPUP_mixed_rate columns true) (gaussianTIPUP_mixed_rate columns false))
    (gaussianTIPUP_projectedNoise_rate columns))
  refine Eventually.of_forall fun T ω => ?_
  let U := coordinateLoading T
  let S := tipupObservedSignal columns T ω
  let N := normalizedTIPUPNoise columns T ω
  let X := tipupScaledObservation columns T ω
  have hUX (t : ℕ) : X t*U = S t*U+N t*U := by
    dsimp only [X,tipupScaledObservation,S,N]
    rw [normalized_observedTIPUPMode_eq,Matrix.add_mul]
    rfl
  have hS (t : ℕ) : S t*(U*Uᵀ) = S t := by
    dsimp only [S,tipupObservedSignal]
    have hU : Uᵀ*U = 1 := coordinateLoading_orthonormal T
    change (U * _ * Uᵀ)*(U*Uᵀ) = U * _ * Uᵀ
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U,hU,Matrix.one_mul]
  have hSignal : tipupLagOneCrossMoment S S T = tipupTrueSignalMatrix columns T ω :=
    tipupLagOneCrossMoment_loaded U U _ _ T (coordinateLoading_orthonormal T)
  have he : tipupLagOneCrossMoment (fun t => X t*U) (fun t => X t*U) T-
      tipupTrueSignalMatrix columns T ω = tipupLagOneCrossMoment S N T+tipupLagOneCrossMoment N S T+
      tipupLagOneCrossMoment (fun t => N t*U) (fun t => N t*U) T := by
    simp only [hUX,tipupLagOneCrossMoment_signal_noise,
      tipupLagOne_rightProjection_left_signal_eq S S U T hS,
      tipupLagOne_rightProjection_left_signal_eq S N U T hS,
      tipupLagOne_rightProjection_right_signal_eq S N U T hS,hSignal]
    abel
  change |(T : ℝ)*‖tipupLagOneCrossMoment (fun t => X t*U) (fun t => X t*U) T -
    tipupTrueSignalMatrix columns T ω‖| ≤ |(T : ℝ)*‖tipupLagOneCrossMoment S N T‖+
    (T : ℝ)*‖tipupLagOneCrossMoment N S T‖+
    (T : ℝ)*‖tipupLagOneCrossMoment (fun t => N t*U) (fun t => N t*U) T‖|
  rw [he]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (Nat.cast_nonneg T)).trans_eq ?_
  ring

private theorem tipupProjectionReplacement_rate (columns : Bool)
    (V : (T : ℕ) → ObservationPath T → Matrix (Fin (T+2)) (Fin 2) ℝ)
    (hV : BoundedInProbability observationLaw (fun T ω =>
      (T : ℝ)*‖coordinateLoading T*(coordinateLoading T)ᵀ - V T ω*(V T ω)ᵀ‖)) :
    BoundedInProbability observationLaw (fun T ω =>
      let X := tipupScaledObservation columns T ω
      (T : ℝ)*‖tipupLagOneCrossMoment (fun t => X t*V T ω) (fun t => X t*V T ω) T -
        tipupLagOneCrossMoment (fun t => X t*coordinateLoading T) (fun t => X t*coordinateLoading T) T‖) := by
  apply tipupBounded_of_eventual_le (tipupBounded_mul hV (gaussianTIPUP_scaledObservation_energy_bounded columns))
  refine Eventually.of_forall fun T ω => ?_
  let X := tipupScaledObservation columns T ω
  let U := coordinateLoading T
  let c : ℝ := ((T-1 : ℕ) : ℝ)⁻¹
  have hE : 0 ≤ tipupPairEnergy T (fun t => ‖X t‖^2) := by unfold tipupPairEnergy; positivity
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (mul_nonneg (by positivity) hE)]
  have h := tipupProjectedInput_sub_le X (V T ω) U T
  rw [norm_sub_rev (V T ω*(V T ω)ᵀ) (U*Uᵀ)] at h
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg T)).trans ?_
  have he : c * (∑ t ∈ Finset.range (T-1), ‖X (t+1)‖*‖X (t+2)‖) ≤
      tipupPairEnergy T (fun t => ‖X t‖^2) := by
    apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
    nlinarith only [sq_nonneg (‖X (t+1)‖-‖X (t+2)‖)]
  simpa only [X,U,c,mul_assoc] using mul_le_mul_of_nonneg_left he
    (mul_nonneg (Nat.cast_nonneg T) (norm_nonneg _))

private theorem gaussianTIPUP_updatedProjector_rate (columns : Bool)
    (V : (T : ℕ) → ObservationPath T → Matrix (Fin (T+2)) (Fin 2) ℝ)
    (hV : BoundedInProbability observationLaw (fun T ω =>
      (T : ℝ)*‖coordinateLoading T*(coordinateLoading T)ᵀ - V T ω*(V T ω)ᵀ‖)) :
    BoundedInProbability observationLaw (fun T ω =>
      let W := tipupLeftRankTwo (tipupProjectedStatistic columns V T ω)
      (T : ℝ)*‖coordinateLoading T*(coordinateLoading T)ᵀ - W*Wᵀ‖) := by
  apply tipupLoading_projector_rate (fun T ω => tipupLeftRankTwo (tipupProjectedStatistic columns V T ω))
    (fun _ _ => tipupLeftRankTwo_orthonormal _)
  apply tipupLeftRankTwo_space_rate columns (tipupProjectedStatistic columns V)
  apply tipupBounded_of_eventual_le (tipupBounded_add (tipupProjectionReplacement_rate columns V hV)
    (gaussianTIPUP_trueProjected_remainder columns))
  refine Eventually.of_forall fun T ω => ?_
  rw [tipupProjectedStatistic_normalize]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  let X := tipupScaledObservation columns T ω
  let Y := tipupLagOneCrossMoment (fun t => X t*V T ω) (fun t => X t*V T ω) T
  let Z := tipupLagOneCrossMoment (fun t => X t*coordinateLoading T) (fun t => X t*coordinateLoading T) T
  let S := tipupTrueSignalMatrix columns T ω
  change (T : ℝ)*‖Y-S‖ ≤ (T : ℝ)*‖Y-Z‖+(T : ℝ)*‖Z-S‖
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm_sub] using dist_triangle Y Z S) (Nat.cast_nonneg _)

/-- Both outputs after Algorithm 1's sequential iTIPUP sweep preserve the
O_P(1/T) rate for the actual loading projector. -/
theorem gaussianTIPUPOneSweep_projector_rate :
    let rate (V : (T : ℕ) → ObservationPath T → Matrix (Fin (T+2)) (Fin 2) ℝ) :=
      BoundedInProbability observationLaw (fun T ω =>
        (T : ℝ)*‖coordinateLoading T*(coordinateLoading T)ᵀ-V T ω*(V T ω)ᵀ‖)
    rate (fun T ω => (gaussianTIPUPOneSweep T ω).1) ∧
    rate (fun T ω => (gaussianTIPUPOneSweep T ω).2) := by
  have hr := gaussianTIPUP_updatedProjector_rate false (gaussianTIPUPInitialLoading true)
    (gaussianTIPUPInitialLoading_projector_rate true)
  exact ⟨hr,gaussianTIPUP_updatedProjector_rate true (fun T ω => (gaussianTIPUPOneSweep T ω).1) hr⟩

/-- The sequential updates after a given number of complete sweeps of Algorithm 1. -/
def gaussianTIPUPAfterSweeps (j : ℕ) (T : ℕ) (ω : ObservationPath T) :
    Matrix (Fin (T+2)) (Fin 2) ℝ × Matrix (Fin (T+2)) (Fin 2) ℝ :=
  match j with
  | 0 => (gaussianTIPUPInitialLoading false T ω, gaussianTIPUPInitialLoading true T ω)
  | j+1 =>
    let V := gaussianTIPUPAfterSweeps j T ω
    let X (t : ℕ) := observedTIPUPMode false T ω t*V.2
    let row := tipupLeftRankTwo (tipupLagOneCrossMoment X X T)
    let Y (t : ℕ) := observedTIPUPMode true T ω t*row
    (row,tipupLeftRankTwo (tipupLagOneCrossMoment Y Y T))

theorem gaussianTIPUPAfterSweeps_one (T : ℕ) (ω : ObservationPath T) :
    gaussianTIPUPAfterSweeps 1 T ω = gaussianTIPUPOneSweep T ω := rfl

/-- Loading projector error on the sample-size scale of the counterexample. -/
def tipupProjectorError (T : ℕ) (V : Matrix (Fin (T+2)) (Fin 2) ℝ) : ℝ :=
  (T : ℝ)*‖coordinateLoading T*(coordinateLoading T)ᵀ-V*Vᵀ‖

theorem gaussianTIPUPAfterSweeps_projector_rate (j : ℕ) :
    BoundedInProbability observationLaw (fun T ω => tipupProjectorError T (gaussianTIPUPAfterSweeps j T ω).1) ∧
    BoundedInProbability observationLaw (fun T ω => tipupProjectorError T (gaussianTIPUPAfterSweeps j T ω).2) := by
  induction j with
  | zero => exact ⟨gaussianTIPUPInitialLoading_projector_rate false,gaussianTIPUPInitialLoading_projector_rate true⟩
  | succ j ih =>
    have hr := gaussianTIPUP_updatedProjector_rate false (fun T ω => (gaussianTIPUPAfterSweeps j T ω).2) ih.2
    exact ⟨hr,gaussianTIPUP_updatedProjector_rate true (fun T ω => (gaussianTIPUPAfterSweeps (j+1) T ω).1) hr⟩

private theorem tipupBounded_finChoice {J : ℕ} (X : Fin (J+1) → (T : ℕ) → ObservationPath T → ℝ)
    (hX : ∀ j, BoundedInProbability observationLaw (X j))
    (stop : (T : ℕ) → ObservationPath T → Fin (J+1)) :
    BoundedInProbability observationLaw (fun T ω => X (stop T ω) T ω) := by
  intro δ hδ
  let b := δ/((J+1 : ℕ) : ℝ)
  have hb : 0 < b := by positivity
  choose a ha hA using fun j => hX j b hb
  let M := 1+∑ j, a j
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (ha j).le)
  have hAll : ∀ᶠ T in atTop, ∀ j, (observationLaw T).real {ω | a j < |X j T ω|} ≤ b :=
    eventually_all.2 hA
  refine ⟨M,hM,?_⟩
  filter_upwards [hAll] with T hT
  let A (j : Fin (J+1)) := {ω | a j < |X j T ω|}
  have hsub : {ω | M < |X (stop T ω) T ω|} ⊆ ⋃ j, A j := by
    intro ω hw
    apply Set.mem_iUnion.mpr
    refine ⟨stop T ω,?_⟩
    change a (stop T ω) < |X (stop T ω) T ω|
    exact lt_of_le_of_lt ((Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ _)).trans
      (le_add_of_nonneg_left zero_le_one)) hw
  calc
    _ ≤ (observationLaw T).real (⋃ j, A j) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j, (observationLaw T).real (A j) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _j : Fin (J+1), b := Finset.sum_le_sum fun j _ => hT j
    _ = _ := by
      simp only [b,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

/-- The projector rate holds for any data-dependent termination bounded by a fixed
number of sweeps. In particular it covers the paper's tolerance stopping rule. -/
theorem gaussianTIPUPBoundedStop_projector_rate (J : ℕ)
    (stop : (T : ℕ) → ObservationPath T → Fin (J+1)) :
    BoundedInProbability observationLaw (fun T ω =>
      tipupProjectorError T (gaussianTIPUPAfterSweeps (stop T ω).val T ω).1) ∧
    BoundedInProbability observationLaw (fun T ω =>
      tipupProjectorError T (gaussianTIPUPAfterSweeps (stop T ω).val T ω).2) :=
  ⟨tipupBounded_finChoice _ (fun j => (gaussianTIPUPAfterSweeps_projector_rate j.val).1) stop,
    tipupBounded_finChoice _ (fun j => (gaussianTIPUPAfterSweeps_projector_rate j.val).2) stop⟩

end
end PoetFormal.DynamicMatrixFactor
