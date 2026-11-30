import PoetFormal.DCCBiasCovariance
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Finite-sample control of the actual uncentered shock second moment
in the stationary original-DCC targeting bias example. -/

open MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator MeasureTheory Topology

namespace PoetFormal.DCC

noncomputable section

private theorem integrable_bounded_biasPath {f : SeedPath 3 → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ ω, |f ω| ≤ C) : Integrable f biasPathLaw :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hC ω)

private def centeredPair (i j : Fin 2) (t : ℤ) (ω : SeedPath 3) : ℝ :=
  biasShockPath t ω i*biasShockPath t ω j-biasDccTarget (425/3208) i j

private def pairPersistence (i j : Fin 2) : ℝ := if i=j then 0 else 175/576

private theorem pairPersistence_nonneg (i j : Fin 2) : 0 ≤ pairPersistence i j := by
  unfold pairPersistence
  split <;> norm_num

private theorem pairPersistence_le (i j : Fin 2) : pairPersistence i j ≤ 1/2 := by
  unfold pairPersistence
  split <;> norm_num

private theorem centeredPair_bound (i j : Fin 2) (t : ℤ) (ω : SeedPath 3) :
    |centeredPair i j t ω| ≤ 3 := by
  have hi : |biasShockPath t ω i| ≤ 7/5 := biasInnovation_abs_le _ _ _ i
  have hj : |biasShockPath t ω j| ≤ 7/5 := biasInnovation_abs_le _ _ _ j
  have htarget : |biasDccTarget (425/3208) i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [biasDccTarget]
  unfold centeredPair
  have h := abs_sub (biasShockPath t ω i*biasShockPath t ω j) (biasDccTarget (425/3208) i j)
  rw [abs_mul] at h
  have hprod := mul_le_mul hi hj (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 7/5)
  linarith only [h,hprod,htarget]

private theorem centeredPair_measurable (i j : Fin 2) (t : ℤ) : Measurable (centeredPair i j t) :=
  (((measurable_pi_apply i).comp (biasShockPath_measurable t)).mul
    ((measurable_pi_apply j).comp (biasShockPath_measurable t))).sub_const _

private theorem centeredPair_seedPast_measurable (i j : Fin 2) {s t : ℤ} (hs : s < t) :
    Measurable[seedPast 3 t] (centeredPair i j s) :=
  (((measurable_pi_apply i).comp (biasShock_seedPast_measurable t s hs)).mul
    ((measurable_pi_apply j).comp (biasShock_seedPast_measurable t s hs))).sub_const _

private theorem biasCenteredPair_condMean (i j : Fin 2) (t : ℤ) :
    biasPathLaw[centeredPair i j t | seedPast 3 t] =ᵐ[biasPathLaw]
      fun ω => pairPersistence i j*centeredPair i j (t-1) ω := by
  let X := fun ω => biasShockPath t ω i*biasShockPath t ω j
  let A := biasDccTarget (425/3208) i j
  have hX : Integrable X biasPathLaw := integrable_bounded_biasPath
    (((measurable_pi_apply i).comp (biasShockPath_measurable t)).mul
      ((measurable_pi_apply j).comp (biasShockPath_measurable t)))
    (fun ω => by
      unfold X
      rw [abs_mul]
      exact mul_le_mul (biasInnovation_abs_le _ _ _ i) (biasInnovation_abs_le _ _ _ j)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 7/5))
  have h := condExp_sub hX (integrable_const A) (seedPast 3 t)
  rw [condExp_const (seedPast_le 3 t) A] at h
  filter_upwards [h,biasShock_condSecond_seedPast t i j] with ω hω hC
  refine hω.trans ?_
  rw [Pi.sub_apply,hC,biasTrueCovariance_apply]
  have hCross : biasShockPath (t-1) ω 0 * biasShockPath (t-1) ω 1 = (7/25)*biasState (t-1) ω :=
    biasInnovation_cross _ _ _
  have hCross' : biasShockPath (t-1) ω 1 * biasShockPath (t-1) ω 0 = (7/25)*biasState (t-1) ω :=
    (mul_comm _ _).trans hCross
  fin_cases i <;> fin_cases j <;> norm_num [A,biasDccTarget,pairPersistence,centeredPair]
  · rw [hCross]
    ring
  · rw [hCross']
    ring

private def centeredPairInnovation (i j : Fin 2) (t : ℤ) (ω : SeedPath 3) : ℝ :=
  centeredPair i j t ω-pairPersistence i j*centeredPair i j (t-1) ω

private theorem centeredPairInnovation_bound (i j : Fin 2) (t : ℤ) (ω : SeedPath 3) :
    |centeredPairInnovation i j t ω| ≤ 5 := by
  unfold centeredPairInnovation
  have hp := pairPersistence_nonneg i j
  have hq := pairPersistence_le i j
  exact (abs_sub _ _).trans (by
    rw [abs_mul,abs_of_nonneg hp]
    have h := mul_le_mul hq (centeredPair_bound i j (t-1) ω) (abs_nonneg _) (by norm_num)
    linarith only [h,centeredPair_bound i j t ω])

private theorem centeredPairInnovation_measurable (i j : Fin 2) (t : ℤ) :
    Measurable (centeredPairInnovation i j t) :=
  (centeredPair_measurable i j t).sub ((centeredPair_measurable i j (t-1)).const_mul _)

private theorem centeredPairInnovation_condMean (i j : Fin 2) (t : ℤ) :
    biasPathLaw[centeredPairInnovation i j t | seedPast 3 t] =ᵐ[biasPathLaw] fun _ => (0 : ℝ) := by
  have hI (s : ℤ) := integrable_bounded_biasPath (centeredPair_measurable i j s) (centeredPair_bound i j s)
  have hm := (centeredPair_seedPast_measurable i j (show t-1 < t by omega)).const_mul (pairPersistence i j)
  have h := condExp_sub (hI t) ((hI (t-1)).const_mul (pairPersistence i j)) (seedPast 3 t)
  rw [condExp_of_stronglyMeasurable (seedPast_le 3 t) hm.stronglyMeasurable
    ((hI (t-1)).const_mul (pairPersistence i j))] at h
  filter_upwards [h,biasCenteredPair_condMean i j t] with ω hω ht
  exact hω.trans (by rw [Pi.sub_apply,ht,sub_self])

private theorem innovation_product_integrable (i j : Fin 2) (s t : ℤ) :
    Integrable (fun ω => centeredPairInnovation i j s ω*centeredPairInnovation i j t ω) biasPathLaw :=
  integrable_bounded_biasPath ((centeredPairInnovation_measurable i j s).mul
    (centeredPairInnovation_measurable i j t)) fun ω => by
    rw [abs_mul]
    exact mul_le_mul (centeredPairInnovation_bound i j s ω) (centeredPairInnovation_bound i j t ω)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)

private theorem innovation_cross_integral_zero (i j : Fin 2) {s t : ℤ} (hst : s < t) :
    (∫ ω, centeredPairInnovation i j t ω*centeredPairInnovation i j s ω ∂biasPathLaw) = 0 := by
  have hm : Measurable[seedPast 3 t] (centeredPairInnovation i j s) :=
    (centeredPair_seedPast_measurable i j hst).sub
      ((centeredPair_seedPast_measurable i j (show s-1 < t by omega)).const_mul _)
  have ha := condExp_mul_of_stronglyMeasurable_right (m := seedPast 3 t) hm.stronglyMeasurable
    (innovation_product_integrable i j t s)
    (integrable_bounded_biasPath (centeredPairInnovation_measurable i j t) (centeredPairInnovation_bound i j t))
  rw [← integral_condExp (seedPast_le 3 t)]
  refine (integral_congr_ae ha).trans ?_
  have he : (fun ω => biasPathLaw[centeredPairInnovation i j t | seedPast 3 t] ω *
      centeredPairInnovation i j s ω) =ᵐ[biasPathLaw] fun _ => (0 : ℝ) := by
    filter_upwards [centeredPairInnovation_condMean i j t] with ω hω
    rw [hω,zero_mul]
  exact (integral_congr_ae he).trans (by simp)

private def innovationSum (i j : Fin 2) (n : ℕ) (ω : SeedPath 3) : ℝ :=
  ∑ k ∈ Finset.range n, centeredPairInnovation i j ((k : ℤ)+1) ω

private def centeredSum (i j : Fin 2) (n : ℕ) (ω : SeedPath 3) : ℝ :=
  ∑ k ∈ Finset.range n, centeredPair i j ((k : ℤ)+1) ω

private theorem innovationSum_integral_square (i j : Fin 2) (n : ℕ) :
    (∫ ω, (innovationSum i j n ω)^2 ∂biasPathLaw) ≤ 25*n := by
  let S := Finset.range n
  let R (k : ℕ) := centeredPairInnovation i j ((k : ℤ)+1)
  have hi (k l : ℕ) : Integrable (fun ω => R k ω*R l ω) biasPathLaw :=
    innovation_product_integrable i j _ _
  have ho (k l : ℕ) (hne : k ≠ l) : (∫ ω, R k ω*R l ω ∂biasPathLaw) = 0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · simp_rw [mul_comm (R k _)]
      exact innovation_cross_integral_zero i j (by omega : (k : ℤ)+1 < (l : ℤ)+1)
    · exact innovation_cross_integral_zero i j (by omega : (l : ℤ)+1 < (k : ℤ)+1)
  have hd (k : ℕ) : (∫ ω, R k ω*R k ω ∂biasPathLaw) ≤ 25 := by
    calc
      _ ≤ ∫ _ : SeedPath 3, (25 : ℝ) ∂biasPathLaw := by
        apply integral_mono (hi k k) (integrable_const _)
        intro ω
        have h := centeredPairInnovation_bound i j ((k : ℤ)+1) ω
        change |R k ω| ≤ 5 at h
        change R k ω*R k ω ≤ 25
        rw [← sq,← sq_abs]
        nlinarith [abs_nonneg (R k ω)]
      _ = _ := by simp
  change (∫ ω, (∑ k ∈ S, R k ω)^2 ∂biasPathLaw) ≤ _
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hi k l)]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ l)]
  calc
    _ = ∑ k ∈ S, ∫ ω, R k ω*R k ω ∂biasPathLaw := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Finset.sum_eq_single_of_mem k hk (fun l _ hl => ho k l hl.symm)
    _ ≤ ∑ _ ∈ S, (25 : ℝ) := Finset.sum_le_sum fun k _ => hd k
    _ = _ := by simp [S,mul_comm]

private theorem centeredSum_identity (i j : Fin 2) (n : ℕ) (ω : SeedPath 3) :
    (1-pairPersistence i j)*centeredSum i j n ω =
      innovationSum i j n ω + pairPersistence i j*(centeredPair i j 0 ω-centeredPair i j n ω) := by
  induction n with
  | zero => simp [centeredSum,innovationSum]
  | succ n ih =>
    simp only [centeredSum,innovationSum,Finset.sum_range_succ,centeredPairInnovation] at ih ⊢
    rw [Nat.cast_succ]
    simp only [add_sub_cancel_right] at ih ⊢
    rw [mul_add,ih]
    ring

private theorem centeredSum_square_integral_le (i j : Fin 2) (n : ℕ) :
    (∫ ω, (centeredSum i j n ω)^2 ∂biasPathLaw) ≤ 8*(25*n+9) := by
  have hSumMeas : Measurable (centeredSum i j n) :=
    Finset.measurable_fun_sum _ (fun k _ => centeredPair_measurable i j _)
  have hInnMeas : Measurable (innovationSum i j n) :=
    Finset.measurable_fun_sum _ (fun k _ => centeredPairInnovation_measurable i j _)
  have hSum (ω : SeedPath 3) : |centeredSum i j n ω| ≤ 3*n := by
    unfold centeredSum
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (s := Finset.range n) fun k _ => centeredPair_bound i j ((k : ℤ)+1) ω).trans_eq
        (by simp [mul_comm]))
  have hInn (ω : SeedPath 3) : |innovationSum i j n ω| ≤ 5*n := by
    unfold innovationSum
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (s := Finset.range n) fun k _ => centeredPairInnovation_bound i j ((k : ℤ)+1) ω).trans_eq
        (by simp [mul_comm]))
  have hiS : Integrable (fun ω => (centeredSum i j n ω)^2) biasPathLaw :=
    integrable_bounded_biasPath (hSumMeas.pow_const 2) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hSum ω) 2
  have hiI : Integrable (fun ω => (innovationSum i j n ω)^2) biasPathLaw :=
    integrable_bounded_biasPath (hInnMeas.pow_const 2) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hInn ω) 2
  have hb (ω : SeedPath 3) : (centeredSum i j n ω)^2 ≤ 8*((innovationSum i j n ω)^2+9) := by
    let w := pairPersistence i j*(centeredPair i j 0 ω-centeredPair i j n ω)
    have hp := pairPersistence_nonneg i j
    have hl := pairPersistence_le i j
    have hw : |w| ≤ 3 := by
      unfold w
      rw [abs_mul,abs_of_nonneg hp]
      have h := (abs_sub _ _).trans (add_le_add (centeredPair_bound i j 0 ω) (centeredPair_bound i j n ω))
      exact (mul_le_mul hl h (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hw2 : w^2 ≤ 9 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hw 2).trans_eq (by norm_num)
    have hid := congrArg (fun a : ℝ => a^2) (centeredSum_identity i j n ω)
    change ((1-pairPersistence i j)*centeredSum i j n ω)^2 = (innovationSum i j n ω+w)^2 at hid
    rw [mul_pow] at hid
    have hBound : (1/4 : ℝ) ≤ (1-pairPersistence i j)^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2)
        (by linarith : (1/2 : ℝ) ≤ 1-pairPersistence i j) 2
      norm_num at h
      exact h
    have hProd := mul_le_mul_of_nonneg_right hBound (sq_nonneg (centeredSum i j n ω))
    nlinarith only [hid,hProd,hw2,sq_nonneg (innovationSum i j n ω-w)]
  calc
    _ ≤ ∫ ω, 8*((innovationSum i j n ω)^2+9) ∂biasPathLaw :=
      integral_mono hiS ((hiI.add (integrable_const _)).const_mul _) hb
    _ = 8*((∫ ω, (innovationSum i j n ω)^2 ∂biasPathLaw)+9) := by
      rw [integral_const_mul,integral_add hiI (integrable_const _)]
      simp
    _ ≤ _ := by linarith only [innovationSum_integral_square i j n]

private theorem biasSampleTarget_error_eq {n : ℕ} (hn : 0 < n) (ω : SeedPath 3) (i j : Fin 2) :
    standardizedShockTarget (biasGarchInput ω) n i j-biasDccTarget (425/3208) i j =
      centeredSum i j n ω/(n : ℝ) := by
  rw [standardizedShockTarget_entry]
  simp only [standardizedShockSample,biasGarchInput_standardized]
  unfold centeredSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [centeredPair,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hc : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- The actual uncentered target converges to the biased population
matrix. The bound holds for each entry over the original sample window. -/
theorem biasSampleTarget_meanSquare_le {n : ℕ} (hn : 0 < n) (i j : Fin 2) :
    (∫ ω, (standardizedShockTarget (biasGarchInput ω) n i j-biasDccTarget (425/3208) i j)^2
      ∂biasPathLaw) ≤ 272/(n : ℝ) := by
  simp_rw [biasSampleTarget_error_eq hn,div_pow]
  rw [integral_div]
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_div_of_nonneg_right (centeredSum_square_integral_le i j n) (sq_nonneg _)).trans
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  have hprod : (272/(n : ℝ))*(n : ℝ)^2 = 272*n := by field_simp
  rw [hprod]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem biasSampleTarget_opNorm_tail {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    biasPathLaw.real {ω | ε < ‖standardizedShockTarget (biasGarchInput ω) n-biasDccTarget (425/3208)‖}
      ≤ 1088/((n : ℝ)*ε^2) := by
  let A (ω : SeedPath 3) := standardizedShockTarget (biasGarchInput ω) n-biasDccTarget (425/3208)
  have hi (i j : Fin 2) : Integrable (fun ω => (A ω i j)^2) biasPathLaw := by
    have hmeas : Measurable (centeredSum i j n) :=
      Finset.measurable_fun_sum _ (fun k _ => centeredPair_measurable i j _)
    have hBound (ω : SeedPath 3) : |centeredSum i j n ω| ≤ 3*(n : ℝ) := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (s := Finset.range n) fun k _ => centeredPair_bound i j ((k : ℤ)+1) ω).trans_eq
          (by simp [mul_comm]))
    have h := (integrable_bounded_biasPath (hmeas.pow_const 2) (fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound ω) 2)).div_const ((n : ℝ)^2)
    simpa only [A,Matrix.sub_apply,biasSampleTarget_error_eq hn,div_pow] using h
  have h := matrix_euclidean_norm_scaled_tail biasPathLaw A (by decide) hn
    (ε := ε/2) (half_pos hε) hi (biasSampleTarget_meanSquare_le hn)
  have hε' : (ε/2)*(2 : ℝ) = ε := by ring
  simp only [Nat.cast_ofNat,hε'] at h
  have heq : 272/((n : ℝ)*(ε/2)^2) = 1088/((n : ℝ)*ε^2) := by ring
  rw [heq] at h
  exact h

end
end PoetFormal.DCC
