import PoetFormal.DCCIdentifiableFactorFullPanel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Concrete dimensions and strong/weak loadings for the fixed-terminal panel.
All sampling sizes are used, and the one weak support has cardinality
exactly the integer square root of the total asset dimension. -/

open Filter
open scoped BigOperators Topology MeasureTheory

namespace PoetFormal.DCC

noncomputable section

def identifiableEighthRoot (n : ℕ) : ℕ := n.sqrt.sqrt.sqrt
def identifiableGrowthM (n : ℕ) : ℕ := identifiableEighthRoot n + 3
def identifiableGrowthD (n : ℕ) : ℕ := (identifiableGrowthM n)^2 - 2

private theorem le_eighthRoot_iff (a n : ℕ) : a ≤ identifiableEighthRoot n ↔ a^8 ≤ n := by
  simp only [identifiableEighthRoot, Nat.le_sqrt', ← pow_mul]

theorem identifiableEighthRoot_bounds (n : ℕ) :
    (identifiableEighthRoot n)^8 ≤ n ∧ n < (identifiableEighthRoot n+1)^8 :=
  ⟨(le_eighthRoot_iff _ _).1 le_rfl, lt_of_not_ge fun h => (Nat.not_succ_le_self _)
    ((le_eighthRoot_iff _ _).2 h)⟩

theorem identifiableEighthRoot_tendsto : Tendsto identifiableEighthRoot atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k^8)] with n hn
  exact (le_eighthRoot_iff k n).2 hn

theorem identifiableGrowthM_tendsto : Tendsto identifiableGrowthM atTop atTop :=
  (tendsto_add_atTop_nat 3).comp identifiableEighthRoot_tendsto

private theorem growthM_ge_three (n : ℕ) : 3 ≤ identifiableGrowthM n := by
  unfold identifiableGrowthM
  omega

theorem identifiableGrowth_assets (n : ℕ) : 2+identifiableGrowthD n = (identifiableGrowthM n)^2 := by
  have hs := Nat.pow_le_pow_left (growthM_ge_three n) 2
  unfold identifiableGrowthD
  omega

theorem identifiableGrowth_weak_support (n : ℕ) : Nat.sqrt (2+identifiableGrowthD n) = identifiableGrowthM n := by
  rw [identifiableGrowth_assets, Nat.sqrt_eq']

private theorem growthD_ge (n : ℕ) : identifiableGrowthM n+1 ≤ identifiableGrowthD n := by
  have h := growthM_ge_three n
  have hA := identifiableGrowth_assets n
  nlinarith [Nat.mul_self_le_mul_self h]

def identifiableGrowthAux (n : ℕ) : Fin (identifiableGrowthD n) :=
  ⟨identifiableGrowthD n-1, by have h := growthD_ge n; omega⟩

theorem identifiableGrowth_aux_outside (n : ℕ) : identifiableGrowthM n ≤ (identifiableGrowthAux n).val := by
  change _ ≤ identifiableGrowthD n-1
  have h := growthD_ge n
  omega

/-- The observable factor loads with coefficient one on every auxiliary
row except the final, protected row. -/
def identifiableGrowthObservedLoading (n : ℕ) : Fin (2+identifiableGrowthD n) → ℝ :=
  fullBiasSparseLatentLoading (identifiableGrowthD n) (identifiableGrowthD n-1)

theorem identifiableGrowth_observed_energy (n : ℕ) :
    (∑ j, (identifiableGrowthObservedLoading n j)^2) = (identifiableGrowthD n : ℝ)-1 := by
  rw [identifiableGrowthObservedLoading, fullBiasSparseLatentLoading_energy (Nat.sub_le _ _)]
  rw [Nat.cast_sub (by have h := growthD_ge n; omega : 1 ≤ identifiableGrowthD n)]
  simp

theorem identifiableGrowth_observed_rows (n : ℕ) (l : Fin 3) :
    identifiableGrowthObservedLoading n (terminalRows (identifiableGrowthAux n) l) = 0 := by
  fin_cases l
  · exact fullBiasSparseLatentLoading_protected _ _ 0
  · exact fullBiasSparseLatentLoading_protected _ _ 1
  · change fullBiasSparseLatentLoading (identifiableGrowthD n) (identifiableGrowthD n-1)
        (finSumFinEquiv (Sum.inr (identifiableGrowthAux n))) = 0
    simp only [fullBiasSparseLatentLoading, Equiv.symm_apply_apply, Sum.elim_inr, identifiableGrowthAux,
      lt_self_iff_false, ite_false]

theorem identifiableGrowth_latent_rows (n : ℕ) (l : Fin 3) :
    identifiableFullLatentLoading (identifiableGrowthD n) (identifiableGrowthM n)
      (terminalRows (identifiableGrowthAux n) l) = 0 := by
  fin_cases l
  · exact identifiableFullLatentLoading_protected _ _ 0
  · exact identifiableFullLatentLoading_protected _ _ 1
  · exact identifiableFullLatentLoading_aux _ (identifiableGrowth_aux_outside n)

theorem identifiableGrowth_latent_energy (n : ℕ) :
    (∑ j, (identifiableFullLatentLoading (identifiableGrowthD n) (identifiableGrowthM n) j)^2) =
      (32*fullBiasMixedNoiseBound)^2*(identifiableGrowthM n : ℝ) :=
  identifiableFullLatentLoading_energy (by have h := growthD_ge n; omega)

private theorem growthDim_le_sample : ∀ᶠ n in atTop, 2+identifiableGrowthD n ≤ n := by
  filter_upwards [identifiableEighthRoot_tendsto.eventually (eventually_ge_atTop 3)] with n hn
  let k := identifiableEighthRoot n
  have hk : 3 ≤ k := hn
  have hm : identifiableGrowthM n ≤ 2*k := by unfold identifiableGrowthM; dsimp only [k] at hk ⊢; omega
  have hk4 : 4 ≤ k^6 := le_trans (by decide : 4 ≤ 3^6) (Nat.pow_le_pow_left hk 6)
  rw [identifiableGrowth_assets]
  calc
    _ ≤ (2*k)^2 := Nat.pow_le_pow_left hm 2
    _ = k^2*4 := by ring
    _ ≤ k^2*k^6 := Nat.mul_le_mul_left _ hk4
    _ = k^8 := by ring
    _ ≤ n := (identifiableEighthRoot_bounds n).1

/-- This is exactly the four-part eventual dimension/energy hypothesis
of the data-driven rank-and-SOFAR theorem. -/
theorem identifiableGrowth_dimensions : ∀ᶠ n in atTop, 2+identifiableGrowthD n ≤ n ∧
    0 < identifiableGrowthM n ∧ identifiableGrowthM n ≤ identifiableGrowthD n ∧
    100*(dccRankOneDominance*12) ≤ (32*fullBiasMixedNoiseBound)^2*(identifiableGrowthM n : ℝ) := by
  have hpos : (0:ℝ) < (32*fullBiasMixedNoiseBound)^2 :=
    sq_pos_of_pos (mul_pos (by norm_num) fullBiasMixedNoiseBound_pos)
  have hm : Tendsto (fun n => (identifiableGrowthM n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp identifiableGrowthM_tendsto
  have hlarge := hm.eventually (eventually_ge_atTop (100*(dccRankOneDominance*12)/(32*fullBiasMixedNoiseBound)^2))
  filter_upwards [growthDim_le_sample, hlarge] with n hN he
  have h1 := growthM_ge_three n
  have h2 := growthD_ge n
  exact ⟨hN, by omega, by omega, (div_le_iff₀' hpos).mp he⟩

theorem identifiableGrowth_noise_order :
    Tendsto (fun n => (identifiableGrowthD n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0) := by
  have hkr : Tendsto (fun n => (identifiableEighthRoot n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp identifiableEighthRoot_tendsto
  have h4 : Tendsto (fun n => (identifiableEighthRoot n : ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp hkr
  have hInv : Tendsto (fun n => (16:ℝ)/(identifiableEighthRoot n : ℝ)^4) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp h4).const_mul (16:ℝ)
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hInv
  filter_upwards [identifiableEighthRoot_tendsto.eventually (eventually_ge_atTop 3)] with n hn
  let k := (identifiableEighthRoot n:ℝ)
  let m := (identifiableGrowthM n:ℝ)
  have hk : (3:ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hn
  have hk0 : 0 < k := by linarith
  have hm : m ≤ 2*k := by
    dsimp only [m,identifiableGrowthM]
    rw [Nat.cast_add]
    change k+3 ≤ 2*k
    linarith
  have hk8 : k^8 ≤ (n:ℝ) := by dsimp only [k]; exact_mod_cast (identifiableEighthRoot_bounds n).1
  have hn0 := (pow_pos hk0 8).trans_le hk8
  have hA : (identifiableGrowthD n:ℝ)+2 = m^2 := by
    have h := identifiableGrowth_assets n
    dsimp only [m]
    exact_mod_cast (show identifiableGrowthD n+2 = (identifiableGrowthM n)^2 by omega)
  rw [hA]
  change (m^2)^2/(n:ℝ) ≤ 16/k^4
  apply (div_le_div_iff₀ hn0 (pow_pos hk0 4)).2
  calc
    _ = m^4*k^4 := by ring
    _ ≤ (2*k)^4*k^4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 4) (by positivity)
    _ = 16*k^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk8 (by norm_num)

/-- Equation (3.16) at K=1. The support size in both occurrences of N_k
is the actual count m. -/
def identifiablePaperRate (N T m : ℕ) : ℝ :=
  (Real.sqrt (T:ℝ))⁻¹ *
    ((m:ℝ)^(3/2:ℝ)*Real.sqrt (max m T:ℕ)) /
    ((m:ℝ)^(3/2:ℝ)*Real.sqrt (min m T:ℕ)) *
    Real.sqrt (Real.log (max N T:ℕ)) * Real.sqrt (Real.log (T:ℝ))

theorem identifiablePaperRate_eq {N T m : ℕ} (hm : 0 < m) (hmT : m ≤ T) (hNT : N ≤ T) :
    identifiablePaperRate N T m = Real.log (T:ℝ)/Real.sqrt (m:ℝ) := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have ht : (0:ℝ) < T := by exact_mod_cast (hm.trans_le hmT)
  have hlog : 0 ≤ Real.log (T:ℝ) := Real.log_nonneg (by exact_mod_cast (hm.trans_le hmT))
  simp only [identifiablePaperRate, max_eq_right hmT, min_eq_left hmT, max_eq_right hNT]
  field_simp [(Real.sqrt_pos.mpr hm₀).ne', (Real.sqrt_pos.mpr ht).ne', (Real.rpow_pos_of_pos hm₀ (3/2:ℝ)).ne']
  nlinarith only [Real.sq_sqrt hlog]

theorem identifiableGrowth_threshold_rate :
    Tendsto (fun n => identifiablePaperRate (2+identifiableGrowthD n) n (identifiableGrowthM n)) atTop (𝓝 0) := by
  let m := identifiableGrowthM
  have hm : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp identifiableGrowthM_tendsto
  have hLog : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [← Real.sqrt_eq_rpow] using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hLim := (hLog.comp hm).const_mul (8:ℝ)
  simp only [mul_zero] at hLim
  refine squeeze_zero' ?_ ?_ hLim
  · filter_upwards [identifiableGrowth_dimensions] with n h
    rw [identifiablePaperRate_eq h.2.1 (by omega) h.1]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (Real.sqrt_nonneg _)
  · filter_upwards [identifiableGrowth_dimensions] with n h
    rw [identifiablePaperRate_eq h.2.1 (by omega) h.1]
    have hN : n < (m n)^8 := (identifiableEighthRoot_bounds n).2.trans_le
      (Nat.pow_le_pow_left (by change identifiableEighthRoot n+1 ≤ identifiableEighthRoot n+3; omega) 8)
    have hnx : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hPow : (n:ℝ) ≤ (m n:ℝ)^8 := by exact_mod_cast hN.le
    have hlog := Real.log_le_log hnx hPow
    rw [Real.log_pow] at hlog
    change Real.log (n:ℝ)/Real.sqrt (m n:ℝ) ≤ 8*(Real.log (m n:ℝ)/Real.sqrt (m n:ℝ))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num at hlog; exact hlog) (Real.sqrt_nonneg _)

end
end PoetFormal.DCC
