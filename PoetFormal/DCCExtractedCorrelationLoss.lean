import PoetFormal.DCCResidualCorrelationPerturbation
import PoetFormal.DCCCorrelationStationaryLoss

/-! Uniform stability of the actual correlation-stage objective at a fixed
marginal parameter, over all candidates in the correlation fitting domain. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

set_option maxHeartbeats 1400000 in
theorem initializedResidualCorrelationLoss_sample_error (θ : Fin 2 → MarginalQmlParam)
    {x y : ℤ → Fin 2 → ℝ} {n : ℕ} {ε c rate : ℝ}
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (hx : ∀ (j : ℕ) i, |x ((j : ℤ)+1) i| ≤ 2)
    (hy : ∀ (j : ℕ) i, |y ((j : ℤ)+1) i| ≤ 2)
    (hxy : ∀ (j : ℕ), j < n → ∀ i, |x ((j : ℤ)+1) i-y ((j : ℤ)+1) i| ≤ ε)
    (p : CorrelationQmlParam) :
    let g := initializedResidualGarchInput θ x
    let v := initializedResidualGarchInput θ y
    let S := standardizedResidualTarget g n c rate
    let U := standardizedResidualTarget v n c rate
    pairQuadraticFloor (1/2) S → pairQuadraticFloor (1/2) U →
    |initializedCorrelationLoss (correlationQmlInputs g S p) n -
      initializedCorrelationLoss (correlationQmlInputs v U p) n| ≤
      8397312*(correlationNormalizationConstant*(288*ε+128*c*rate)+36*ε) := by
  dsimp only
  intro hS hU
  let g := initializedResidualGarchInput θ x
  let v := initializedResidualGarchInput θ y
  let S := standardizedResidualTarget g n c rate
  let U := standardizedResidualTarget v n c rate
  let d := correlationQmlInputs g S p
  let e := correlationQmlInputs v U p
  let E := 288*ε+128*c*rate
  let K := 8397312*(correlationNormalizationConstant*E+36*ε)
  have hK : 0 ≤ K := by
    have hR := correlationNormalizationConstant_nonneg
    dsimp [K,E]
    positivity
  have hg := initializedResidualGarchInput_shock_bound θ x hx
  have hv := initializedResidualGarchInput_shock_bound θ y hy
  have hN₁ := standardizedResidualTarget_norm_le_of_shocks_abs_le_four g n
    (fun i j => by
      simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using hg (i.val+1) j) hc hr
  have hN₂ := standardizedResidualTarget_norm_le_of_shocks_abs_le_four v n
    (fun i j => by
      simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using hv (i.val+1) j) hc hr
  let rho (k : ℕ) := conditionalCovariance (fun _ => 1) (rawState d k) 0 1
  let sigma (k : ℕ) := conditionalCovariance (fun _ => 1) (rawState e k) 0 1
  let u (k : ℕ) := pairGaussianCorrelationLoss (rho k) (d.shock k 0) (d.shock k 1)
  let w (k : ℕ) := pairGaussianCorrelationLoss (sigma k) (e.shock k 0) (e.shock k 1)
  have hLoss (k : ℕ) (hk : k ≤ n) : |u k-w k| ≤ K := by
    have hRaw := (initializedResidualInputs_sample_error θ hε hc hr hx hy hxy p).2 k (by omega)
    have hNorm := correlationQmlInputs_raw_norm v U hN₂ hv p k
    have hR := (pairCorrelation_error (rawState d k) (rawState e k)
      (correlationQmlInputs_raw_floor g S hS p k) (correlationQmlInputs_raw_floor v U hU p k) hNorm).trans
      (mul_le_mul_of_nonneg_left hRaw correlationNormalizationConstant_nonneg)
    have hShock (i : Fin 2) : |d.shock k i-e.shock k i| ≤ 18*ε :=
      initializedResidualGarchInput_shock_error θ hε hx hy hxy k hk i
    have h := pairGaussianCorrelationLoss_error_256
      (correlationQmlInputs_correlation_det_floor g S hS hN₁ hg p k)
      (correlationQmlInputs_correlation_det_floor v U hU hN₂ hv p k)
      (hg k 0) (hg k 1) (hv k 0) (hv k 1)
    change |u k-w k| ≤ _ at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    change |rho k-sigma k| + |d.shock k 0-e.shock k 0| + |d.shock k 1-e.shock k 1| ≤ _
    linarith only [show |rho k-sigma k| ≤ correlationNormalizationConstant*E from hR,hShock 0,hShock 1]
  change |(n : ℝ)⁻¹*(∑ t : Fin n,u (t.val+1))-(n : ℝ)⁻¹*(∑ t : Fin n,w (t.val+1))| ≤ K
  have hn := inv_nonneg.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t _ => hLoss (t.val+1) (Nat.succ_le_of_lt t.isLt))) hn).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  by_cases hn' : n = 0
  · simp [hn',hK]
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn'),one_mul]

end
end PoetFormal.DCC
