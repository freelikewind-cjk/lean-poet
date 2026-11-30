import PoetFormal.DCCBiasFittedMarginal

/-! Finite-sample stability of the initialized marginal filter under
replacing true residuals by extracted residuals. -/

open scoped BigOperators

namespace PoetFormal.DCC

noncomputable section

private theorem sq_sub_sq_abs_le_of_abs_le_two {x y ε : ℝ}
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hxy : |x-y| ≤ ε) :
    |x^2-y^2| ≤ 4*ε := by
  rw [show x^2-y^2 = (x+y)*(x-y) by ring,abs_mul]
  have hsum : |x+y| ≤ 4 := (abs_add_le _ _).trans (by linarith only [hx,hy])
  exact mul_le_mul hsum hxy (abs_nonneg _) (by norm_num)

theorem marginalQmlVariance_sample_error (θ : MarginalQmlParam) {x y : ℕ → ℝ}
    {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hx : ∀ k < n, |x k| ≤ 2) (hy : ∀ k < n, |y k| ≤ 2)
    (hxy : ∀ k < n, |x k-y k| ≤ ε) (k : ℕ) (hk : k ≤ n) :
    |marginalQmlVariance θ x k-marginalQmlVariance θ y k| ≤ 2*ε := by
  obtain ⟨_,ha,hb⟩ := θ.property.1
  obtain ⟨_,ha',hb'⟩ := θ.property.2
  induction k with
  | zero => simpa only [marginalQmlVariance,sub_self,abs_zero] using mul_nonneg (by norm_num) hε
  | succ k ih =>
    have hn : k < n := by omega
    rw [marginalQmlVariance,marginalQmlVariance,
      show θ.val.1+θ.val.2.1*(x k)^2+θ.val.2.2*marginalQmlVariance θ x k -
          (θ.val.1+θ.val.2.1*(y k)^2+θ.val.2.2*marginalQmlVariance θ y k) =
        θ.val.2.1*((x k)^2-(y k)^2)+
          θ.val.2.2*(marginalQmlVariance θ x k-marginalQmlVariance θ y k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    have h₁ := mul_le_mul ha' (sq_sub_sq_abs_le_of_abs_le_two (hx k hn) (hy k hn) (hxy k hn))
      (abs_nonneg _) (by norm_num)
    have h₂ := mul_le_mul hb' (ih (Nat.le_of_lt hn)) (abs_nonneg _) (by norm_num)
    linarith only [h₁,h₂]

private theorem marginalGaussianLoss_sample_error {u v x y ε : ℝ}
    (hu : (1/4 : ℝ) ≤ u) (hv : (1/4 : ℝ) ≤ v) (hx : |x| ≤ 2) (hy : |y| ≤ 2)
    (hySq : y^2 ≤ 2) (hxy : |x-y| ≤ ε) (huv : |u-v| ≤ 2*ε) :
    |marginalGaussianLoss u x-marginalGaussianLoss v y| ≤ 88*ε := by
  have hData : |marginalGaussianLoss u x-marginalGaussianLoss u y| ≤ 16*ε := by
    rw [marginalGaussianLoss,marginalGaussianLoss,
      show Real.log u+x^2/u-(Real.log u+y^2/u) = (x^2-y^2)/u by ring,
      abs_div,abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/4).trans hu)]
    calc
      _ ≤ (4*ε)/u := div_le_div_of_nonneg_right
        (sq_sub_sq_abs_le_of_abs_le_two hx hy hxy) ((by norm_num : (0 : ℝ) ≤ 1/4).trans hu)
      _ ≤ (4*ε)/(1/4) := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) ((abs_nonneg _).trans hxy)) (by norm_num) hu
      _ = _ := by ring
  have hVariance := (marginalGaussianLoss_variance_error hu hv hySq).trans
    (mul_le_mul_of_nonneg_left huv (by norm_num))
  exact (abs_sub_le _ (marginalGaussianLoss u y) _).trans (by linarith only [hData,hVariance])

/-- A uniform perturbation of the input residuals gives a uniform
perturbation of the sample QML objective across all fitted parameters. -/
theorem marginalQmlLoss_sample_error (θ : MarginalQmlParam) {x y : ℕ → ℝ}
    {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hx : ∀ k < n, |x k| ≤ 2)
    (hy : ∀ k < n, |y k| ≤ 2) (hySq : ∀ k < n, (y k)^2 ≤ 2)
    (hxy : ∀ k < n, |x k-y k| ≤ ε) :
    |marginalQmlLoss θ x n-marginalQmlLoss θ y n| ≤ 88*ε := by
  rcases n with _ | n
  · simpa [marginalQmlLoss] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 88) hε
  let N : ℕ := n+1
  change |marginalQmlLoss θ x N-marginalQmlLoss θ y N| ≤ _
  let f k := marginalGaussianLoss (marginalQmlVariance θ x k) (x k)
  let g k := marginalGaussianLoss (marginalQmlVariance θ y k) (y k)
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  change |(∑ k ∈ Finset.range N,f k)/(N : ℝ)-(∑ k ∈ Finset.range N,g k)/(N : ℝ)| ≤ _
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hN]
  apply (div_le_iff₀ hN).2
  calc
    _ ≤ ∑ k ∈ Finset.range N, |f k-g k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range N, 88*ε := Finset.sum_le_sum fun k hk => by
      have hk' := Finset.mem_range.mp hk
      exact marginalGaussianLoss_sample_error (marginalQmlVariance_floor θ x k)
        (marginalQmlVariance_floor θ y k) (hx k hk') (hy k hk') (hySq k hk') (hxy k hk')
        (marginalQmlVariance_sample_error θ hε hx hy hxy k (Nat.le_of_lt hk'))
    _ = _ := by simp [mul_comm]

/-- Refitting on approximate residuals gives an approximate minimizer on
the true residuals. The two objective perturbations cost at most 176 ε. -/
theorem marginalQmlMinimizer_true_loss_error {x y : ℕ → ℝ} {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hx : ∀ k < n, |x k| ≤ 2) (hy : ∀ k < n, |y k| ≤ 2)
    (hySq : ∀ k < n, (y k)^2 ≤ 2) (hxy : ∀ k < n, |x k-y k| ≤ ε)
    (θhat θ : MarginalQmlParam)
    (hFit : marginalQmlLoss θhat x n ≤ marginalQmlLoss θ x n) :
    marginalQmlLoss θhat y n ≤ marginalQmlLoss θ y n+176*ε := by
  have hh := (abs_le.mp (marginalQmlLoss_sample_error θhat hε hx hy hySq hxy)).1
  have h := (abs_le.mp (marginalQmlLoss_sample_error θ hε hx hy hySq hxy)).2
  linarith only [hh,h,hFit]

end
end PoetFormal.DCC
