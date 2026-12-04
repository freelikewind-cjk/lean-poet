import PoetFormal.EndogenousSpotClock
import PoetFormal.EndogenousSpotCovarianceCriterion

/-! # Bounded-duration sampling with arbitrary quote dependence

The upper bounds below are pathwise, so their quantifiers allow the sampling
weights to be chosen after seeing the marks. The lower bound conditions on the
magnitude of the observed Brownian increment and averages its sign and the
previous interval's sign. The accompanying paper proves the concentration,
Gaussian conditioning and PCA steps.
-/

namespace PoetFormal.EndogenousSpotUniformSampling

open Filter
open scoped BigOperators Topology
open PoetFormal.EndogenousSpotClock (fairPairMean)
open PoetFormal.EndogenousSpotCovarianceCriterion (gram gram_entry_transfer transferBound)

noncomputable section

/-- Applied with W of order 1/(n b) and local absolute-mark mass M of order n b. -/
theorem quote_level_envelope {J : Type*} (s : Finset J) (w e : J → ℝ)
    {W M : ℝ} (hW : 0 ≤ W) (hw : ∀ j ∈ s, |w j| ≤ W)
    (hm : ∑ j ∈ s, |e j| ≤ M) (g : ℝ) :
    |g * ∑ j ∈ s, w j * e j| ≤ |g| * (W * M) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |∑ j ∈ s, w j * e j| ≤ ∑ j ∈ s, |w j * e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, W * |e j| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw j hj) (abs_nonneg _)
    _ = W * ∑ j ∈ s, |e j| := (Finset.mul_sum ..).symm
    _ ≤ W * M := mul_le_mul_of_nonneg_left hm hW

/-- With n the second-stage kernel mass, the uniform perturbation depends on
the product sqrt(n) G. No cancellation between prices and marks is assumed. -/
theorem covariance_amplitude_envelope {J I : Type*} (s : Finset J) (w : J → ℝ)
    (x now prev : I → J → ℝ) {n C G : ℝ} (hn : 0 ≤ n) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hw : ∀ l ∈ s, 0 ≤ w l) (hMass : ∑ l ∈ s, w l ≤ n)
    (hNow : ∀ i l, l ∈ s → |now i l| ≤ G) (hPrev : ∀ i l, l ∈ s → |prev i l| ≤ G)
    (hEnergy : ∀ i, gram s w x i i ≤ C) (i j : I) :
    |gram s w (fun k l => x k l + now k l - prev k l) i j - gram s w x i j| ≤
      4 * Real.sqrt C * (Real.sqrt n * G) + 4 * (Real.sqrt n * G)^2 := by
  have he (k : I) (l : J) (hl : l ∈ s) :
      |x k l + now k l - prev k l - x k l| ≤ 2 * G := by
    rw [show x k l + now k l - prev k l - x k l = now k l - prev k l by ring]
    linarith [abs_sub (now k l) (prev k l), hNow k l hl, hPrev k l hl]
  have h := gram_entry_transfer hw hMass (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hG)
    he (Or.inr hEnergy) i j
  have hs : (Real.sqrt n * G)^2 = n * G^2 := by rw [mul_pow, Real.sq_sqrt hn]
  calc
    _ ≤ transferBound C n (2 * G) := h
    _ = _ := by rw [transferBound, Real.sqrt_mul hC, hs]; ring

/-- Both trade durations, in units of 1/n, are 1 plus or minus this displacement. -/
def clockDisplacement (flag strength quote : ℝ) : ℝ :=
  flag * (1 + strength * quote) / 4

theorem clock_displacement_bound {flag strength quote : ℝ}
    (hf : |flag| ≤ 1) (hs : |strength| ≤ 1) (hq : |quote| ≤ 1) :
    |clockDisplacement flag strength quote| ≤ 1 / 2 := by
  have hp : |strength * quote| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hs hq (abs_nonneg _) zero_le_one
  have ha : |1 + strength * quote| ≤ 2 := by
    calc
      _ ≤ |(1:ℝ)| + |strength * quote| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have hb := mul_le_mul hf ha (abs_nonneg _) zero_le_one
  rw [clockDisplacement, abs_div, abs_mul]
  norm_num at hb ⊢
  linarith

/-- The average signed error per unit clock time equals strength * flag / 8,
although the two unweighted quote marks are independent fair signs. -/
theorem clock_block_mean (flag strength : ℝ) :
    fairPairMean (fun q e =>
      ((1 + clockDisplacement flag strength q) * q +
       (1 - clockDisplacement flag strength q) * e) / 2) =
      strength * flag / 8 := by
  unfold fairPairMean clockDisplacement
  ring

/-- Conditional on the absolute early Brownian increment and the remaining
independent innovations, Q is its fair sign, and B is the independent prior
grid sign. The two signed cross terms are retained in this identity. -/
theorem signed_return_covariance (xi xj vi vj si sj u : ℝ) :
    fairPairMean (fun q b =>
      (xi + vi*q + si*u*(q-b)) * (xj + vj*q + sj*u*(q-b)) -
      (xi + vi*q) * (xj + vj*q)) =
      (vi*sj + si*vj)*u + 2*si*sj*u^2 := by
  unfold fairPairMean
  ring

/-- After averaging the early magnitude, k = c / sqrt(2). With si and sj
the indicators of the selected stock, this is the population PCA-plus-diagonal
decomposition for the all-loadings-one market. -/
theorem one_asset_decomposition (diag si sj k u : ℝ) :
    1 + diag + (k*(1+si)*sj + si*k*(1+sj))*u + 2*si*sj*u^2 =
    (1+k*u*si)*(1+k*u*sj) + diag + (2*k*u+(2-k^2)*u^2)*si*sj := by
  ring

def idiosyncraticBias (k u : ℝ) : ℝ := 2*k*u + (2-k^2)*u^2

/-- The remaining diagonal effect has a strictly positive first-order term. -/
theorem idiosyncratic_bias_bounds {k u c : ℝ} (hc : 0 ≤ c) (hk₀ : c ≤ k)
    (hk₁ : k ≤ 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    2*c*u + u^2 ≤ idiosyncraticBias k u ∧ idiosyncraticBias k u ≤ 4*u := by
  have hkn : 0 ≤ k := hc.trans hk₀
  have hks : k^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk₁) (by linarith : 0 ≤ 1+k)]
  have hus : u^2 ≤ u := by nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hu₁)]
  have ht := mul_nonneg (sub_nonneg.mpr hks) (sq_nonneg u)
  have hl := mul_le_mul_of_nonneg_right hk₀ hu₀
  have hr := mul_le_mul_of_nonneg_right hk₁ hu₀
  have hneg := mul_nonneg (sq_nonneg k) (sq_nonneg u)
  unfold idiosyncraticBias
  constructor <;> nlinarith

/-- One-sided rate notation for the nonnegative amplitude and bias sequences. -/
def boundedAtRate (x z : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, x n ≤ M * z n

theorem idiosyncratic_bias_rate_iff {c : ℝ} {k u z : ℕ → ℝ} (hc : 0 < c)
    (hk₀ : ∀ n, c ≤ k n) (hk₁ : ∀ n, k n ≤ 1) (hu₀ : ∀ n, 0 ≤ u n)
    (hu₁ : ∀ᶠ n in atTop, u n ≤ 1) :
    boundedAtRate (fun n => idiosyncraticBias (k n) (u n)) z ↔ boundedAtRate u z := by
  constructor
  · rintro ⟨M,hM,h⟩
    refine ⟨M / (2*c), div_nonneg hM (by positivity), ?_⟩
    filter_upwards [h,hu₁] with n hn hn₁
    have hb := (idiosyncratic_bias_bounds hc.le (hk₀ n) (hk₁ n) (hu₀ n) hn₁).1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*c)]
    nlinarith [sq_nonneg (u n)]
  · rintro ⟨M,hM,h⟩
    refine ⟨4*M, by positivity, ?_⟩
    filter_upwards [h,hu₁] with n hn hn₁
    have hb := (idiosyncratic_bias_bounds hc.le (hk₀ n) (hk₁ n) (hu₀ n) hn₁).2
    linarith

end

end PoetFormal.EndogenousSpotUniformSampling
