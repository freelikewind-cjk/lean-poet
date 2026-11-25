import PoetFormal.NoiseWindowTail

/-! # Quantitative absorption of the matrix trace-moment bound

The numerical gates here are to be discharged by the logarithmic parameter
choice. They are not additional assumptions on the statistical model.
-/
open MeasureTheory
namespace PoetFormal
noncomputable section

def noiseMomentRadius (k : ℕ) (l : ℝ) : ℝ := Real.exp 2 * k / l

theorem noiseMomentRadius_pos {k : ℕ} {l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    0 < noiseMomentRadius k l := by unfold noiseMomentRadius; positivity

theorem factorial_moment_ratio_bound {k : ℕ} {l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    ((k.factorial : ℝ) / l ^ k) / noiseMomentRadius k l ^ k ≤ Real.exp (-(2 * (k : ℝ))) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hid : ((k.factorial : ℝ) / l ^ k) / noiseMomentRadius k l ^ k =
      (k.factorial : ℝ) / ((Real.exp 2) ^ k * (k : ℝ) ^ k) := by
    unfold noiseMomentRadius
    rw [div_pow,mul_pow]
    field_simp
  rw [hid]
  calc
    _ ≤ (k : ℝ) ^ k / ((Real.exp 2) ^ k * (k : ℝ) ^ k) :=
      div_le_div_of_nonneg_right hfac (by positivity)
    _ = 1 / (Real.exp 2) ^ k := by field_simp
    _ = Real.exp (-(2 * (k : ℝ))) := by
      rw [Real.exp_neg,one_div,← Real.exp_nat_mul]
      congr 2
      ring

theorem noise_block_mean_ratio_le (S : FactorSourceParameters) {p T N b : ℕ}
    (hp : 0 < p) (hT : 0 < T) (hNb : N * b ≤ T) :
    (N : ℝ) * b * S.N / noiseBlockCutoff S p T ≤ S.N := by
  have hL : 0 ≤ S.temporal := tsum_nonneg fun z => Mixing.covarianceEnvelope_nonneg _ _ _ z
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hR : 0 < noiseBlockCutoff S p T := by
    unfold noiseBlockCutoff
    exact mul_pos (by linarith) (lt_max_of_lt_left hpR)
  have ht : (T : ℝ) ≤ noiseBlockCutoff S p T := by
    unfold noiseBlockCutoff
    have hd : 0 ≤ max (p : ℝ) T := le_trans hTR.le (le_max_right _ _)
    nlinarith [le_max_right (p : ℝ) (T : ℝ),mul_nonneg hL hd]
  have hnt : (N : ℝ) * b ≤ T := by exact_mod_cast hNb
  apply (div_le_iff₀ hR).mpr
  nlinarith [mul_le_mul_of_nonneg_right (hnt.trans ht) S.hN]

theorem noise_moment_budget_split (S : FactorSourceParameters) {p T N b k : ℕ} {l : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hNb : N * b ≤ T) (hk : 0 < k) (hl : 0 < l)
    (hx : 1 ≤ noiseMomentRadius k l) (hgate : (Real.exp l - 1) * S.N ≤ k) :
    noiseBlockMomentBudget S p T N b l (noiseMomentRadius k l) k ≤
      (p : ℝ) * Real.exp (-(k : ℝ)) +
        4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * Real.exp (-S.c * (b : ℝ) ^ S.r) := by
  have hq : 0 ≤ Real.exp l - 1 := sub_nonneg.mpr (Real.one_le_exp hl.le)
  have he : (Real.exp l - 1) * ((N : ℝ) * b * S.N / noiseBlockCutoff S p T) ≤ k :=
    (mul_le_mul_of_nonneg_left (noise_block_mean_ratio_le S hp hT hNb) hq).trans hgate
  unfold noiseBlockMomentBudget
  rw [add_div]
  apply add_le_add
  · calc
      _ = (((k.factorial : ℝ) / l ^ k) / noiseMomentRadius k l ^ k) * p *
          Real.exp ((Real.exp l - 1) * ((N : ℝ) * b * S.N / noiseBlockCutoff S p T)) := by ring
      _ ≤ (Real.exp (-(2 * (k : ℝ))) * p) * Real.exp (k : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (factorial_moment_ratio_bound hk hl) (Nat.cast_nonneg p))
          (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
      _ = (p : ℝ) * Real.exp (-(k : ℝ)) := by
        rw [mul_right_comm _ (p : ℝ),← Real.exp_add]
        rw [show -(2 * (k : ℝ)) + k = -(k : ℝ) by ring,mul_comm]
  · exact div_le_self (by positivity) (one_le_pow₀ hx)

theorem matrix_word_penalty_bound {p N b k : ℕ} {c r H : ℝ}
    (hH : 1 ≤ H) (hp : (p : ℝ) ≤ Real.exp (2 * H)) (hN : (N : ℝ) ≤ Real.exp (2 * H))
    (hk : (k : ℝ) ≤ 9 * H) (hgap : 64 * H ^ 2 ≤ c * (b : ℝ) ^ r) :
    4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * Real.exp (-c * (b : ℝ) ^ r) ≤
      4 * Real.exp (-(24 * H ^ 2)) := by
  have hH0 : 0 ≤ H := by linarith
  have hNp : (N : ℝ) * p ≤ Real.exp (4 * H) := by
    have h := mul_le_mul hN hp (Nat.cast_nonneg p) (Real.exp_pos _).le
    rw [← Real.exp_add] at h
    simpa only [show 2 * H + 2 * H = 4 * H by ring] using h
  have hpower : ((N : ℝ) * p) ^ k ≤ Real.exp (4 * H * k) := by
    have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg p)) hNp k
    rw [← Real.exp_nat_mul] at h
    simpa only [mul_comm] using h
  have hprod : 4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * Real.exp (-c * (b : ℝ) ^ r) ≤
      4 * Real.exp (2 * H) * Real.exp (4 * H * k) * Real.exp (2 * H) * Real.exp (-c * (b : ℝ) ^ r) := by
    gcongr
  have he : 2 * H + 4 * H * k + 2 * H + (-c * (b : ℝ) ^ r) ≤ -(24 * H ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hk hH0,sq_nonneg (H - 1)]
  apply hprod.trans
  simp only [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  nlinarith only [he]

theorem noise_moment_budget_exponential (S : FactorSourceParameters) {p T N b k : ℕ} {l H : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hNb : N * b ≤ T) (hk : 0 < k) (hl : 0 < l)
    (hx : 1 ≤ noiseMomentRadius k l) (hgate : (Real.exp l - 1) * S.N ≤ k)
    (hH : 1 ≤ H) (hpH : (p : ℝ) ≤ Real.exp (2 * H)) (hNH : (N : ℝ) ≤ Real.exp (2 * H))
    (hklo : 8 * H ≤ (k : ℝ)) (hkhi : (k : ℝ) ≤ 9 * H) (hgap : 64 * H ^ 2 ≤ S.c * (b : ℝ) ^ S.r) :
    noiseBlockMomentBudget S p T N b l (noiseMomentRadius k l) k ≤
      Real.exp (-(6 * H)) + 4 * Real.exp (-(24 * H ^ 2)) := by
  apply (noise_moment_budget_split S hp hT hNb hk hl hx hgate).trans
  apply add_le_add _ (matrix_word_penalty_bound hH hpH hNH hkhi hgap)
  calc
    (p : ℝ) * Real.exp (-(k : ℝ)) ≤ Real.exp (2 * H) * Real.exp (-(k : ℝ)) :=
      mul_le_mul_of_nonneg_right hpH (Real.exp_pos _).le
    _ = Real.exp (2 * H - k) := by rw [← Real.exp_add]; rfl
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end
end PoetFormal
