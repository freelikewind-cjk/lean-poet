import PoetFormal.SelectedResidualCovariance

/-! # Empirical product variance and deterministic contamination

The estimator is the average squared centered product in POET equation A.1.
Max-entry contamination is converted to a fourth-moment perturbation, without
requiring a uniform bound on individual residual observations.
-/
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

def empiricalProductVariance {p T : ℕ} (V : Matrix (Fin p) (Fin T) ℝ)
    (i j : Fin p) : ℝ :=
  (∑ t, (V i t * V j t - residualSampleCovariance V i j) ^ 2) / (T : ℝ)

theorem empiricalProductVariance_nonneg {p T : ℕ} (V : Matrix (Fin p) (Fin T) ℝ)
    (i j : Fin p) : 0 ≤ empiricalProductVariance V i j := by
  unfold empiricalProductVariance
  positivity

theorem empiricalProductVariance_eq {p T : ℕ} (V : Matrix (Fin p) (Fin T) ℝ)
    (hT : 0 < T) (i j : Fin p) :
    empiricalProductVariance V i j =
      (∑ t, V i t ^ 2 * V j t ^ 2) / (T : ℝ) - residualSampleCovariance V i j ^ 2 := by
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  let m := residualSampleCovariance V i j
  have hs : (∑ t, (V i t * V j t - m) ^ 2) =
      (∑ t, V i t ^ 2 * V j t ^ 2) - 2 * m * (∑ t, V i t * V j t) + (T : ℝ) * m ^ 2 := by
    calc
      _ = ∑ t, (V i t ^ 2 * V j t ^ 2 - 2 * m * (V i t * V j t) + m ^ 2) := by
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm : (∑ t, V i t * V j t) = (T : ℝ) * m := by
    dsimp [m]
    rw [residualSampleCovariance_entry,empiricalMoment]
    field_simp
  change (∑ t, (V i t * V j t - m) ^ 2) / (T : ℝ) = _ - m ^ 2
  rw [hs,hm]
  field_simp
  ring

theorem three_sum_fourth_bound {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    (x + y + 1) ^ 4 ≤ 27 * (1 + x ^ 4 + y ^ 4) := by
  have h1 : (x + y + 1) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + 1) := by
    nlinarith [sq_nonneg (x - y),sq_nonneg (x - 1),sq_nonneg (y - 1)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (x + y + 1)) h1 2
  have h3 : (x ^ 2 + y ^ 2 + 1) ^ 2 ≤ 3 * (1 + x ^ 4 + y ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2),sq_nonneg (x ^ 2 - 1),sq_nonneg (y ^ 2 - 1)]
  nlinarith only [h2,h3]

theorem product_square_perturbation {u v x y a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : |x - u| ≤ a) (hy : |y - v| ≤ a) :
    |x ^ 2 * y ^ 2 - u ^ 2 * v ^ 2| ≤ 27 * a * (1 + u ^ 4 + v ^ 4) := by
  have hu0 := abs_nonneg u
  have hv0 := abs_nonneg v
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have hx' : |x| ≤ |u| + a := by
    have h := abs_sub_le x u 0
    simp only [sub_zero] at h
    linarith
  have hy' : |y| ≤ |v| + a := by
    have h := abs_sub_le y v 0
    simp only [sub_zero] at h
    linarith
  have hd : |x * y - u * v| ≤ a * (|u| + |v| + 1) := by
    have hid : x * y - u * v = (x - u) * (y - v) + (x - u) * v + u * (y - v) := by ring
    have h1 := mul_le_mul hx hy (abs_nonneg _) ha
    have h2 := mul_le_mul_of_nonneg_right hx hv0
    have h3 := mul_le_mul_of_nonneg_left hy hu0
    have h4 := abs_add_le ((x - u) * (y - v) + (x - u) * v) (u * (y - v))
    have h5 := abs_add_le ((x - u) * (y - v)) ((x - u) * v)
    rw [hid]
    simp only [abs_mul] at h4 h5
    nlinarith [mul_le_mul_of_nonneg_left ha1 ha]
  have hs : |x * y + u * v| ≤ (|u| + |v| + 1) ^ 2 := by
    have hm := mul_le_mul hx' hy' hy0 (by positivity : 0 ≤ |u| + a)
    have ht := abs_add_le (x * y) (u * v)
    simp only [abs_mul] at ht
    have hu := mul_le_mul_of_nonneg_left ha1 hu0
    have hv := mul_le_mul_of_nonneg_left ha1 hv0
    have haa := mul_le_mul_of_nonneg_left ha1 ha
    nlinarith [sq_nonneg |u|,sq_nonneg |v|]
  have hab := mul_le_mul hd hs (abs_nonneg _) (by positivity : 0 ≤ a * (|u| + |v| + 1))
  have hs1 : 1 ≤ |u| + |v| + 1 := by linarith
  have h34 : (|u| + |v| + 1) ^ 3 ≤ (|u| + |v| + 1) ^ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1)
      (pow_nonneg (zero_le_one.trans hs1) 3)]
  have h4 := three_sum_fourth_bound hu0 hv0
  have hu4 : |u| ^ 4 = u ^ 4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
  have hv4 : |v| ^ 4 = v ^ 4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
  rw [hu4,hv4] at h4
  have hc := mul_le_mul_of_nonneg_left (h34.trans h4) ha
  have hid : x ^ 2 * y ^ 2 - u ^ 2 * v ^ 2 = (x * y - u * v) * (x * y + u * v) := by ring
  rw [hid,abs_mul]
  nlinarith only [hab,hc]

theorem empirical_fourth_product_perturbation {p T : ℕ}
    (U V : Matrix (Fin p) (Fin T) ℝ) (hT : 0 < T) {a J : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hUV : ∀ i t, |U i t - V i t| ≤ a)
    (hU : ∀ i, (∑ t, U i t ^ 4) / (T : ℝ) ≤ J) (i j : Fin p) :
    |(∑ t, V i t ^ 2 * V j t ^ 2) / (T : ℝ) -
      (∑ t, U i t ^ 2 * U j t ^ 2) / (T : ℝ)| ≤ 27 * a * (1 + 2 * J) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hp (t : Fin T) := product_square_perturbation ha ha1
    (by simpa only [abs_sub_comm] using hUV i t) (by simpa only [abs_sub_comm] using hUV j t)
  have hs := (Finset.abs_sum_le_sum_abs (s := Finset.univ)
    (fun t => V i t ^ 2 * V j t ^ 2 - U i t ^ 2 * U j t ^ 2)).trans
      (Finset.sum_le_sum fun t _ => hp t)
  have hdiv := div_le_div_of_nonneg_right hs ht.le
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos ht]
  apply hdiv.trans
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hi := (div_le_iff₀ ht).mp (hU i)
  have hj := (div_le_iff₀ ht).mp (hU j)
  apply (div_le_iff₀ ht).mpr
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hi hj) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 27) ha)]

theorem square_error_of_bounded_target {x y w N : ℝ}
    (_hN : 0 ≤ N) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hy : |y| ≤ N) (he : |x - y| ≤ w) :
    |x ^ 2 - y ^ 2| ≤ (2 * N + 1) * w := by
  have hx : |x| ≤ N + 1 := by
    have h := abs_sub_le x y 0
    simp only [sub_zero] at h
    linarith
  have hs : |x + y| ≤ 2 * N + 1 := (abs_add_le x y).trans (by linarith)
  have hm := mul_le_mul he hs (abs_nonneg _) hw
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring,abs_mul]
  nlinarith only [hm]

end
end PoetFormal
