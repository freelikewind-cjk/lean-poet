import PoetFormal.PrefactorTailMoments
import PoetFormal.OuterBlockAsymptotic

/-! # Product and centering tails without coordinate independence

The prefactor is paid explicitly at small thresholds and after centering.
These results supply the marginal-tail interface needed by concentration.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem prefactor_tail_weaken {X : Ω → ℝ} {K c r d p : ℝ}
    (hK : 0 ≤ K) (hd : 0 < d) (hp : 0 < p) (hdc : d ≤ c) (hpr : p ≤ r)
    (htail : ∀ s, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * s ^ r))) :
    ∀ s, 0 < s → μ {ω | s < |X ω|} ≤
      ENNReal.ofReal (((K + 1) * Real.exp d) * Real.exp (-d * s ^ p)) := by
  intro s hs
  have hde : 1 ≤ Real.exp d := Real.one_le_exp_iff.mpr hd.le
  by_cases hsmall : s ≤ 1
  · have hpow := Real.rpow_le_one hs.le hsmall hp.le
    have hexp : 1 ≤ Real.exp d * Real.exp (-d * s ^ p) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hpow hd.le]
    have h1 : 1 ≤ ((K + 1) * Real.exp d) * Real.exp (-d * s ^ p) := by
      have h := mul_le_mul_of_nonneg_left hexp (show 0 ≤ K + 1 by linarith)
      nlinarith only [h, hK]
    exact (prob_le_one).trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1)
  · have hs1 : 1 ≤ s := (lt_of_not_ge hsmall).le
    have hpow := Real.rpow_le_rpow_of_exponent_le hs1 hpr
    have hprod := mul_le_mul hdc hpow (Real.rpow_nonneg hs.le p) (hd.le.trans hdc)
    have hexp : Real.exp (-c * s ^ r) ≤ Real.exp (-d * s ^ p) := by
      simpa only [neg_mul] using Real.exp_le_exp.mpr (neg_le_neg hprod)
    have hK' : K ≤ (K + 1) * Real.exp d := by nlinarith only [hK, hde]
    exact (htail s hs).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hK' hexp (Real.exp_pos _).le (by positivity)))

omit [IsProbabilityMeasure μ] in
theorem product_prefactor_tail {X Y : Ω → ℝ} {KX KY c p : ℝ}
    (hKX : 0 ≤ KX) (hKY : 0 ≤ KY) (_hc : 0 < c) (_hp : 0 < p)
    (hX : ∀ s, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (KX * Real.exp (-c * s ^ (2 * p))))
    (hY : ∀ s, 0 < s → μ {ω | s < |Y ω|} ≤ ENNReal.ofReal (KY * Real.exp (-c * s ^ (2 * p)))) :
    ∀ s, 0 < s → μ {ω | s < |X ω * Y ω|} ≤ ENNReal.ofReal ((KX + KY) * Real.exp (-c * s ^ p)) := by
  intro s hs
  have hsqrt := Real.sqrt_pos.mpr hs
  have hsq := Real.mul_self_sqrt hs.le
  have hsub : {ω | s < |X ω * Y ω|} ⊆ {ω | Real.sqrt s < |X ω|} ∪ {ω | Real.sqrt s < |Y ω|} := by
    intro ω hω
    by_cases hx : Real.sqrt s < |X ω|
    · exact Or.inl hx
    · by_cases hy : Real.sqrt s < |Y ω|
      · exact Or.inr hy
      · have hb := mul_le_mul (le_of_not_gt hx) (le_of_not_gt hy) (abs_nonneg _) hsqrt.le
        change s < |X ω * Y ω| at hω
        rw [abs_mul] at hω
        exact False.elim (by linarith)
  have hpow : Real.sqrt s ^ (2 * p) = s ^ p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    congr 1
    ring
  apply (measure_mono hsub).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (hX _ hsqrt) (hY _ hsqrt)).trans_eq
  rw [hpow, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem prefactor_tail_mean_bound {X : Ω → ℝ} (hX : Measurable X) {K c r : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r)
    (htail : ∀ s, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * s ^ r))) :
    |∫ ω, X ω ∂μ| ≤ prefactorTailL4 K c r := by
  have h4 := memLp_four_of_prefactor_tail hX hK hc hr htail
  have h := integral_abs_indicator_le_sqrt (S := Set.univ) (h4.1.mono_exponent (by norm_num)) MeasurableSet.univ
  simp only [Set.indicator_univ, probReal_univ, Real.sqrt_one, mul_one] at h
  exact abs_integral_le_integral_abs.trans (h.trans ((sqrt_second_moment_le_L4 h4.1).trans h4.2))

theorem centered_prefactor_tail {X : Ω → ℝ} {K c r D : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hD : 0 ≤ D)
    (hmean : |∫ ω, X ω ∂μ| ≤ D)
    (htail : ∀ s, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * s ^ r))) :
    ∀ s, 0 < s → μ {ω | s < |X ω - ∫ v, X v ∂μ|} ≤
      ENNReal.ofReal (((K + 1) * Real.exp (c * D ^ r)) * Real.exp (-(c / 2 ^ r) * s ^ r)) := by
  intro s hs
  have h2 : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
  have hcd : 0 ≤ c * D ^ r := by positivity
  by_cases hsmall : s ≤ 2 * D
  · have hp := Real.rpow_le_rpow hs.le hsmall hr.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD] at hp
    have hd : (c / 2 ^ r) * s ^ r ≤ c * D ^ r := by
      have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ c / 2 ^ r by positivity)
      have he : (c / 2 ^ r) * ((2 : ℝ) ^ r * D ^ r) = c * D ^ r := by field_simp
      rwa [he] at h
    have he : 1 ≤ Real.exp (c * D ^ r) * Real.exp (-(c / 2 ^ r) * s ^ r) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith)
    have hh : 1 ≤ ((K + 1) * Real.exp (c * D ^ r)) * Real.exp (-(c / 2 ^ r) * s ^ r) := by
      have h := mul_le_mul_of_nonneg_left he (show 0 ≤ K + 1 by linarith)
      nlinarith only [h, hK]
    exact (prob_le_one).trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh)
  · have hsub : {ω | s < |X ω - ∫ v, X v ∂μ|} ⊆ {ω | s / 2 < |X ω|} := by
      intro ω hω
      change s < |X ω - ∫ v, X v ∂μ| at hω
      change s / 2 < |X ω|
      have ht := abs_sub (X ω) (∫ v, X v ∂μ)
      have hsD : 2 * D < s := lt_of_not_ge hsmall
      linarith
    have he : -c * (s / 2) ^ r = -(c / 2 ^ r) * s ^ r := by
      rw [Real.div_rpow hs.le (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hK' : K ≤ (K + 1) * Real.exp (c * D ^ r) := by
      have h := Real.one_le_exp_iff.mpr hcd
      nlinarith only [h, hK]
    apply (measure_mono hsub).trans
    apply (htail (s / 2) (by positivity)).trans
    rw [he]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK' (Real.exp_pos _).le)

theorem centered_product_from_marginal_tails {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y)
    {cx cy rx ry p : ℝ} (hcx : 0 < cx) (hcy : 0 < cy) (hp : 0 < p)
    (hpx : 2 * p ≤ rx) (hpy : 2 * p ≤ ry)
    (hX : ∀ s, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (Real.exp (-cx * s ^ rx)))
    (hY : ∀ s, 0 < s → μ {ω | s < |Y ω|} ≤ ENNReal.ofReal (Real.exp (-cy * s ^ ry))) :
    let c := min cx cy
    let K := 4 * Real.exp c
    let D := prefactorTailL4 K c p
    ∀ s, 0 < s → μ {ω | s < |X ω * Y ω - ∫ v, X v * Y v ∂μ|} ≤
      ENNReal.ofReal (((K + 1) * Real.exp (c * D ^ p)) * Real.exp (-(c / 2 ^ p) * s ^ p)) := by
  have hc : 0 < min cx cy := lt_min hcx hcy
  have hx := prefactor_tail_weaken (K := 1) (d := min cx cy) (p := 2 * p)
    (by norm_num) hc (by positivity) (min_le_left _ _) hpx (by simpa only [one_mul] using hX)
  have hy := prefactor_tail_weaken (K := 1) (d := min cx cy) (p := 2 * p)
    (by norm_num) hc (by positivity) (min_le_right _ _) hpy (by simpa only [one_mul] using hY)
  have hprod : ∀ s, 0 < s → μ {ω | s < |X ω * Y ω|} ≤
      ENNReal.ofReal ((4 * Real.exp (min cx cy)) * Real.exp (-min cx cy * s ^ p)) := by
    have h := product_prefactor_tail (X := X) (Y := Y) (KX := 2 * Real.exp (min cx cy)) (KY := 2 * Real.exp (min cx cy))
      (by positivity) (by positivity) hc hp (by simpa only [one_add_one_eq_two] using hx)
      (by simpa only [one_add_one_eq_two] using hy)
    intro s hs
    convert h s hs using 1
    congr 2
    ring
  exact centered_prefactor_tail (by positivity) hc hp (prefactorTailL4_nonneg (by positivity) _ _)
    (prefactor_tail_mean_bound (hXm.mul hYm) (by positivity) hc hp hprod) hprod

end
end PoetFormal
