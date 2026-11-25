import PoetFormal.ProductUniformConcentration

/-! # Absorbing coordinate counts at logarithmic confidence levels -/
open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology
namespace PoetFormal
noncomputable section

def productLogMultiplier (cx cy p c r : ℝ) : ℝ :=
  8 * prefactorVarianceBudget (productTailPrefactor cx cy p) c r (productTailCoefficient cx cy p) p + 8

theorem productLogMultiplier_one_le (cx cy p c r : ℝ) : 1 ≤ productLogMultiplier cx cy p c r := by
  have h := prefactorVarianceBudget_pos (productTailPrefactor cx cy p) c r (productTailCoefficient cx cy p) p
  unfold productLogMultiplier
  linarith

theorem productConfidenceFailure_log (cx cy p c r : ℝ) {d : ℝ} (hd : 1 ≤ d) :
    productConfidenceFailure cx cy p c r (4 * productLogMultiplier cx cy p c r * Real.log d) ≤
      (44 + productTailPrefactor cx cy p) / d ^ 4 := by
  let B := productLogMultiplier cx cy p c r
  have hB : 1 ≤ B := productLogMultiplier_one_le _ _ _ _ _
  have hBp : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hl : 0 ≤ Real.log d := Real.log_nonneg hd
  have he : Real.exp (-(4 * Real.log d)) = 1 / d ^ 4 := by
    rw [Real.exp_neg, show (4 : ℝ) * Real.log d = Real.log (d ^ 4) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hd0 _)]
    simp only [one_div]
  have hsmall : Real.exp (-(4 * B * Real.log d)) ≤ 1 / d ^ 4 := by
    rw [← he]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) hl]
  have hmain : -(4 * B * Real.log d) / B = -(4 * Real.log d) := by field_simp
  change 4 * Real.exp (-(4 * B * Real.log d) / B) +
    (40 + productTailPrefactor cx cy p) * Real.exp (-(4 * B * Real.log d)) ≤ _
  rw [hmain, he]
  have hK := productTailPrefactor_pos cx cy p
  have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 40 + productTailPrefactor cx cy p by linarith)
  calc
    _ ≤ 4 * (1 / d ^ 4) + (40 + productTailPrefactor cx cy p) * (1 / d ^ 4) := by linarith
    _ = _ := by ring

theorem product_log_union_loss (cx cy p c r : ℝ) {a b d : ℕ}
    (ha : a ≤ d) (hb : b ≤ d) (hd : 1 ≤ d) :
    (a : ℝ≥0∞) * b * ENNReal.ofReal
      (productConfidenceFailure cx cy p c r (4 * productLogMultiplier cx cy p c r * Real.log d)) ≤
    ENNReal.ofReal ((44 + productTailPrefactor cx cy p) / (d : ℝ) ^ 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := productConfidenceFailure_log cx cy p c r (show (1 : ℝ) ≤ d by exact_mod_cast hd)
  have hab : (a : ℝ) * b ≤ (d : ℝ) ^ 2 := by
    have ha' : (a : ℝ) ≤ d := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ d := by exact_mod_cast hb
    nlinarith [mul_le_mul ha' hb' (Nat.cast_nonneg b) (Nat.cast_nonneg d)]
  have hK : 0 ≤ 44 + productTailPrefactor cx cy p := by have := productTailPrefactor_pos cx cy p; linarith
  have hh : (a : ℝ) * b * productConfidenceFailure cx cy p c r
      (4 * productLogMultiplier cx cy p c r * Real.log d) ≤
      (44 + productTailPrefactor cx cy p) / (d : ℝ) ^ 2 := by
    calc
      _ ≤ (a : ℝ) * b * ((44 + productTailPrefactor cx cy p) / (d : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ (d : ℝ) ^ 2 * ((44 + productTailPrefactor cx cy p) / (d : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hab (by positivity)
      _ = _ := by field_simp
  simpa only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (a : ℝ) * b),
    ENNReal.ofReal_mul (Nat.cast_nonneg a), ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hh

theorem product_log_radius {N : ℕ} (hN : 0 < N) {B d : ℝ} (hB : 0 ≤ B) (hd : 1 ≤ d) :
    outerGaussianRadius N (4 * B * Real.log d) / N =
      (2 * Real.sqrt B) * Real.sqrt (Real.log d / N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := Real.sq_sqrt hn.le
  have hsn : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  unfold outerGaussianRadius
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * B), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_div (Real.log_nonneg hd)]
  norm_num only [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 2) |>.mpr (by norm_num : (2 : ℝ) * 2 = 4)]
  field_simp
  rw [hs]
  ring

theorem sampleProductError_log_confidence_eventually
    {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {a b d N : ℕ → ℕ} (Z : ∀ n, ℤ → Ω n → E n)
    (u : ∀ n, Fin (a n) → E n → ℝ) (v : ∀ n, Fin (b n) → E n → ℝ)
    (hs : ∀ n, Mixing.IsStrictlyStationary (Z n) (μ n)) (hZ : ∀ n z, Measurable (Z n z))
    (hu : ∀ n i, Measurable (u n i)) (hv : ∀ n j, Measurable (v n j))
    {cx cy rx ry ru rf rm c : ℝ} (hcx : 0 < cx) (hcy : 0 < cy)
    (hru : 0 < ru) (hrf : 0 < rf) (hrm : 0 < rm) (hc : 0 < c)
    (hpx : 2 * poetProductTailExponent ru rf ≤ rx) (hpy : 2 * poetProductTailExponent ru rf ≤ ry)
    (htu : ∀ n i z s, 0 < s → μ n {ω | s < |u n i (Z n z ω)|} ≤ ENNReal.ofReal (Real.exp (-cx * s ^ rx)))
    (htv : ∀ n j z s, 0 < s → μ n {ω | s < |v n j (Z n z ω)|} ≤ ENNReal.ofReal (Real.exp (-cy * s ^ ry)))
    (hmix : ∀ n (k : ℕ), 0 < k → Mixing.alphaMixCoeff (μ n) (Mixing.pastSigma (Z n) 0)
      (Mixing.futureSigma (Z n) k) ≤ Real.exp (-c * (k : ℝ) ^ rm))
    (hN : Tendsto N atTop atTop) (hd : Tendsto d atTop atTop)
    (ha : ∀ᶠ n in atTop, a n ≤ d n) (hb : ∀ᶠ n in atTop, b n ≤ d n)
    (hgrowth : (fun n => Real.log (d n)) =o[atTop]
      (fun n => (N n : ℝ) ^ (poetDimensionExponent ru rf rm / 6))) :
    let p := poetProductTailExponent ru rf
    let C := productConfidenceScale cx cy p * (2 * Real.sqrt (productLogMultiplier cx cy p c rm))
    ∀ᶠ n in atTop,
      μ n {ω | ∃ i j, C * Real.sqrt (Real.log (d n) / N n) <
        |sampleProductError (μ n) (Z n) (u n) (v n) (N n) ω i j|} ≤
      ENNReal.ofReal ((44 + productTailPrefactor cx cy p) / (d n : ℝ) ^ 2) := by
  let p := poetProductTailExponent ru rf
  let B := productLogMultiplier cx cy p c rm
  have hB : 1 ≤ B := productLogMultiplier_one_le _ _ _ _ _
  have hlog : Tendsto (fun n => Real.log (d n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)
  have hy1 : ∀ᶠ n in atTop, 1 ≤ 4 * B * Real.log (d n) := by
    filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with n hn
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hn), hB, hn]
  have ht := sampleProductError_poet_confidence_eventually μ Z u v hs hZ hu hv hcx hcy hru hrf hrm hc hpx hpy
    htu htv hmix hN (hgrowth.const_mul_left (4 * B)) hy1
  filter_upwards [ht, ha, hb, hN.eventually (eventually_ge_atTop 1),
    hd.eventually (eventually_ge_atTop 1)] with n ht' ha' hb' hn hd'
  have hradius := product_log_radius hn (show 0 ≤ B by linarith) (show (1 : ℝ) ≤ d n by exact_mod_cast hd')
  have he : productConfidenceScale cx cy p * outerGaussianRadius (N n) (4 * B * Real.log (d n)) / N n =
      (productConfidenceScale cx cy p * (2 * Real.sqrt B)) * Real.sqrt (Real.log (d n) / N n) := by
    rw [mul_div_assoc, hradius]
    ring
  change μ n {ω | ∃ i j, productConfidenceScale cx cy p * outerGaussianRadius (N n) (4 * B * Real.log (d n)) / N n <
    |sampleProductError (μ n) (Z n) (u n) (v n) (N n) ω i j|} ≤ _ at ht'
  rw [he] at ht'
  exact ht'.trans (product_log_union_loss cx cy p c rm ha' hb' hd')

end
end PoetFormal
