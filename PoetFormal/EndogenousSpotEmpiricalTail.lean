import PoetFormal.EndogenousSpotPredictableVariance
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # A bounded-mark martingale tail using the realized sum of squares

An exponential supermartingale on any filtered probability space controls the
sum of observations minus their one-step conditional means on paths with
small observed quadratic sum. Tilts of both signs give the two-sided bound.
-/

open Filter MeasureTheory Set
open scoped BigOperators MeasureTheory

namespace PoetFormal.EndogenousSpotEmpiricalTail

noncomputable section

/-- The quadratic remainder for the logarithm on the real half-unit interval. -/
theorem exp_sub_sq_le_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp (x - x^2) ≤ 1 + x := by
  have hp : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hnorm : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hx.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have h := Complex.norm_log_one_add_sub_self_le hnorm
  rw [show (1:ℂ) + (x:ℂ) = ((1+x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hp.le, ← Complex.ofReal_sub] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  have hinv : (1 - |x|)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hrem : |Real.log (1+x) - x| ≤ x^2 := by
    refine h.trans ?_
    have hsq := mul_le_mul_of_nonneg_left hinv (sq_nonneg |x|)
    rw [sq_abs] at *
    linarith
  apply (Real.le_log_iff_exp_le hp).mp
  linarith [(abs_le.mp hrem).1]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private def stepExp (θ : ℝ) (Z : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (θ * Z ω - (θ * Z ω)^2)

private theorem integrable_stepExp {θ K : ℝ} (hθ : |θ| * K ≤ 1/2)
    {Z : Ω → ℝ} (hZ : Measurable Z) (hb : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    Integrable (stepExp θ Z) μ := by
  have hmez : Measurable (stepExp θ Z) := by unfold stepExp; fun_prop
  apply Integrable.of_bound hmez.aestronglyMeasurable 2
  filter_upwards [hb] with ω hω
  have hsmall : |θ * Z ω| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg θ)).trans hθ
  change ‖Real.exp _‖ ≤ (2 : ℝ)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (exp_sub_sq_le_one_add hsmall).trans (by linarith [(abs_le.mp hsmall).2])

/-- The conditional moment bound starts from the pointwise inequality.
The bound K only controls the original observation. -/
theorem condExp_empirical_step {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Z : Ω → ℝ} (hZ : Measurable[mΩ] Z) {θ K : ℝ}
    (hθ : |θ| * K ≤ 1/2) (hb : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    μ[(fun ω => Real.exp (θ * Z ω - (θ * Z ω)^2)) | m] ≤ᵐ[μ]
      fun ω => Real.exp (θ * μ[Z | m] ω) := by
  let one : Ω → ℝ := fun _ => 1
  have h1 : Integrable one μ := integrable_const 1
  have hZI : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable K
    (by simpa only [Real.norm_eq_abs] using hb)
  have hle : stepExp θ Z ≤ᵐ[μ] one + θ • Z := by
    filter_upwards [hb] with ω hω
    apply exp_sub_sq_le_one_add
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg θ)).trans hθ
  have hc := condExp_mono (m := m) (integrable_stepExp μ hθ hZ hb)
    (h1.add (hZI.smul θ)) hle
  have ha := condExp_add (μ := μ) h1 (hZI.smul θ) m
  have hm' := condExp_smul (μ := μ) θ Z m
  have hone : μ[one | m] = one := condExp_const hm 1
  filter_upwards [hc, ha, hm'] with ω hω hadd hmul
  calc
    _ ≤ μ[one + θ • Z | m] ω := hω
    _ = 1 + θ * μ[Z | m] ω := by
      rw [hadd]
      simp only [Pi.add_apply, hone, one, hmul, Pi.smul_apply, smul_eq_mul]
    _ ≤ _ := by linarith [Real.add_one_le_exp (θ * μ[Z | m] ω)]

variable (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)

/-- The mark at time j + 1 is centered at its conditional mean at time j. -/
def centeredSum (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, (Z (j + 1) ω - μ[Z (j + 1) | ℱ j] ω)

def squareSum (n : ℕ) : Ω → ℝ :=
  EndogenousSpotPredictableVariance.realized (fun j ω => Z j ω ^ 2) n

def logWealth (θ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  θ * centeredSum μ ℱ Z n ω - θ^2 * squareSum Z n ω

def wealth (θ : ℝ) (n : ℕ) (ω : Ω) : ℝ := Real.exp (logWealth μ ℱ Z θ n ω)

omit [IsProbabilityMeasure μ] in
private theorem logWealth_measurable (hZ : Adapted ℱ Z) (θ : ℝ) (n : ℕ) :
    Measurable[ℱ n] (logWealth μ ℱ Z θ n) := by
  have hcenter : Measurable[ℱ n] (centeredSum μ ℱ Z n) := by
    apply Finset.measurable_fun_sum
    intro j hj
    have hjn := Finset.mem_range.mp hj
    exact (hZ.measurable_le (Nat.succ_le_of_lt hjn)).sub
      (stronglyMeasurable_condExp.measurable.mono (ℱ.mono hjn.le) le_rfl)
  have hsq : Measurable[ℱ n] (squareSum Z n) := by
    unfold squareSum EndogenousSpotPredictableVariance.realized
    apply Finset.measurable_fun_sum
    intro j hj
    exact (hZ.measurable_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).pow_const 2
  exact (measurable_const.mul hcenter).sub (measurable_const.mul hsq)

private theorem wealth_integrable (hZ : Adapted ℱ Z) {θ K : ℝ}
    (hθ : |θ| * K ≤ 1/2) (hb : ∀ j, ∀ᵐ ω ∂μ, |Z (j + 1) ω| ≤ K) (n : ℕ) :
    Integrable (wealth μ ℱ Z θ n) μ := by
  have hm := (logWealth_measurable μ ℱ Z hZ θ n).mono (ℱ.le n) le_rfl
  apply Integrable.of_bound (Real.measurable_exp.comp hm).aestronglyMeasurable (Real.exp n)
  have hm' (j : ℕ) : ∀ᵐ ω ∂μ, |μ[Z (j + 1) | ℱ j] ω| ≤ K :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (hb j)
  filter_upwards [ae_all_iff.mpr hm', ae_all_iff.mpr hb] with ω hcω hzω
  change ‖Real.exp (logWealth μ ℱ Z θ n ω)‖ ≤ Real.exp n
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hcen : θ * centeredSum μ ℱ Z n ω ≤ n := by
    unfold centeredSum
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _j ∈ Finset.range n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        let z := Z (j + 1) ω
        let a := μ[Z (j + 1) | ℱ j] ω
        have hs : |z-a| ≤ K + K := (abs_sub _ _).trans (add_le_add (hzω j) (hcω j))
        calc
          θ * (z-a) ≤ |θ * (z-a)| := le_abs_self _
          _ ≤ |θ| * (K+K) := by rw [abs_mul]; gcongr
          _ ≤ 1 := by linarith [mul_add |θ| K K]
      _ = n := by simp
  apply (sub_le_self _ ?_).trans hcen
  apply mul_nonneg (sq_nonneg _)
  unfold squareSum EndogenousSpotPredictableVariance.realized
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

/-- The empirical exponential process is a supermartingale for either sign
of the tilt, so a single argument covers both tails. -/
theorem wealth_supermartingale (hZ : Adapted ℱ Z) {θ K : ℝ}
    (hθ : |θ| * K ≤ 1/2) (hb : ∀ j, ∀ᵐ ω ∂μ, |Z (j + 1) ω| ≤ K) :
    Supermartingale (wealth μ ℱ Z θ) ℱ μ := by
  apply supermartingale_nat
  · exact fun j => (Real.measurable_exp.comp
      (logWealth_measurable μ ℱ Z hZ θ j)).stronglyMeasurable
  · exact wealth_integrable μ ℱ Z hZ hθ hb
  intro n
  let B : Ω → ℝ := fun ω =>
    Real.exp (logWealth μ ℱ Z θ n ω - θ * μ[Z (n+1) | ℱ n] ω)
  have hB : Measurable[ℱ n] B := Real.measurable_exp.comp
    ((logWealth_measurable μ ℱ Z hZ θ n).sub
      (measurable_const.mul stronglyMeasurable_condExp.measurable))
  have hf : wealth μ ℱ Z θ (n+1) = B * stepExp θ (Z (n+1)) := by
    funext ω
    change Real.exp _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    congr 1
    simp only [logWealth, centeredSum, squareSum, EndogenousSpotPredictableVariance.realized,
      Finset.sum_range_succ]
    ring
  have hI : Integrable (B * stepExp θ (Z (n+1))) μ :=
    hf ▸ wealth_integrable μ ℱ Z hZ hθ hb (n+1)
  have hPull := condExp_mul_of_stronglyMeasurable_left hB.stronglyMeasurable
    hI (integrable_stepExp μ hθ hZ.measurable (hb n))
  have hE := condExp_empirical_step μ (ℱ.le n) hZ.measurable hθ (hb n)
  rw [hf]
  filter_upwards [hPull, hE] with ω hp he
  calc
    _ = B ω * μ[stepExp θ (Z (n+1)) | ℱ n] ω := hp
    _ ≤ B ω * Real.exp (θ * μ[Z (n+1) | ℱ n] ω) :=
      mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
    _ = wealth μ ℱ Z θ n ω := by
      unfold B wealth
      rw [← Real.exp_add, sub_add_cancel]

theorem integral_wealth_le_one (hZ : Adapted ℱ Z) {θ K : ℝ}
    (hθ : |θ| * K ≤ 1/2) (hb : ∀ j, ∀ᵐ ω ∂μ, |Z (j+1) ω| ≤ K) (n : ℕ) :
    ∫ ω, wealth μ ℱ Z θ n ω ∂μ ≤ 1 := by
  have hS := wealth_supermartingale μ ℱ Z hZ hθ hb
  calc
    _ = ∫ ω, μ[wealth μ ℱ Z θ n | ℱ 0] ω ∂μ := (integral_condExp (ℱ.le 0)).symm
    _ ≤ ∫ ω, wealth μ ℱ Z θ 0 ω ∂μ :=
      integral_mono_ae integrable_condExp (hS.integrable 0) (hS.2.1 0 n (Nat.zero_le n))
    _ = 1 := by
      simp [wealth, logWealth, centeredSum, squareSum, EndogenousSpotPredictableVariance.realized]

private theorem tilted_tail (hZ : Adapted ℱ Z) {θ K : ℝ} (hθ : |θ| * K ≤ 1/2)
    (hb : ∀ j, ∀ᵐ ω ∂μ, |Z (j+1) ω| ≤ K) (n : ℕ) (t v : ℝ) :
    μ.real {ω | t ≤ θ * centeredSum μ ℱ Z n ω ∧ squareSum Z n ω ≤ v} ≤
      Real.exp (-t + θ^2 * v) := by
  let level := t - θ^2 * v
  have hsub : {ω | t ≤ θ * centeredSum μ ℱ Z n ω ∧ squareSum Z n ω ≤ v} ⊆
      {ω | Real.exp level ≤ wealth μ ℱ Z θ n ω} := by
    intro ω h
    exact Real.exp_le_exp.mpr (sub_le_sub h.1 (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)))
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := wealth μ ℱ Z θ n)
    (ae_of_all _ fun _ => Real.exp_nonneg _) (wealth_integrable μ ℱ Z hZ hθ hb n) (Real.exp level)
  have hle : μ.real {ω | Real.exp level ≤ wealth μ ℱ Z θ n ω} ≤ 1 / Real.exp level :=
    (le_div_iff₀ (Real.exp_pos level)).mpr (by
      simpa [mul_comm] using hm.trans (integral_wealth_le_one μ ℱ Z hZ hθ hb n))
  refine (measureReal_mono hsub).trans (hle.trans_eq ?_)
  rw [one_div, ← Real.exp_neg]
  congr 1
  unfold level
  ring

/-- One-sided deviation on paths with realized quadratic sum at most v. -/
theorem upper_tail (hZ : Adapted ℱ Z) {θ K : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ*K ≤ 1/2)
    (hb : ∀ j, ∀ᵐ ω ∂μ, |Z (j+1) ω| ≤ K) (n : ℕ) (t v : ℝ) :
    μ.real {ω | t ≤ centeredSum μ ℱ Z n ω ∧ squareSum Z n ω ≤ v} ≤
      Real.exp (-(θ*t) + θ^2*v) := by
  refine (measureReal_mono (μ := μ) (s₂ :=
    {ω | θ*t ≤ θ * centeredSum μ ℱ Z n ω ∧ squareSum Z n ω ≤ v}) ?_).trans
    (tilted_tail μ ℱ Z hZ (θ := θ) (by simpa [abs_of_nonneg hθ0] using hθ) hb n (θ*t) v)
  exact fun _ h => ⟨mul_le_mul_of_nonneg_left h.1 hθ0, h.2⟩

/-- Two-sided version for any nonnegative admissible tilt. -/
theorem two_sided_tail (hZ : Adapted ℱ Z) {θ K : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ*K ≤ 1/2)
    (hb : ∀ j, ∀ᵐ ω ∂μ, |Z (j+1) ω| ≤ K) (n : ℕ) (t v : ℝ) :
    μ.real {ω | t ≤ |centeredSum μ ℱ Z n ω| ∧ squareSum Z n ω ≤ v} ≤
      2 * Real.exp (-(θ*t) + θ^2*v) := by
  let A := {ω | θ*t ≤ θ * centeredSum μ ℱ Z n ω ∧ squareSum Z n ω ≤ v}
  let B := {ω | θ*t ≤ -θ * centeredSum μ ℱ Z n ω ∧ squareSum Z n ω ≤ v}
  have hsub : {ω | t ≤ |centeredSum μ ℱ Z n ω| ∧ squareSum Z n ω ≤ v} ⊆ A ∪ B := by
    intro ω h
    by_cases hp : 0 ≤ centeredSum μ ℱ Z n ω
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg hp] using h.1) hθ0, h.2⟩
    · right
      refine ⟨?_, h.2⟩
      simpa [neg_mul, mul_neg] using mul_le_mul_of_nonneg_left
        (show t ≤ -centeredSum μ ℱ Z n ω by simpa [abs_of_neg (lt_of_not_ge hp)] using h.1) hθ0
  have hA := tilted_tail μ ℱ Z hZ (θ := θ) (by simpa [abs_of_nonneg hθ0] using hθ) hb n (θ*t) v
  have hB := tilted_tail μ ℱ Z hZ (θ := -θ) (by simpa [abs_of_nonneg hθ0] using hθ) hb n (θ*t) v
  calc
    _ ≤ μ.real A + μ.real B := (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ _ := by simpa [A, B, neg_sq, two_mul] using add_le_add hA hB

/-- The nonnegative tilt t / (2 (v + K t)) yields an explicit tail whose
denominator involves the observed square sum and the deterministic mark bound. -/
theorem empirical_bernstein (hZ : Adapted ℱ Z) {K : ℝ} (hK : 0 < K)
    (hb : ∀ j, ∀ᵐ ω ∂μ, |Z (j+1) ω| ≤ K)
    (n : ℕ) {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    μ.real {ω | t ≤ |centeredSum μ ℱ Z n ω| ∧ squareSum Z n ω ≤ v} ≤
      2 * Real.exp (-(t^2) / (4 * (v + K*t))) := by
  let u := v + K*t
  let θ := t / (2*u)
  have hu : 0 < u := add_pos_of_nonneg_of_pos hv (mul_pos hK ht)
  have hθ0 : 0 ≤ θ := (div_pos ht (mul_pos two_pos hu)).le
  have hθ : θ * K ≤ 1 / 2 := by
    unfold θ
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos hu)]
    unfold u
    linarith [mul_comm K t]
  apply (two_sided_tail μ ℱ Z hZ hθ0 hθ hb n t v).trans
  have hvu : v ≤ u := le_add_of_nonneg_right (mul_nonneg hK.le ht.le)
  have hexp : -(θ*t) + θ^2*v ≤ -(t^2)/(4*u) := by
    calc
      _ ≤ -(θ*t) + θ^2*u := add_le_add le_rfl (mul_le_mul_of_nonneg_left hvu (sq_nonneg _))
      _ = _ := by unfold θ; field_simp; ring
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

end

end PoetFormal.EndogenousSpotEmpiricalTail
