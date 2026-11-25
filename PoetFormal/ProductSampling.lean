import PoetFormal.ProductMoments
import PoetFormal.MixingSampleMean
import PoetFormal.MatrixMeanSquare

/-! # Actual second-moment sampling errors under the source process

Joint stationarity and mixing are transported to products of coordinates.
The resulting matrix bound does not impose p²/T -> 0. It is intended for
the p-normalized spectral perturbation in C.4, not C.3's maximum-entry rate.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {p q T : ℕ}

def productSamplingConstant (bu ru bv rv c r : ℝ) : ℝ :=
  ∑' k : ℤ, Mixing.covarianceEnvelope
    ((tailFourthBudget (bu ^ ru)⁻¹ (ru / 2) +
      tailFourthBudget (bv ^ rv)⁻¹ (rv / 2)) ^ (1 / 4 : ℝ)) c r k

theorem product_centered_average_of_source
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (u v : E → ℝ) (hu : Measurable u) (hv : Measurable v) (hT : 0 < T)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    {bu ru bv rv c r : ℝ} (hbu : 0 < bu) (hru : 0 < ru) (hbv : 0 < bv) (hrv : 0 < rv)
    (hc : 0 < c) (hr : 0 < r)
    (htu : ∀ s (x : ℝ), 0 < x → μ {ω | x < |u (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / bu) ^ ru)))
    (htv : ∀ s (x : ℝ), 0 < x → μ {ω | x < |v (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / bv) ^ rv)))
    (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
      (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤ Real.exp (-c * (n : ℝ) ^ r)) :
    Integrable (fun ω => centeredAverage μ
      (fun t : Fin T => fun ω => u (Z (t : ℤ) ω) * v (Z (t : ℤ) ω)) ω ^ 2) μ ∧
    (∫ ω, centeredAverage μ
      (fun t : Fin T => fun ω => u (Z (t : ℤ) ω) * v (Z (t : ℤ) ω)) ω ^ 2 ∂μ) ≤
      productSamplingConstant bu ru bv rv c r / (T : ℝ) := by
  let X : ℤ → Ω → ℝ := fun s ω => u (Z s ω) * v (Z s ω)
  have h4 s := product_fourth_moment (hu.comp (hZ s)) (hv.comp (hZ s))
    (eighth_moment_of_source_tail (hu.comp (hZ s)) hbu hru (htu s)).1
    (eighth_moment_of_source_tail (hv.comp (hZ s)) hbv hrv (htv s)).1
    (eighth_moment_of_source_tail (hu.comp (hZ s)) hbu hru (htu s)).2
    (eighth_moment_of_source_tail (hv.comp (hZ s)) hbv hrv (htv s)).2
  have hlp s := memLp_four_of_moment ((hu.comp (hZ s)).mul (hv.comp (hZ s))) (h4 s).1 (h4 s).2
  have hX s : Measurable (X s) := (hu.mul hv).comp (hZ s)
  have hs : Mixing.IsStrictlyStationary X μ := hstat.comp hZ (hu.mul hv)
  have hxmix := Mixing.mixing_bound_of_positive_lags X hr (fun n hn =>
    (Mixing.alpha_process_comp_le Z (hu.mul hv) n).trans (hmix n hn))
  constructor
  · exact centeredAverage_square_integrable μ _ (fun t => (hlp (t : ℤ)).1.mono_exponent (by norm_num))
  · exact centeredAverage_mean_square_of_mixing μ X hT hs hX (fun s => (hlp s).1)
      (Real.rpow_nonneg (add_nonneg (tailFourthBudget_nonneg _ _) (tailFourthBudget_nonneg _ _)) _)
      hc hr (fun s => (hlp s).2) hxmix

def sampleProductError (μ : Measure Ω) (Z : ℤ → Ω → E)
    (u : Fin p → E → ℝ) (v : Fin q → E → ℝ) (T : ℕ) (ω : Ω) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j => centeredAverage μ
    (fun t : Fin T => fun ω => u i (Z (t : ℤ) ω) * v j (Z (t : ℤ) ω)) ω

/-- The defined error is the observed sample second moment minus its
population value at time zero, rather than an abstract surrogate error. -/
theorem sampleProductError_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℤ → Ω → E) (u : Fin p → E → ℝ) (v : Fin q → E → ℝ)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hu : ∀ i, Measurable (u i)) (hv : ∀ j, Measurable (v j)) (hT : 0 < T)
    (ω : Ω) (i : Fin p) (j : Fin q) :
    sampleProductError μ Z u v T ω i j =
      (∑ t : Fin T, u i (Z (t : ℤ) ω) * v j (Z (t : ℤ) ω)) / (T : ℝ) -
        ∫ w, u i (Z 0 w) * v j (Z 0 w) ∂μ := by
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hs := hstat.comp hZ ((hu i).mul (hv j))
  have hmean (t : Fin T) :
      (∫ w, u i (Z (t : ℤ) w) * v j (Z (t : ℤ) w) ∂μ) =
        ∫ w, u i (Z 0 w) * v j (Z 0 w) ∂μ := by
    simpa only [zero_add, Pi.mul_apply] using hs.integral_shift
      (fun s => ((hu i).mul (hv j)).comp (hZ s)) 0 (t : ℤ)
  simp only [sampleProductError, Matrix.of_apply, centeredAverage, hmean,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

section SourceArray

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
variable (u : Fin p → E → ℝ) (v : Fin q → E → ℝ)
variable (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
variable (hu : ∀ i, Measurable (u i)) (hv : ∀ j, Measurable (v j))
variable {bu ru bv rv c r : ℝ} (hbu : 0 < bu) (hru : 0 < ru) (hbv : 0 < bv) (hrv : 0 < rv)
variable (hc : 0 < c) (hr : 0 < r)
variable (htu : ∀ i s (x : ℝ), 0 < x → μ {ω | x < |u i (Z s ω)|} ≤
  ENNReal.ofReal (Real.exp (-(x / bu) ^ ru)))
variable (htv : ∀ j s (x : ℝ), 0 < x → μ {ω | x < |v j (Z s ω)|} ≤
  ENNReal.ofReal (Real.exp (-(x / bv) ^ rv)))
variable (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
  (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤ Real.exp (-c * (n : ℝ) ^ r))

include hstat hZ hu hv hbu hru hbv hrv hc hr htu htv hmix

theorem sampleProductError_moments_of_source (hT : 0 < T) (i : Fin p) (j : Fin q) :
    Integrable (fun ω => sampleProductError μ Z u v T ω i j ^ 2) μ ∧
    (∫ ω, sampleProductError μ Z u v T ω i j ^ 2 ∂μ) ≤
      productSamplingConstant bu ru bv rv c r / (T : ℝ) :=
  product_centered_average_of_source μ Z (u i) (v j) (hu i) (hv j) hT hstat hZ
    hbu hru hbv hrv hc hr (htu i) (htv j) hmix

theorem sampleProductError_entry_tail_of_source (hp : 0 < p) (hq : 0 < q) (hT : 0 < T)
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | (p : ℝ) * q * a < matrixEntrySquareSum (sampleProductError μ Z u v T ω)} ≤
      productSamplingConstant bu ru bv rv c r / ((T : ℝ) * a) := by
  have hmoment := sampleProductError_moments_of_source μ Z u v hstat hZ hu hv
    hbu hru hbv hrv hc hr htu htv hmix hT
  exact matrix_entry_square_tail μ _ hp hq hT ha (fun i j => (hmoment i j).1)
    (fun i j => (hmoment i j).2)

end SourceArray

theorem productSamplingConstant_nonneg (bu ru bv rv c r : ℝ) :
    0 ≤ productSamplingConstant bu ru bv rv c r :=
  tsum_nonneg fun k => Mixing.covarianceEnvelope_nonneg _ _ _ k

/-- For any dimension p, the spectral error divided by p vanishes in
probability as T grows. The constant only uses marginal-tail and mixing
parameters. This does not establish the much sharper maximum-entry C.3. -/
theorem sample_second_moment_norm_tail_of_source
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
    (u : Fin p → E → ℝ) (hp : 0 < p) (hT : 0 < T)
    (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
    (hu : ∀ i, Measurable (u i))
    {b r c q ε : ℝ} (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hq : 0 < q) (hε : 0 < ε)
    (htail : ∀ i s (x : ℝ), 0 < x → μ {ω | x < |u i (Z s ω)|} ≤
      ENNReal.ofReal (Real.exp (-(x / b) ^ r)))
    (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
      (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤ Real.exp (-c * (n : ℝ) ^ q)) :
    μ.real {ω | ε * (p : ℝ) <
      ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (sampleProductError μ Z u u T ω)‖} ≤
      productSamplingConstant b r b r c q / ((T : ℝ) * ε ^ 2) := by
  have hmoment := sampleProductError_moments_of_source μ Z u u hstat hZ hu hu
    hb hr hb hr hc hq htail htail hmix hT
  exact matrix_euclidean_norm_scaled_tail μ _ hp hT hε (fun i j => (hmoment i j).1)
    (fun i j => (hmoment i j).2)

end
end PoetFormal
