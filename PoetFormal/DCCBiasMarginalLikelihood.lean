import PoetFormal.DCCBiasCovariance

/-! The marginal Gaussian contrast identifies unit conditional variance
even though the two GARCH coefficients are not separately identified. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators MeasureTheory

namespace PoetFormal.DCC

noncomputable section

/-- Each coordinate's squared observations only use the current amplitude
swap bit. Their time independence survives the dependence of the signs. -/
theorem biasMarginalSquared_independent (i : Fin 2) :
    iIndepFun (fun (t : ℤ) (ω : SeedPath 3) => (biasShockPath t ω i)^2) biasPathLaw := by
  let f (s : CopySeed 3) := (biasAmplitude (s.2.2 2) i)^2
  have h := (IIDSourceProcess.independent biasSeedLaw).comp (fun _ => f)
    (fun _ => measurable_of_countable f)
  unfold biasPathLaw
  convert h using 1
  funext t ω
  exact biasInnovation_square _ _ _ _

theorem biasMarginalSquared_centered_abs (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    |(biasShockPath t ω i)^2-1| = 24/25 := by
  unfold biasShockPath
  rw [biasInnovation_square]
  fin_cases i <;> cases (ω t).2.2 2 <;> norm_num [biasAmplitude]

set_option maxHeartbeats 400000 in
/-- A GARCH(1,1) path remains close to the unit variance whenever the
ARCH weight and the error in intercept plus persistence are small. -/
theorem biasMarginalGarch_path_error_le (ω : SeedPath 3) (i : Fin 2) (H : ℕ → ℝ)
    (intercept α β : ℝ) {B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hB : β ≤ B) (hB₁ : B < 1)
    (hRec : ∀ t : ℕ, H (t+1) = intercept+α*(biasShockPath t ω i)^2+β*H t) (t : ℕ) :
    |H t-1| ≤ |H 0-1|+(|intercept+α+β-1|+α*(24/25))/(1-B) := by
  let C := |intercept+α+β-1|+α*(24/25)
  let D := |H 0-1|+C/(1-B)
  have hDen : 0 < 1-B := sub_pos.mpr hB₁
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (mul_nonneg hα (by norm_num))
  have hSD : C+B*D ≤ D := by
    have h := (div_mul_cancel₀ C hDen.ne')
    change C/(1-B)*(1-B) = C at h
    dsimp only [D]
    nlinarith only [h,mul_nonneg (abs_nonneg (H 0-1)) hDen.le]
  change |H t-1| ≤ D
  induction t with
  | zero => exact le_add_of_nonneg_right (div_nonneg hC hDen.le)
  | succ t ih =>
    have hSplit : H (t+1)-1 = (intercept+α+β-1)+α*((biasShockPath t ω i)^2-1)+β*(H t-1) := by
      rw [hRec]
      ring
    rw [hSplit]
    calc
      _ ≤ |intercept+α+β-1|+|α*((biasShockPath t ω i)^2-1)|+|β*(H t-1)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = C+β*|H t-1| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hα,abs_of_nonneg hβ,biasMarginalSquared_centered_abs]
      _ ≤ C+B*D := add_le_add le_rfl (mul_le_mul hB ih (abs_nonneg _) (hβ.trans hB))
      _ ≤ _ := hSD

/-- A quantitative population separation for bounded variance predictions. -/
theorem unitGaussianVarianceContrast_ge_sq {v M : ℝ} (hv : 0 < v) (hV : v ≤ M) (hM : 1 ≤ M) :
    (v-1)^2 ≤ 4*M^2*(Real.log v+v⁻¹-1) := by
  let r := Real.sqrt v
  let s := Real.sqrt v⁻¹
  have hr : 0 < r := Real.sqrt_pos.2 hv
  have hs : 0 < s := Real.sqrt_pos.2 (inv_pos.2 hv)
  have hrSq : r^2 = v := Real.sq_sqrt hv.le
  have hsSq : s^2 = v⁻¹ := Real.sq_sqrt (inv_pos.2 hv).le
  have hlog : 2*Real.log s = -Real.log v := by
    dsimp only [s]
    rw [Real.log_sqrt (inv_pos.2 hv).le,Real.log_inv]
    ring
  have hGap : (s-1)^2 ≤ Real.log v+v⁻¹-1 := by
    nlinarith only [Real.log_le_sub_one_of_pos hs,hlog,hsSq]
  have ha : (s-1)*(r+v) = 1-v := by
    rw [show s = r⁻¹ from Real.sqrt_inv v,← hrSq]
    field_simp [hr.ne']
    ring
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hMM : M ≤ M^2 := by
    simpa only [mul_one,← sq] using mul_le_mul_of_nonneg_left hM hM₀
  have hrM : r ≤ M := (Real.sqrt_le_sqrt (hV.trans hMM)).trans_eq (Real.sqrt_sq hM₀)
  have hDen : r+v ≤ 2*M := by linarith only [hrM,hV]
  calc
    (v-1)^2 = (r+v)^2*(s-1)^2 := by rw [mul_comm,← mul_pow,ha]; ring
    _ ≤ (2*M)^2*(s-1)^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hDen 2) (sq_nonneg _)
    _ ≤ (2*M)^2*(Real.log v+v⁻¹-1) := mul_le_mul_of_nonneg_left hGap (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Under the constructed residual law, the expected Gaussian likelihood
contrast of any bounded predictable variance controls its mean-square
distance from the true marginal variance. -/
theorem biasMarginalGaussianRisk_controls_sq_error (t : ℤ) (i : Fin 2)
    (H : SeedPath 3 → ℝ) {m M : ℝ} (hm : 0 < m) (hM : 1 ≤ M)
    (hPast : Measurable[seedPast 3 t] H) (hBounds : ∀ ω, m ≤ H ω ∧ H ω ≤ M) :
    (∫ ω, (H ω-1)^2 ∂biasPathLaw) ≤
      4*M^2*((∫ ω, Real.log (H ω) + (biasShockPath t ω i)^2/(H ω) ∂biasPathLaw)-1) := by
  let X : SeedPath 3 → ℝ := fun ω => (H ω)⁻¹
  let Y : SeedPath 3 → ℝ := fun ω => biasShockPath t ω i*biasShockPath t ω i
  let L : SeedPath 3 → ℝ := fun ω => Real.log (H ω)
  have hH : Measurable H := hPast.mono (seedPast_le 3 t) le_rfl
  have hX : Measurable[seedPast 3 t] X := hPast.inv
  have hXm : Measurable X := hX.mono (seedPast_le 3 t) le_rfl
  have hp (ω : SeedPath 3) : 0 < H ω := hm.trans_le (hBounds ω).1
  have hXmagnitude (ω : SeedPath 3) : |X ω| ≤ m⁻¹ := by
    dsimp [X]
    rw [abs_of_pos (inv_pos.2 (hp ω))]
    exact (inv_le_inv₀ (hp ω) hm).2 (hBounds ω).1
  have hYi : Measurable (fun ω => biasShockPath t ω i) := (measurable_pi_apply i).comp (biasShockPath_measurable t)
  have hY : Measurable Y := hYi.mul hYi
  have hYmagnitude (ω : SeedPath 3) : |Y ω| ≤ 2 := by
    have h := biasInnovation_abs_le (copyPath t ω 0) ((ω t).2.2 1) ((ω t).2.2 2) i
    change |biasShockPath t ω i| ≤ 7/5 at h
    change |biasShockPath t ω i*biasShockPath t ω i| ≤ 2
    rw [abs_mul]
    exact (mul_le_mul h h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hXi : Integrable X biasPathLaw := (integrable_const m⁻¹).mono' hXm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hXmagnitude ω)
  have hYi' : Integrable Y biasPathLaw := (integrable_const (2 : ℝ)).mono' hY.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hYmagnitude ω)
  have hXY : Integrable (X*Y) biasPathLaw := (integrable_const (m⁻¹*2)).mono'
    (hXm.mul hY).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hXmagnitude ω) (hYmagnitude ω) (abs_nonneg _) (inv_nonneg.2 hm.le))
  have hExpect : (∫ ω, (X*Y) ω ∂biasPathLaw) = ∫ ω, X ω ∂biasPathLaw := by
    rw [← integral_condExp (seedPast_le 3 t)]
    apply integral_congr_ae
    have h := condExp_mul_of_stronglyMeasurable_left (m := seedPast 3 t) hX.stronglyMeasurable hXY hYi'
    filter_upwards [h,biasShock_diagonal_condSecond t i] with ω hw hy
    change biasPathLaw[X*Y | seedPast 3 t] ω = X ω * biasPathLaw[Y | seedPast 3 t] ω at hw
    change biasPathLaw[Y | seedPast 3 t] ω = 1 at hy
    rw [hw,hy,mul_one]
  have hLog : Integrable L biasPathLaw := (integrable_const (max |Real.log m| |Real.log M|)).mono'
    hH.log.aestronglyMeasurable (Eventually.of_forall fun ω => by
      change ‖Real.log (H ω)‖ ≤ _
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      have hl := Real.log_le_log hm (hBounds ω).1
      have hu := Real.log_le_log (hp ω) (hBounds ω).2
      exact ⟨by linarith only [hl,neg_abs_le (Real.log m),le_max_left |Real.log m| |Real.log M|],
        hu.trans ((le_abs_self _).trans (le_max_right _ _))⟩)
  have hEq : (fun ω => Real.log (H ω)+(biasShockPath t ω i)^2/(H ω)) = L+X*Y := by
    funext ω
    simp only [L,X,Y,Pi.add_apply,Pi.mul_apply,sq,div_eq_mul_inv,mul_comm]
  have hLoss : (∫ ω, Real.log (H ω)+(biasShockPath t ω i)^2/(H ω) ∂biasPathLaw) =
      ∫ ω, (L+X) ω ∂biasPathLaw := by
    rw [hEq]
    change (∫ ω, L ω+(X*Y) ω ∂biasPathLaw) = ∫ ω, L ω+X ω ∂biasPathLaw
    rw [integral_add hLog hXY,hExpect,integral_add hLog hXi]
  let Q : SeedPath 3 → ℝ := fun ω => (H ω-1)^2
  have hQ : Integrable Q biasPathLaw := (integrable_const ((M+1)^2)).mono'
    ((hH.sub_const _).pow_const _).aestronglyMeasurable (Eventually.of_forall fun ω => by
      change |(H ω-1)^2| ≤ _
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (abs_sub _ _).trans (by rw [abs_of_pos (hp ω),abs_one]; linarith only [(hBounds ω).2]))
  have hD : Integrable (fun ω => (L+X) ω-1) biasPathLaw := (hLog.add hXi).sub (integrable_const _)
  have hContrast : (∫ ω, (L+X) ω-1 ∂biasPathLaw) = (∫ ω, (L+X) ω ∂biasPathLaw)-1 := by
    rw [integral_sub (hLog.add hXi) (integrable_const (1 : ℝ))]
    simp
  rw [hLoss,← hContrast,← integral_const_mul]
  exact integral_mono hQ (hD.const_mul _) fun ω => unitGaussianVarianceContrast_ge_sq (hp ω) (hBounds ω).2 hM

set_option maxHeartbeats 600000 in
/-- The risk of two adjacent variance predictions separates ARCH weight
and intercept-plus-persistence error from their population optimal set. -/
theorem biasMarginalGarch_parameter_separation (t : ℤ) (i : Fin 2)
    (old new : SeedPath 3 → ℝ) (intercept α β : ℝ)
    (hOld : Integrable (fun ω => (old ω-1)^2) biasPathLaw)
    (hNew : Integrable (fun ω => (new ω-1)^2) biasPathLaw)
    (hRec : ∀ ω, new ω = intercept+α*(biasShockPath t ω i)^2+β*old ω) :
    (intercept+α+β-1)^2+α^2*(24/25)^2 ≤
      2*(∫ ω, (new ω-1)^2 ∂biasPathLaw)+2*β^2*(∫ ω, (old ω-1)^2 ∂biasPathLaw) := by
  let Y : SeedPath 3 → ℝ := fun ω => (biasShockPath t ω i)^2
  let Z : SeedPath 3 → ℝ := fun ω => Y ω-1
  let d := intercept+α+β-1
  have hZms : Measurable Z := (((measurable_pi_apply i).comp (biasShockPath_measurable t)).pow_const 2).sub_const _
  have hZi : Integrable Z biasPathLaw := (integrable_const (24/25 : ℝ)).mono' hZms.aestronglyMeasurable
    (Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans (biasMarginalSquared_centered_abs t ω i) |>.le)
  have hYi : Integrable Y biasPathLaw := by
    have he : Y = Z + fun _ => 1 := by
      funext ω
      change Y ω = Y ω-1+1
      ring
    rw [he]
    exact hZi.add (integrable_const _)
  have hY : (∫ ω, Y ω ∂biasPathLaw) = 1 := by
    have h := integral_congr_ae (biasShock_diagonal_condSecond t i)
    rw [integral_condExp (seedPast_le 3 t),integral_const] at h
    simpa [Y,sq] using h
  have hMean : (∫ ω, Z ω ∂biasPathLaw) = 0 := by
    change (∫ ω, Y ω-1 ∂biasPathLaw) = 0
    rw [integral_sub hYi (integrable_const (1 : ℝ)),hY]
    simp
  have hSquare (ω : SeedPath 3) : (d+α*Z ω)^2 = d^2+(2*d*α)*Z ω+α^2*(24/25)^2 := by
    have hz : (Z ω)^2 = (24/25 : ℝ)^2 := by
      rw [← sq_abs,show |Z ω| = 24/25 from biasMarginalSquared_centered_abs t ω i]
    calc
      _ = d^2+(2*d*α)*Z ω+α^2*(Z ω)^2 := by ring
      _ = _ := by rw [hz]
  have hInt : Integrable (fun ω => (d+α*Z ω)^2) biasPathLaw := by
    simp_rw [hSquare]
    exact ((integrable_const _).add (hZi.const_mul _)).add (integrable_const _)
  have hExact : (∫ ω, (d+α*Z ω)^2 ∂biasPathLaw) = d^2+α^2*(24/25)^2 := by
    simp_rw [hSquare]
    have hScaled : Integrable (fun ω => (2*d*α)*Z ω) biasPathLaw := hZi.const_mul _
    have hSum : Integrable (fun ω => d^2+(2*d*α)*Z ω) biasPathLaw := (integrable_const _).add hScaled
    rw [integral_add hSum (integrable_const _),integral_add (integrable_const _) hScaled,integral_const_mul,hMean]
    simp
  have hDom (ω : SeedPath 3) : (d+α*Z ω)^2 ≤ 2*(new ω-1)^2+2*β^2*(old ω-1)^2 := by
    have he : d+α*Z ω = (new ω-1)-β*(old ω-1) := by
      rw [hRec]
      dsimp [d,Z,Y]
      ring
    rw [he]
    nlinarith only [sq_nonneg ((new ω-1)+β*(old ω-1))]
  have h := integral_mono hInt ((hNew.const_mul 2).add (hOld.const_mul (2*β^2))) hDom
  change (∫ ω, (d+α*Z ω)^2 ∂biasPathLaw) ≤
    ∫ ω, 2*(new ω-1)^2+2*β^2*(old ω-1)^2 ∂biasPathLaw at h
  rw [hExact,integral_add (hNew.const_mul 2) (hOld.const_mul (2*β^2)),integral_const_mul,integral_const_mul] at h
  exact h

end
end PoetFormal.DCC
