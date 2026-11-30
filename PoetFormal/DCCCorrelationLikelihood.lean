import PoetFormal.DCCBiasFittedObservation

/-! The two-dimensional Gaussian correlation objective. The term depending
only on the standardized observations is omitted from the loss. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def pairGaussianCorrelationLoss (r x y : ℝ) : ℝ :=
  Real.log (1-r^2)+(x^2+y^2-2*r*x*y)/(1-r^2)

theorem pairGaussianCorrelationLoss_eq_matrix (r : ℝ) (z : Fin 2 → ℝ) (hr : 0 < 1-r^2) :
    pairGaussianCorrelationLoss r (z 0) (z 1) =
      Real.log (biasDccTarget r).det + z ⬝ᵥ ((biasDccTarget r)⁻¹ *ᵥ z) := by
  have hdet : (biasDccTarget r).det = 1-r^2 := by
    simp only [biasDccTarget,Matrix.det_fin_two_of]
    ring
  have hu : IsUnit (biasDccTarget r).det := isUnit_iff_ne_zero.mpr (hdet ▸ hr.ne')
  rw [Matrix.nonsing_inv_apply _ hu]
  have hU : (↑hu.unit⁻¹ : ℝ) = (1-r^2)⁻¹ := by
    rw [Units.val_inv_eq_inv_val,IsUnit.unit_spec,hdet]
  rw [hU,hdet]
  unfold pairGaussianCorrelationLoss
  simp only [biasDccTarget,Matrix.adjugate_fin_two_of,Matrix.mulVec,Matrix.smul_apply,smul_eq_mul,
    dotProduct,Fin.sum_univ_two]
  norm_num [div_eq_mul_inv]
  ring

/-- Lower bound for the quadratic form of a two-dimensional raw state. -/
def pairQuadraticFloor (m : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ x y : ℝ, m*(x^2+y^2) ≤ Q 0 0*x^2+2*Q 0 1*x*y+Q 1 1*y^2

theorem pairQuadraticFloor_diagonal {m : ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : pairQuadraticFloor m Q) (i : Fin 2) : m ≤ Q i i := by
  fin_cases i
  · simpa using h 1 0
  · simpa using h 0 1

theorem pairDccCorrelation_entry (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    conditionalCovariance (fun _ => 1) Q 0 1 =
      Q 0 1/(Real.sqrt (Q 0 0)*Real.sqrt (Q 1 1)) := by
  simp only [conditionalCovariance,diagonalScale,Matrix.diagonal_mul,Matrix.mul_diagonal,
    div_eq_mul_inv,mul_inv]
  ring

theorem pairDccCorrelation_det_floor {m M : ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hm : 0 < m) (hQ : pairQuadraticFloor m Q) (hM : Q 1 1 ≤ M) :
    m/M ≤ 1-(conditionalCovariance (fun _ => 1) Q 0 1)^2 := by
  let u := Q 0 0
  let v := Q 1 1
  let z := Q 0 1
  have hu : 0 < u := hm.trans_le (pairQuadraticFloor_diagonal hQ 0)
  have hv : 0 < v := hm.trans_le (pairQuadraticFloor_diagonal hQ 1)
  have hvm : v ≤ M := hM
  have h := hQ (-z/u) 1
  change m*((-z/u)^2+(1 : ℝ)^2) ≤ u*(-z/u)^2+2*z*(-z/u)*1+v*(1 : ℝ)^2 at h
  have hId : u*(-z/u)^2+2*z*(-z/u)*1+v*(1 : ℝ)^2 = v-z^2/u := by
    field_simp [hu.ne']
    ring
  rw [hId] at h
  have hz : m ≤ v-z^2/u := by
    nlinarith only [h,mul_nonneg hm.le (sq_nonneg (-z/u))]
  rw [pairDccCorrelation_entry]
  change m/M ≤ 1-(z/(Real.sqrt u*Real.sqrt v))^2
  rw [div_pow,mul_pow,Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
  refine (div_le_div_of_nonneg_left hm.le hv hvm).trans ?_
  calc
    m/v ≤ (v-z^2/u)/v := div_le_div_of_nonneg_right hz hv.le
    _ = _ := by rw [sub_div,div_self hv.ne',div_div]

theorem rawState_pairQuadraticFloor (d : DCCInputs 2) {κ m : ℝ}
    (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hm : 0 ≤ m)
    (ha : 0 ≤ d.a) (hb : 0 ≤ d.b) (ht : κ ≤ 1-d.a-d.b)
    (hTarget : pairQuadraticFloor m d.target) (hInit : pairQuadraticFloor m d.initial) (t : ℕ) :
    pairQuadraticFloor (κ*m) (rawState d t) := by
  induction t with
  | zero =>
    intro x y
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hm hκ₁) (by positivity)).trans (hInit x y)
  | succ t ih =>
    intro x y
    let w (A : Matrix (Fin 2) (Fin 2) ℝ) := A 0 0*x^2+2*A 0 1*x*y+A 1 1*y^2
    change κ*m*(x^2+y^2) ≤ w (rawState d (t+1))
    have hEq : w (rawState d (t+1)) = (1-d.a-d.b)*w d.target+
        d.a*(d.shock t 0*x+d.shock t 1*y)^2+d.b*w (rawState d t) := by
      simp only [w,rawState,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      ring
    have hT : m*(x^2+y^2) ≤ w d.target := hTarget x y
    have hR : 0 ≤ w (rawState d t) := (by positivity : 0 ≤ κ*m*(x^2+y^2)).trans (ih x y)
    have hU : κ*m*(x^2+y^2) ≤ (1-d.a-d.b)*w d.target := calc
      _ = κ*(m*(x^2+y^2)) := by ring
      _ ≤ (1-d.a-d.b)*(m*(x^2+y^2)) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hT (hκ.trans ht)
    rw [hEq]
    linarith only [hU,mul_nonneg ha (sq_nonneg (d.shock t 0*x+d.shock t 1*y)),mul_nonneg hb hR]

theorem pairQuadraticFloor_of_target_error (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ‖Q-biasDccTarget (425/3208)‖ ≤ 1/8) :
    pairQuadraticFloor (1/2) Q := by
  have h00 := (matrix_entry_abs_le_operator_norm (Q-biasDccTarget (425/3208)) 0 0).trans h
  have h11 := (matrix_entry_abs_le_operator_norm (Q-biasDccTarget (425/3208)) 1 1).trans h
  have h01 := (matrix_entry_abs_le_operator_norm (Q-biasDccTarget (425/3208)) 0 1).trans h
  change |Q 0 0-1| ≤ _ at h00
  change |Q 1 1-1| ≤ _ at h11
  change |Q 0 1-(425/3208 : ℝ)| ≤ _ at h01
  have hZ : |Q 0 1| ≤ 3/8 := by
    rw [← sub_add_cancel (Q 0 1) (425/3208 : ℝ)]
    exact (abs_add_le _ _).trans ((add_le_add h01 le_rfl).trans (by norm_num))
  intro x y
  have hc₁ : 2*Q 0 1*x*y ≥ -(3/8)*(x^2+y^2) := by
    have hProd : |2*x*y| ≤ x^2+y^2 := by
      rw [abs_le]
      constructor
      · nlinarith only [sq_nonneg (x+y)]
      · nlinarith only [sq_nonneg (x-y)]
    have hAbs : |Q 0 1*(2*x*y)| ≤ (3/8)*(x^2+y^2) := by
      rw [abs_mul]
      exact mul_le_mul hZ hProd (abs_nonneg _) (by norm_num)
    have hn := (abs_le.mp hAbs).1
    linarith only [hn]
  have hd₀ : (7/8 : ℝ) ≤ Q 0 0 := by linarith only [(abs_le.mp h00).1]
  have hd₁ : (7/8 : ℝ) ≤ Q 1 1 := by linarith only [(abs_le.mp h11).1]
  linarith only [hc₁,mul_le_mul_of_nonneg_right hd₀ (sq_nonneg x),
    mul_le_mul_of_nonneg_right hd₁ (sq_nonneg y)]

private theorem product_error {a b c d A D : ℝ} (ha : |a| ≤ A) (hd : |d| ≤ D) :
    |a*b-c*d| ≤ A*|b-d|+|a-c| * D := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

private theorem log_error_floor {m s t : ℝ} (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) :
    |Real.log s-Real.log t| ≤ |s-t|/m := by
  have oneSide (u v : ℝ) (hu : m ≤ u) (hv : m ≤ v) : Real.log u-Real.log v ≤ |u-v|/m := by
    have hu' := hm.trans_le hu
    have hv' := hm.trans_le hv
    calc
      _ = Real.log (u/v) := (Real.log_div hu'.ne' hv'.ne').symm
      _ ≤ u/v-1 := Real.log_le_sub_one_of_pos (div_pos hu' hv')
      _ = (u-v)/v := by rw [sub_div,div_self hv'.ne']
      _ ≤ |u-v|/v := div_le_div_of_nonneg_right (le_abs_self _) hv'.le
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hm hv
  rw [abs_le]
  have h := oneSide t s ht hs
  rw [abs_sub_comm t s] at h
  exact ⟨by linarith only [h],oneSide s t hs ht⟩

private def pairGaussianNumerator (r x y : ℝ) : ℝ := x^2+y^2-2*r*x*y

private theorem pairGaussianNumerator_abs_le {r x y : ℝ}
    (hr : |r| ≤ 1) (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    |pairGaussianNumerator r x y| ≤ 64 := by
  have hX := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hY := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hX hY
  have hXY : |2*r*x*y| ≤ 32 := by
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 : ℝ)*1*4*4 := by gcongr
      _ = _ := by norm_num
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ x^2+y^2)]; linarith)

private theorem pairGaussianNumerator_error {r s x y u v : ℝ} (hr : |r| ≤ 1)
    (hx : |x| ≤ 4) (hy : |y| ≤ 4) (hu : |u| ≤ 4) (hv : |v| ≤ 4) :
    |pairGaussianNumerator r x y-pairGaussianNumerator s u v| ≤ 32*(|r-s|+|x-u|+|y-v|) := by
  have hX : |x^2-u^2| ≤ 8*|x-u| := by
    have h := product_error (b := x) (c := u) hx hu
    rw [← pow_two,← pow_two] at h
    linarith only [h]
  have hY : |y^2-v^2| ≤ 8*|y-v| := by
    have h := product_error (b := y) (c := v) hy hv
    rw [← pow_two,← pow_two] at h
    linarith only [h]
  have hUV : |u*v| ≤ 16 := by
    rw [abs_mul]
    exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hP := product_error (b := x*y) (c := s) hr hUV
  have hQ := product_error (b := y) (c := u) hx hv
  have hCross : |2*r*x*y-2*s*u*v| ≤ 32*|r-s|+8*|x-u|+8*|y-v| := by
    rw [show 2*r*x*y-2*s*u*v=2*(r*(x*y)-s*(u*v)) by ring,abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hP,hQ]
  unfold pairGaussianNumerator
  rw [show x^2+y^2-2*r*x*y-(u^2+v^2-2*s*u*v) =
    ((x^2-u^2)+(y^2-v^2))-(2*r*x*y-2*s*u*v) by ring]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by linarith only [hX,hY,hCross,abs_nonneg (x-u),abs_nonneg (y-v)])

/-- Uniform loss perturbation on a region where both correlation determinants
stay above the same strictly positive floor. -/
theorem pairGaussianCorrelationLoss_error {m r s x y u v : ℝ} (hm : 0 < m)
    (hr : m ≤ 1-r^2) (hs : m ≤ 1-s^2) (hx : |x| ≤ 4) (hy : |y| ≤ 4) (hu : |u| ≤ 4) (hv : |v| ≤ 4) :
    |pairGaussianCorrelationLoss r x y-pairGaussianCorrelationLoss s u v| ≤
      (34/m+128/m^2)*(|r-s|+|x-u|+|y-v|) := by
  let d := 1-r^2
  let e := 1-s^2
  let N := pairGaussianNumerator r x y
  let P := pairGaussianNumerator s u v
  let E := |r-s|+|x-u|+|y-v|
  have hd : 0 < d := hm.trans_le hr
  have he : 0 < e := hm.trans_le hs
  have hb (a : ℝ) (h : m ≤ 1-a^2) : |a| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    linarith only [h,hm]
  have hr₁ := hb r hr
  have hs₁ := hb s hs
  have hdet : |d-e| ≤ 2*|r-s| := by
    have h := product_error (b := r) (c := s) hr₁ hs₁
    rw [← pow_two,← pow_two] at h
    dsimp only [d,e]
    rw [show 1-r^2-(1-s^2) = -(r^2-s^2) by ring,abs_neg]
    linarith only [h]
  have hE : |r-s| ≤ E := by dsimp only [E]; linarith only [abs_nonneg (x-u),abs_nonneg (y-v)]
  have hde : 0 < d*e := mul_pos hd he
  have hFloor : m^2 ≤ d*e := by
    rw [pow_two]
    exact mul_le_mul hr hs hm.le hd.le
  have hL : |Real.log d-Real.log e| ≤ 2*E/m :=
    (log_error_floor hm hr hs).trans (div_le_div_of_nonneg_right (hdet.trans (by gcongr)) hm.le)
  have hN : |N-P| ≤ 32*E := pairGaussianNumerator_error hr₁ hx hy hu hv
  have hP : |P| ≤ 64 := pairGaussianNumerator_abs_le hs₁ hu hv
  have hInv : |d⁻¹-e⁻¹| ≤ 2*E/m^2 := by
    rw [show d⁻¹-e⁻¹ = (e-d)/(d*e) by field_simp [hd.ne',he.ne'],abs_div,abs_of_pos hde,abs_sub_comm]
    exact (div_le_div_of_nonneg_right (hdet.trans (by gcongr)) hde.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hFloor)
  have hT : |N/d-P/e| ≤ 32*E/m+128*E/m^2 := by
    rw [show N/d-P/e=(N-P)*d⁻¹+P*(d⁻¹-e⁻¹) by ring]
    have hA : |(N-P)*d⁻¹| ≤ 32*E/m := by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.2 hd.le),← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right hN hd.le).trans (div_le_div_of_nonneg_left (by positivity) hm hr)
    have hB : |P*(d⁻¹-e⁻¹)| ≤ 128*E/m^2 := by
      rw [abs_mul]
      exact (mul_le_mul hP hInv (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (add_le_add hA hB)
  change |Real.log d+N/d-(Real.log e+P/e)| ≤ _
  rw [show Real.log d+N/d-(Real.log e+P/e) = (Real.log d-Real.log e)+(N/d-P/e) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hL hT)).trans_eq (by ring)

end
end PoetFormal.DCC
