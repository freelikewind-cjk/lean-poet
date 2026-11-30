import PoetFormal.DCCAuxQmlBounds

/-! Finite-sample identification of a unit variance without identification of
the intercept and the GARCH persistence separately. -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace PoetFormal.DCC

noncomputable section

def auxQmlDrift (θ : MarginalQmlParam) : ℝ := θ.val.1+θ.val.2.1+θ.val.2.2-1

def auxQmlVarianceMse (θ : MarginalQmlParam) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  auxQmlAverage n (fun k => (marginalQmlVariance θ x k-1)^2)

/-- An exact fit can only have small mean squared variance error when its
centered score is small. Only comparison with the constant unit model is used. -/
theorem auxQmlVarianceMse_le_score (θ : MarginalQmlParam) (x : ℕ → ℝ) {n : ℕ} {R : ℝ}
    (hx : ∀ k < n, |x k| ≤ R) (hFit : marginalQmlLoss θ x n ≤ marginalQmlLoss auxUnitQmlParam x n) :
    auxQmlVarianceMse θ x n ≤ 4*(R^2+2)^2*|auxQmlScore θ x n| := by
  let v := marginalQmlVariance θ x
  let C (k : ℕ) := Real.log (v k)+(v k)⁻¹-1
  let S (k : ℕ) := ((x k)^2-1)*((v k)⁻¹-1)
  let f (k : ℕ) := marginalGaussianLoss (v k) (x k)
  let g (k : ℕ) := marginalGaussianLoss (marginalQmlVariance auxUnitQmlParam x k) (x k)
  have eq : (fun k => f k-g k) = (fun k => C k+S k) := by
    funext k
    dsimp only [f,g,C,S,marginalGaussianLoss]
    rw [auxUnitQmlVariance,Real.log_one,zero_add,div_one,div_eq_mul_inv]
    ring
  have hsum := congrArg (auxQmlAverage n) eq
  rw [auxQmlAverage_sub,auxQmlAverage_add] at hsum
  change auxQmlAverage n f ≤ auxQmlAverage n g at hFit
  have hc : auxQmlAverage n C ≤ |auxQmlScore θ x n| := by
    change auxQmlAverage n C ≤ |auxQmlAverage n S|
    linarith only [hsum,hFit,neg_abs_le (auxQmlAverage n S)]
  have h : auxQmlVarianceMse θ x n ≤ auxQmlAverage n (fun k => (4*(R^2+2)^2)*C k) := by
    apply auxQmlAverage_mono
    intro k hk
    exact unitGaussianVarianceContrast_ge_sq ((by norm_num : (0 : ℝ) < 1/4).trans_le (marginalQmlVariance_floor θ x k))
      (auxQmlVariance_ceiling θ x hx k hk.le) (by linarith only [sq_nonneg R])
  rw [auxQmlAverage_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

theorem auxQmlVarianceMse_transfer {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (θ : MarginalQmlParam) (x y : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hx : ∀ k < n, |x k| ≤ R) (hy : ∀ k < n, |y k| ≤ R) (hxy : ∀ k < n, |x k-y k| ≤ δ) :
    auxQmlVarianceMse θ x n ≤ 2*auxQmlVarianceMse θ y n+2*(R*δ)^2 := by
  let f k := (marginalQmlVariance θ y k-1)^2
  have h : auxQmlVarianceMse θ x n ≤ auxQmlAverage n (fun k => 2*f k+2*(R*δ)^2) := by
    apply auxQmlAverage_mono
    intro k hk
    let u := marginalQmlVariance θ x k
    let v := marginalQmlVariance θ y k
    have hsq : (u-v)^2 ≤ (R*δ)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (auxQmlVariance_input_bound hR hδ θ x y hx hy hxy k hk.le) 2
    change (u-1)^2 ≤ 2*(v-1)^2+2*(R*δ)^2
    nlinarith only [hsq,sq_nonneg ((u-v)-(v-1))]
  rw [auxQmlAverage_add,auxQmlAverage_mul,auxQmlAverage_const hn] at h
  exact h

/-- The shift of the empirical squared prediction errors costs only the
last bounded squared variance error, divided by the sample size. -/
theorem auxQmlVarianceMse_shift (θ : MarginalQmlParam) (x : ℕ → ℝ) {n : ℕ} {R : ℝ}
    (hx : ∀ k < n, |x k| ≤ R) :
    auxQmlAverage n (fun k => (marginalQmlVariance θ x (k+1)-1)^2) ≤
      auxQmlVarianceMse θ x n+(R^2+3)^2/(n : ℝ) := by
  let f k := (marginalQmlVariance θ x k-1)^2
  have hShift : (∑ k ∈ Finset.range n, f (k+1)) = (∑ k ∈ Finset.range n, f k)+f n := by
    have he := (Finset.sum_range_succ' f n).symm.trans (Finset.sum_range_succ f n)
    have h0 : f 0 = 0 := by norm_num [f,marginalQmlVariance]
    simpa only [h0,add_zero] using he
  have hB : |marginalQmlVariance θ x n-1| ≤ R^2+3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/4).trans (marginalQmlVariance_floor θ x n))]
    linarith only [auxQmlVariance_ceiling θ x hx n le_rfl]
  have hF : f n ≤ (R^2+3)^2 := by
    simpa only [f,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hB 2
  change (∑ k ∈ Finset.range n, f (k+1))/(n : ℝ) ≤ (∑ k ∈ Finset.range n, f k)/(n : ℝ)+_
  rw [hShift,add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hF (Nat.cast_nonneg n))

set_option maxHeartbeats 550000 in
/-- Nonvanishing empirical variation of squared innovations separates the
ARCH weight and the intercept-plus-weights drift from their zero values. -/
theorem auxQml_sample_identification (θ : MarginalQmlParam) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {R c : ℝ} (hx : ∀ k < n, |x k| ≤ R) (hSpread : c ≤ auxQmlAverage n (fun k => ((x k)^2-1)^2)) :
    (auxQmlDrift θ)^2+c*θ.val.2.1^2 ≤ 4*auxQmlVarianceMse θ x n+
      2*((R^2+3)^2/(n : ℝ))+2*|auxQmlAverage n (fun k => (x k)^2-1)| := by
  let d := auxQmlDrift θ
  let a := θ.val.2.1
  let b := θ.val.2.2
  let z k := (x k)^2-1
  let v := marginalQmlVariance θ x
  let f k := (v k-1)^2
  have hD : |d| ≤ 1 := by
    dsimp [d,auxQmlDrift]
    rw [abs_le]
    constructor <;> linarith only [θ.property.1.1,θ.property.1.2.1,θ.property.1.2.2,
      θ.property.2.1,θ.property.2.2.1,θ.property.2.2.2]
  have ha : 0 ≤ a := θ.property.1.2.1
  have hab : a ≤ 1 := le_trans θ.property.2.2.1 (by norm_num)
  have hb : 0 ≤ b := θ.property.1.2.2
  have hb1 : b ≤ 1 := le_trans θ.property.2.2.2 (by norm_num)
  have hbSq : b^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hb hb1 2
  have hSq : auxQmlAverage n (fun k => (d+a*z k)^2) ≤
      auxQmlAverage n (fun k => 2*f (k+1)+2*f k) := by
    apply auxQmlAverage_mono
    intro k _
    have he : d+a*z k = (v (k+1)-1)-b*(v k-1) := by
      dsimp only [d,a,b,z,v,auxQmlDrift,marginalQmlVariance]
      ring
    rw [he]
    change ((v (k+1)-1)-b*(v k-1))^2 ≤ 2*(v (k+1)-1)^2+2*(v k-1)^2
    have hh := mul_le_mul_of_nonneg_right hbSq (sq_nonneg (v k-1))
    nlinarith only [sq_nonneg ((v (k+1)-1)+b*(v k-1)),hh]
  have hEq : (fun k => (d+a*z k)^2) = (fun k => (d^2+(2*d*a)*z k)+a^2*(z k)^2) := by
    funext k; ring
  rw [hEq,auxQmlAverage_add,auxQmlAverage_add,auxQmlAverage_const hn,auxQmlAverage_mul,
    auxQmlAverage_mul,auxQmlAverage_add,auxQmlAverage_mul,auxQmlAverage_mul] at hSq
  have hShift := auxQmlVarianceMse_shift θ x hx
  change auxQmlAverage n (fun k => f (k+1)) ≤ auxQmlAverage n f+(R^2+3)^2/(n : ℝ) at hShift
  have hA : |(2*d*a)*auxQmlAverage n z| ≤ 2*|auxQmlAverage n z| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),abs_of_nonneg ha]
    have hd := mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 2)) hab ha (by norm_num)
    exact mul_le_mul_of_nonneg_right (hd.trans_eq (by norm_num)) (abs_nonneg _)
  have hw := mul_le_mul_of_nonneg_left hSpread (sq_nonneg a)
  change a^2*c ≤ a^2*auxQmlAverage n (fun k => (z k)^2) at hw
  change d^2+c*a^2 ≤ 4*auxQmlAverage n f+2*((R^2+3)^2/(n : ℝ))+2*|auxQmlAverage n z|
  nlinarith only [hSq,hShift,hw,hA,neg_abs_le ((2*d*a)*auxQmlAverage n z)]

theorem auxQmlVariance_path_bound (θ : MarginalQmlParam) (y : ℕ → ℝ) {m : ℕ} {R : ℝ}
    (hy : ∀ j < m, |y j| ≤ R) (k : ℕ) (hk : k ≤ m) :
    |marginalQmlVariance θ y k-1| ≤ 2*(|auxQmlDrift θ|+θ.val.2.1*(R^2+1)) := by
  let C := |auxQmlDrift θ|+θ.val.2.1*(R^2+1)
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (mul_nonneg θ.property.1.2.1 (by positivity))
  change _ ≤ 2*C
  induction k with
  | zero => simpa only [marginalQmlVariance,sub_self,abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC
  | succ k ih =>
    let v := marginalQmlVariance θ y k
    have he : marginalQmlVariance θ y (k+1)-1 =
      (auxQmlDrift θ+θ.val.2.1*((y k)^2-1))+θ.val.2.2*(v-1) := by
      dsimp only [marginalQmlVariance,auxQmlDrift,v]; ring
    rw [he]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg θ.property.1.2.1,abs_of_nonneg θ.property.1.2.2]
    have hz := mul_le_mul_of_nonneg_left (auxQmlInnovation_abs (hy k (by omega))) θ.property.1.2.1
    have hh := mul_le_mul θ.property.2.2.2 (ih (by omega)) (abs_nonneg _) (by norm_num)
    change θ.val.2.2*|v-1| ≤ _ at hh
    dsimp only [C] at *
    linarith only [hz,hh]

theorem auxQmlVariance_path_sq (θ : MarginalQmlParam) (y : ℕ → ℝ) {m : ℕ} {R c : ℝ}
    (hc : 0 < c) (hy : ∀ j < m, |y j| ≤ R) (k : ℕ) (hk : k ≤ m) :
    (marginalQmlVariance θ y k-1)^2 ≤
      (8*(1+(R^2+1)^2/c))*((auxQmlDrift θ)^2+c*θ.val.2.1^2) := by
  let a := θ.val.2.1
  let d := auxQmlDrift θ
  let Z := R^2+1
  have hh := pow_le_pow_left₀ (abs_nonneg _) (auxQmlVariance_path_bound θ y hy k hk) 2
  rw [sq_abs] at hh
  have he : (1+Z^2/c)*(d^2+c*a^2) = d^2+(a*Z)^2+((Z^2/c)*d^2+c*a^2) := by
    field_simp [hc.ne']; ring
  change _ ≤ (8*(1+Z^2/c))*(d^2+c*a^2)
  rw [mul_assoc,he]
  have hr : 0 ≤ (Z^2/c)*d^2+c*a^2 := by positivity
  change _ ≤ (2*(|d|+a*Z))^2 at hh
  nlinarith only [hh,sq_nonneg (|d|-a*Z),sq_abs d,hr]

/-- A bound on all drivers gives a deterministic modulus, uniform across
the fitted parameter, for every bounded continuation after the fitting date. -/
theorem auxQmlVariance_fit_modulus {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (x y : ℕ → ℝ) (θ : MarginalQmlParam) (δ : ℝ),
      0 < n → 0 ≤ δ → δ ≤ 1 → 1/(n : ℝ) ≤ δ →
      (∀ k < n, |x k| ≤ R) → (∀ k < n, |y k| ≤ R) → (∀ k < m, |y k| ≤ R) →
      (∀ k < n, |x k-y k| ≤ δ) →
      |auxQmlAverage n (fun k => (x k)^2-1)| ≤ δ →
      c ≤ auxQmlAverage n (fun k => ((x k)^2-1)^2) →
      |auxQmlScore θ x n| ≤ δ →
      marginalQmlLoss θ y n ≤ marginalQmlLoss auxUnitQmlParam y n →
      ∀ k ≤ m, (marginalQmlVariance θ y k-1)^2 ≤ C*δ := by
  let L := 8*R+16*(R^2+1)*R
  let P := 4*(R^2+2)^2
  let G := 8*(1+(R^2+1)^2/c)
  let H := 4*(2*P*(1+L)+2*R^2)+2*(R^2+3)^2+2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  refine ⟨G*H,mul_pos hG hH,?_⟩
  intro n m x y θ δ hn hδ hδ' hn' hx hy hym hxy hMean hSpread hScore hFit k hk
  have hS : |auxQmlScore θ y n| ≤ (1+L)*δ := by
    have hE := auxQmlScore_input_bound hR hδ θ x y hn hx hy hxy
    rw [abs_sub_comm] at hE
    have hh := abs_add_le (auxQmlScore θ y n-auxQmlScore θ x n) (auxQmlScore θ x n)
    rw [sub_add_cancel] at hh
    change _ ≤ L*δ at hE
    nlinarith only [hE,hScore,hh]
  have hY : auxQmlVarianceMse θ y n ≤ P*((1+L)*δ) :=
    (auxQmlVarianceMse_le_score θ y hy hFit).trans (mul_le_mul_of_nonneg_left hS hP)
  have hX := auxQmlVarianceMse_transfer hR hδ θ x y hn hx hy hxy
  have hSmall : R^2*(δ*δ) ≤ R^2*δ :=
    mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ')]) (sq_nonneg _)
  have hN : (R^2+3)^2/(n : ℝ) ≤ (R^2+3)^2*δ := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hn' (sq_nonneg (R^2+3))
  have hId := auxQml_sample_identification θ x hn hx hSpread
  have hParam : (auxQmlDrift θ)^2+c*θ.val.2.1^2 ≤ H*δ := by
    dsimp only [H]
    nlinarith only [hId,hX,hY,hSmall,hN,hMean]
  exact (auxQmlVariance_path_sq θ y hc hym k hk).trans
    ((mul_le_mul_of_nonneg_left hParam hG.le).trans_eq (by ring))

end
end PoetFormal.DCC
