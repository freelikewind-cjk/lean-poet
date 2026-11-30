import PoetFormal.DCCBiasSampleGarch

/-! Bounds for the initialized GARCH criterion on arbitrary bounded samples. -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace PoetFormal.DCC

noncomputable section

def auxQmlAverage (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, f k)/(n : ℝ)

theorem auxQmlAverage_mono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ k < n, f k ≤ g k) :
    auxQmlAverage n f ≤ auxQmlAverage n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun k hk => h k (Finset.mem_range.mp hk))
    (Nat.cast_nonneg n)

theorem auxQmlAverage_add (n : ℕ) (f g : ℕ → ℝ) :
    auxQmlAverage n (fun k => f k+g k) = auxQmlAverage n f+auxQmlAverage n g := by
  simp [auxQmlAverage,Finset.sum_add_distrib,add_div]

theorem auxQmlAverage_sub (n : ℕ) (f g : ℕ → ℝ) :
    auxQmlAverage n (fun k => f k-g k) = auxQmlAverage n f-auxQmlAverage n g := by
  simp [auxQmlAverage,Finset.sum_sub_distrib,sub_div]

theorem auxQmlAverage_mul (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    auxQmlAverage n (fun k => a*f k) = a*auxQmlAverage n f := by
  simp [auxQmlAverage,← Finset.mul_sum,mul_div_assoc]

theorem auxQmlAverage_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    auxQmlAverage n (fun _ => c) = c := by
  simp [auxQmlAverage,Nat.ne_of_gt hn,mul_div_cancel_left₀]

theorem auxQmlAverage_abs_le {n : ℕ} (hn : 0 < n) {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ k < n, |f k| ≤ c) : |auxQmlAverage n f| ≤ c := by
  rw [abs_le]
  exact ⟨(auxQmlAverage_const hn (-c)) ▸ auxQmlAverage_mono (fun k hk => (abs_le.mp (hf k hk)).1),
    (auxQmlAverage_const hn c) ▸ auxQmlAverage_mono (fun k hk => (abs_le.mp (hf k hk)).2)⟩

/-- The unit-variance competitor belongs to the fitting box. -/
def auxUnitQmlParam : MarginalQmlParam := ⟨(3/4,0,1/4), by
  change ((1/4 : ℝ) ≤ 3/4 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1/4) ∧
    ((3/4 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1/4 ∧ (1/4 : ℝ) ≤ 1/2)
  norm_num⟩

theorem auxUnitQmlParam_persistence :
    0 < auxUnitQmlParam.val.2.1+auxUnitQmlParam.val.2.2 ∧
    auxUnitQmlParam.val.2.1+auxUnitQmlParam.val.2.2 < 1 := by norm_num [auxUnitQmlParam]

theorem auxUnitQmlVariance (x : ℕ → ℝ) (k : ℕ) :
    marginalQmlVariance auxUnitQmlParam x k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [marginalQmlVariance,ih]
    norm_num [auxUnitQmlParam]

theorem auxQmlVariance_ceiling {R : ℝ} (θ : MarginalQmlParam) (x : ℕ → ℝ) {m : ℕ}
    (hx : ∀ k < m, |x k| ≤ R) (k : ℕ) (hk : k ≤ m) :
    marginalQmlVariance θ x k ≤ R^2+2 := by
  induction k with
  | zero =>
    change (1 : ℝ) ≤ R^2+2
    linarith only [sq_nonneg R]
  | succ k ih =>
    have hs : (x k)^2 ≤ R^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x k)) (hx k (by omega)) 2
    have ha := mul_le_mul θ.property.2.2.1 hs (sq_nonneg _) (by norm_num)
    have hv₀ := (by norm_num : (0 : ℝ) ≤ 1/4).trans (marginalQmlVariance_floor θ x k)
    have hb := mul_le_mul θ.property.2.2.2 (ih (by omega)) hv₀ (by norm_num)
    rw [marginalQmlVariance]
    nlinarith only [θ.property.2.1,ha,hb,sq_nonneg R]

theorem auxQmlInnovation_abs {x R : ℝ} (h : |x| ≤ R) : |x^2-1| ≤ R^2+1 := by
  have h' : x^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _),abs_one]; linarith only [h'])

theorem auxQml_inv_diff {u v : ℝ} (hu : (1/4 : ℝ) ≤ u) (hv : (1/4 : ℝ) ≤ v) :
    |u⁻¹-v⁻¹| ≤ 16*|u-v| := by
  have pu : 0 < u := (by norm_num : (0 : ℝ) < 1/4).trans_le hu
  have pv : 0 < v := (by norm_num : (0 : ℝ) < 1/4).trans_le hv
  have huv : (1/16 : ℝ) ≤ u*v := (by norm_num : (1/16 : ℝ) = (1/4)*(1/4)) ▸
    mul_le_mul hu hv (by norm_num) pu.le
  rw [show u⁻¹-v⁻¹ = (v-u)/(u*v) by field_simp,abs_div,abs_of_pos (mul_pos pu pv),
    abs_sub_comm v u]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num : (0 : ℝ) < 1/16) huv).trans_eq (by ring)

theorem auxQml_inverseWeight_abs (θ : MarginalQmlParam) (x : ℕ → ℝ) (k : ℕ) :
    |(marginalQmlVariance θ x k)⁻¹-1| ≤ 4 := by
  let v := marginalQmlVariance θ x k
  have hv : (1/4 : ℝ) ≤ v := marginalQmlVariance_floor θ x k
  have hv' : 0 < v := (by norm_num : (0 : ℝ) < 1/4).trans_le hv
  have hi : v⁻¹ ≤ 4 := ((inv_le_inv₀ hv' (by norm_num : (0 : ℝ) < 1/4)).2 hv).trans_eq (by norm_num)
  exact abs_le.mpr ⟨by linarith only [inv_pos.2 hv'],by linarith only [hi]⟩

theorem auxQml_paramDist (θ ψ : MarginalQmlParam) :
    |θ.val.1-ψ.val.1| ≤ dist θ ψ ∧ |θ.val.2.1-ψ.val.2.1| ≤ dist θ ψ ∧
      |θ.val.2.2-ψ.val.2.2| ≤ dist θ ψ := by
  change _ ≤ dist θ.val ψ.val ∧ _ ≤ dist θ.val ψ.val ∧ _ ≤ dist θ.val ψ.val
  simp only [Prod.dist_eq,Real.dist_eq]
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

set_option maxHeartbeats 400000 in
theorem auxQmlVariance_parameter_bound {R : ℝ} (θ ψ : MarginalQmlParam) (x : ℕ → ℝ)
    {m : ℕ} (hx : ∀ k < m, |x k| ≤ R) (k : ℕ) (hk : k ≤ m) :
    |marginalQmlVariance θ x k-marginalQmlVariance ψ x k| ≤ (6+4*R^2)*dist θ ψ := by
  obtain ⟨hω,ha,hb⟩ := auxQml_paramDist θ ψ
  let U := marginalQmlVariance θ x
  let V := marginalQmlVariance ψ x
  change |U k-V k| ≤ _
  induction k with
  | zero =>
    change |(1 : ℝ)-1| ≤ _
    rw [sub_self,abs_zero]
    positivity
  | succ k ih =>
    have hv₀ : 0 ≤ V k := (by norm_num : (0 : ℝ) ≤ 1/4).trans (marginalQmlVariance_floor ψ x k)
    have hs : (x k)^2 ≤ R^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x k)) (hx k (by omega)) 2
    have he : U (k+1)-V (k+1) = ((θ.val.1-ψ.val.1)+(θ.val.2.1-ψ.val.2.1)*(x k)^2)+
      ((θ.val.2.2-ψ.val.2.2)*V k+θ.val.2.2*(U k-V k)) := by
      dsimp only [U,V,marginalQmlVariance]
      ring
    rw [he]
    calc
      _ ≤ (|θ.val.1-ψ.val.1| + |θ.val.2.1-ψ.val.2.1| * (x k)^2)+
          (|θ.val.2.2-ψ.val.2.2| * V k+θ.val.2.2 * |U k-V k|) := by
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)) |>.trans_eq ?_
        simp only [abs_mul,abs_of_nonneg (sq_nonneg (x k)),abs_of_nonneg hv₀,
          abs_of_nonneg θ.property.1.2.2]
      _ ≤ (dist θ ψ+dist θ ψ*R^2)+(dist θ ψ*(R^2+2)+(1/2)*((6+4*R^2)*dist θ ψ)) := by
        exact add_le_add (add_le_add hω (mul_le_mul ha hs (sq_nonneg _) dist_nonneg))
          (add_le_add (mul_le_mul hb (auxQmlVariance_ceiling ψ x hx k (by omega)) hv₀ dist_nonneg)
            (mul_le_mul θ.property.2.2.2 (ih (by omega)) (abs_nonneg _) (by norm_num)))
      _ = _ := by ring

/-- The score is centered using the constant unit-variance competitor. -/
def auxQmlScore (θ : MarginalQmlParam) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  auxQmlAverage n (fun k => ((x k)^2-1)*((marginalQmlVariance θ x k)⁻¹-1))

theorem auxQmlScore_parameter_bound {R : ℝ} (θ ψ : MarginalQmlParam) (x : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (hx : ∀ k < n, |x k| ≤ R) :
    |auxQmlScore θ x n-auxQmlScore ψ x n| ≤ ((R^2+1)*16*(6+4*R^2))*dist θ ψ := by
  unfold auxQmlScore
  rw [← auxQmlAverage_sub]
  apply auxQmlAverage_abs_le hn
  intro k hk
  let u := marginalQmlVariance θ x k
  let v := marginalQmlVariance ψ x k
  change |((x k)^2-1)*(u⁻¹-1)-((x k)^2-1)*(v⁻¹-1)| ≤ _
  rw [show ((x k)^2-1)*(u⁻¹-1)-((x k)^2-1)*(v⁻¹-1) = ((x k)^2-1)*(u⁻¹-v⁻¹) by ring,abs_mul]
  have h := (auxQml_inv_diff (marginalQmlVariance_floor θ x k) (marginalQmlVariance_floor ψ x k)).trans
    (mul_le_mul_of_nonneg_left (auxQmlVariance_parameter_bound θ ψ x hx k hk.le) (by norm_num))
  exact (mul_le_mul (auxQmlInnovation_abs (hx k hk)) h (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem auxQml_sq_diff {x y R δ : ℝ}
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hxy : |x-y| ≤ δ) : |x^2-y^2| ≤ 2*R*δ := by
  rw [show x^2-y^2 = (x+y)*(x-y) by ring,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith only [hx,hy])) hxy
    (abs_nonneg _) (by linarith only [(abs_nonneg x).trans hx])

theorem auxQmlVariance_input_bound {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (θ : MarginalQmlParam) (x y : ℕ → ℝ) {m : ℕ}
    (hx : ∀ k < m, |x k| ≤ R) (hy : ∀ k < m, |y k| ≤ R)
    (hxy : ∀ k < m, |x k-y k| ≤ δ) (k : ℕ) (hk : k ≤ m) :
    |marginalQmlVariance θ x k-marginalQmlVariance θ y k| ≤ R*δ := by
  induction k with
  | zero => simpa only [marginalQmlVariance,sub_self,abs_zero] using mul_nonneg hR hδ
  | succ k ih =>
    let u := marginalQmlVariance θ x k
    let v := marginalQmlVariance θ y k
    change |(θ.val.1+θ.val.2.1*(x k)^2+θ.val.2.2*u)-
      (θ.val.1+θ.val.2.1*(y k)^2+θ.val.2.2*v)| ≤ _
    rw [show (θ.val.1+θ.val.2.1*(x k)^2+θ.val.2.2*u)-
      (θ.val.1+θ.val.2.1*(y k)^2+θ.val.2.2*v) =
      θ.val.2.1*((x k)^2-(y k)^2)+θ.val.2.2*(u-v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg θ.property.1.2.1,abs_of_nonneg θ.property.1.2.2]
    have hk' : k < m := by omega
    have hf := mul_le_mul θ.property.2.2.1 (auxQml_sq_diff (hx k hk') (hy k hk') (hxy k hk'))
      (abs_nonneg _) (by norm_num)
    have hg := mul_le_mul θ.property.2.2.2 (ih (by omega)) (abs_nonneg _) (by norm_num)
    change θ.val.2.2*|u-v| ≤ _ at hg
    linarith only [hf,hg]

theorem auxQmlScore_input_bound {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (θ : MarginalQmlParam) (x y : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hx : ∀ k < n, |x k| ≤ R) (hy : ∀ k < n, |y k| ≤ R)
    (hxy : ∀ k < n, |x k-y k| ≤ δ) :
    |auxQmlScore θ x n-auxQmlScore θ y n| ≤ (8*R+16*(R^2+1)*R)*δ := by
  unfold auxQmlScore
  rw [← auxQmlAverage_sub]
  apply auxQmlAverage_abs_le hn
  intro k hk
  let u := (marginalQmlVariance θ x k)⁻¹-1
  let v := (marginalQmlVariance θ y k)⁻¹-1
  change |((x k)^2-1)*u-((y k)^2-1)*v| ≤ _
  rw [show ((x k)^2-1)*u-((y k)^2-1)*v =
    ((x k)^2-(y k)^2)*u+((y k)^2-1)*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hu := mul_le_mul (auxQml_sq_diff (hx k hk) (hy k hk) (hxy k hk))
    (auxQml_inverseWeight_abs θ x k) (abs_nonneg _) (by positivity)
  have hi := (auxQml_inv_diff (marginalQmlVariance_floor θ x k) (marginalQmlVariance_floor θ y k)).trans
    (mul_le_mul_of_nonneg_left (auxQmlVariance_input_bound hR hδ θ x y hx hy hxy k hk.le) (by norm_num))
  have hv : |u-v| ≤ 16*(R*δ) := by simpa only [u,v,sub_sub_sub_cancel_right] using hi
  have hh := mul_le_mul (auxQmlInnovation_abs (hy k hk)) hv (abs_nonneg _) (by positivity)
  change |(x k)^2-(y k)^2| * |u| ≤ _ at hu
  nlinarith only [hu,hh]

end
end PoetFormal.DCC
