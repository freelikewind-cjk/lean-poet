import PoetFormal.DCCBiasIdentifiableGarch
import PoetFormal.MeasurableCompactMinimizer

/-! The sample Gaussian GARCH fit on the varying residual model. The
presample variance is one, and observation k updates variance k+1. -/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace PoetFormal.DCC

noncomputable section

abbrev MarginalQmlParam :=
  Set.Icc ((1/4 : ℝ),(0 : ℝ),(0 : ℝ)) ((1 : ℝ),(1/4 : ℝ),(1/2 : ℝ))

def trueMarginalQmlParam : MarginalQmlParam := ⟨(1/2,1/8,1/4), by
  change ((1/4 : ℝ) ≤ 1/2 ∧ (0 : ℝ) ≤ 1/8 ∧ (0 : ℝ) ≤ 1/4) ∧
    ((1/2 : ℝ) ≤ 1 ∧ (1/8 : ℝ) ≤ 1/4 ∧ (1/4 : ℝ) ≤ 1/2)
  norm_num⟩

instance : CompactSpace MarginalQmlParam := isCompact_iff_compactSpace.mp isCompact_Icc
instance : Nonempty MarginalQmlParam := ⟨trueMarginalQmlParam⟩

private theorem bounds (θ : MarginalQmlParam) :
    (1/4 : ℝ) ≤ θ.val.1 ∧ θ.val.1 ≤ 1 ∧ 0 ≤ θ.val.2.1 ∧ θ.val.2.1 ≤ 1/4 ∧
    0 ≤ θ.val.2.2 ∧ θ.val.2.2 ≤ 1/2 :=
  ⟨θ.property.1.1,θ.property.2.1,θ.property.1.2.1,θ.property.2.2.1,θ.property.1.2.2,θ.property.2.2.2⟩

def marginalQmlVariance (θ : MarginalQmlParam) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => θ.val.1+θ.val.2.1*(x k)^2+θ.val.2.2*marginalQmlVariance θ x k

def marginalGaussianLoss (v x : ℝ) : ℝ := Real.log v+x^2/v

def marginalQmlLoss (θ : MarginalQmlParam) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, marginalGaussianLoss (marginalQmlVariance θ x k) (x k))/(n : ℝ)

theorem marginalQmlVariance_floor (θ : MarginalQmlParam) (x : ℕ → ℝ) (k : ℕ) :
    (1/4 : ℝ) ≤ marginalQmlVariance θ x k := by
  obtain ⟨hω,_,ha,_,hb,_⟩ := bounds θ
  induction k with
  | zero => norm_num [marginalQmlVariance]
  | succ k hk =>
    rw [marginalQmlVariance]
    linarith only [hω,mul_nonneg ha (sq_nonneg (x k)),
      mul_nonneg hb ((by norm_num : (0 : ℝ) ≤ 1/4).trans hk)]

theorem marginalQmlVariance_continuous (x : ℕ → ℝ) (k : ℕ) :
    Continuous (fun θ : MarginalQmlParam => marginalQmlVariance θ x k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hv : Continuous (Subtype.val : MarginalQmlParam → ℝ × ℝ × ℝ) := continuous_subtype_val
    exact (hv.fst.add (hv.snd.fst.mul continuous_const)).add (hv.snd.snd.mul ih)

theorem marginalQmlLoss_continuous (x : ℕ → ℝ) (n : ℕ) :
    Continuous (fun θ : MarginalQmlParam => marginalQmlLoss θ x n) := by
  unfold marginalQmlLoss
  apply Continuous.div_const
  apply continuous_finsetSum
  intro k _
  have h : ∀ θ : MarginalQmlParam, marginalQmlVariance θ x k ≠ 0 := fun θ =>
    ((by norm_num : (0 : ℝ) < 1/4).trans_le (marginalQmlVariance_floor θ x k)).ne'
  exact ((marginalQmlVariance_continuous x k).log h).add
    (continuous_const.div (marginalQmlVariance_continuous x k) h)

theorem marginalQmlVariance_depends_on_prefix (θ : MarginalQmlParam) {x y : ℕ → ℝ} (n : ℕ)
    (h : ∀ k < n, x k = y k) (k : ℕ) (hk : k ≤ n) : marginalQmlVariance θ x k = marginalQmlVariance θ y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [marginalQmlVariance,marginalQmlVariance,ih (by omega),h k (by omega)]

theorem marginalQmlLoss_depends_on_sample (θ : MarginalQmlParam) {x y : ℕ → ℝ} (n : ℕ)
    (h : ∀ k < n, x k = y k) : marginalQmlLoss θ x n = marginalQmlLoss θ y n := by
  unfold marginalQmlLoss
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [marginalQmlVariance_depends_on_prefix θ n h k hk'.le,h k hk']

private def samplePath {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then x ⟨k,h⟩ else 0

private theorem samplePath_measurable (n k : ℕ) : Measurable (fun x : Fin n → ℝ => samplePath x k) := by
  by_cases hk : k < n
  · simpa only [samplePath,dite_eq_left hk] using (measurable_pi_apply (⟨k,hk⟩ : Fin n))
  · simpa only [samplePath,dite_eq_right hk] using (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))

theorem marginalQmlLoss_measurable (θ : MarginalQmlParam) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => marginalQmlLoss θ (samplePath x) n) := by
  have hv (k : ℕ) : Measurable (fun x : Fin n → ℝ => marginalQmlVariance θ (samplePath x) k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact (measurable_const.add (measurable_const.mul ((samplePath_measurable n k).pow_const 2))).add
        (measurable_const.mul ih)
  unfold marginalQmlLoss
  apply Measurable.div_const
  exact Finset.measurable_fun_sum _ fun k _ => (hv k).log.add (((samplePath_measurable n k).pow_const 2).div (hv k))

/-- A measurable exact Gaussian QMLE exists as a function of the finite
sample alone. Its normal recursion uses the fixed unit initial variance. -/
theorem exists_marginalQmlEstimator (n : ℕ) :
    ∃ estimate : (Fin n → ℝ) → MarginalQmlParam, Measurable estimate ∧
      ∀ (x : ℕ → ℝ) (θ : MarginalQmlParam),
        marginalQmlLoss (estimate (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n := by
  obtain ⟨e,he,h⟩ := exists_measurable_compactMinimizer
    (fun (x : Fin n → ℝ) θ => marginalQmlLoss θ (samplePath x) n)
    (fun x => marginalQmlLoss_continuous (samplePath x) n) (fun θ => marginalQmlLoss_measurable θ n)
  refine ⟨e,he,fun x θ => ?_⟩
  let z (k : ℕ) := samplePath (fun j : Fin n => x j.val) k
  have hz : ∀ k < n, z k = x k := fun k hk => dite_eq_left hk
  have hh := h (fun k => x k.val) θ
  change marginalQmlLoss (e (fun k => x k.val)) z n ≤ marginalQmlLoss θ z n at hh
  rwa [marginalQmlLoss_depends_on_sample _ n hz,marginalQmlLoss_depends_on_sample _ n hz] at hh

private def marginalQmlStationaryTerm (θ : MarginalQmlParam) (x : ℤ → ℝ) (t : ℤ) (k : ℕ) : ℝ :=
  θ.val.2.2^k*(θ.val.1+θ.val.2.1*(x (t-1-(k : ℤ)))^2)

def marginalQmlStationaryVariance (θ : MarginalQmlParam) (x : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑' k : ℕ, marginalQmlStationaryTerm θ x t k

private theorem marginalQmlStationaryTerm_bounds (θ : MarginalQmlParam) (x : ℤ → ℝ)
    (hx : ∀ t, (x t)^2 ≤ 2) (t : ℤ) (k : ℕ) :
    0 ≤ marginalQmlStationaryTerm θ x t k ∧ marginalQmlStationaryTerm θ x t k ≤ 2*(1/2 : ℝ)^k := by
  obtain ⟨hω,hω',ha,ha',hb,hb'⟩ := bounds θ
  unfold marginalQmlStationaryTerm
  have hω₀ := (by norm_num : (0 : ℝ) ≤ 1/4).trans hω
  have hs := sq_nonneg (x (t-1-(k : ℤ)))
  have hu := mul_le_mul ha' (hx (t-1-(k : ℤ))) hs (by norm_num)
  refine ⟨mul_nonneg (pow_nonneg hb _) (add_nonneg hω₀ (mul_nonneg ha hs)),?_⟩
  exact (mul_le_mul (pow_le_pow_left₀ hb hb' _) (by linarith only [hω',hu])
    (add_nonneg hω₀ (mul_nonneg ha hs)) (by positivity)).trans_eq (mul_comm _ _)

private theorem marginalQmlStationaryTerm_summable (θ : MarginalQmlParam) (x : ℤ → ℝ)
    (hx : ∀ t, (x t)^2 ≤ 2) (t : ℤ) : Summable (marginalQmlStationaryTerm θ x t) :=
  Summable.of_nonneg_of_le (fun k => (marginalQmlStationaryTerm_bounds θ x hx t k).1)
    (fun k => (marginalQmlStationaryTerm_bounds θ x hx t k).2) (summable_geometric_two.mul_left _)

theorem marginalQmlStationaryVariance_bounds (θ : MarginalQmlParam) (x : ℤ → ℝ)
    (hx : ∀ t, (x t)^2 ≤ 2) (t : ℤ) :
    (1/4 : ℝ) ≤ marginalQmlStationaryVariance θ x t ∧ marginalQmlStationaryVariance θ x t ≤ 4 := by
  obtain ⟨hω,_,ha,_,_,_⟩ := bounds θ
  have hs := marginalQmlStationaryTerm_summable θ x hx t
  unfold marginalQmlStationaryVariance
  constructor
  · rw [hs.tsum_eq_zero_add]
    have hn : 0 ≤ ∑' k : ℕ, marginalQmlStationaryTerm θ x t (k+1) :=
      tsum_nonneg (fun k => (marginalQmlStationaryTerm_bounds θ x hx t (k+1)).1)
    rw [show marginalQmlStationaryTerm θ x t 0 = θ.val.1+θ.val.2.1*(x (t-1))^2 by
      simp [marginalQmlStationaryTerm]]
    linarith only [hω,hn,mul_nonneg ha (sq_nonneg (x (t-1)))]
  · refine (hs.tsum_le_tsum (fun k => (marginalQmlStationaryTerm_bounds θ x hx t k).2)
      (summable_geometric_two.mul_left _)).trans_eq ?_
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
    norm_num

theorem marginalQmlStationaryVariance_recursion (θ : MarginalQmlParam) (x : ℤ → ℝ)
    (hx : ∀ t, (x t)^2 ≤ 2) (t : ℤ) :
    marginalQmlStationaryVariance θ x t = θ.val.1+θ.val.2.1*(x (t-1))^2+
      θ.val.2.2*marginalQmlStationaryVariance θ x (t-1) := by
  have h (k : ℕ) : marginalQmlStationaryTerm θ x t (k+1) = θ.val.2.2*marginalQmlStationaryTerm θ x (t-1) k := by
    unfold marginalQmlStationaryTerm
    rw [Nat.cast_succ,show t-1-((k : ℤ)+1)=t-1-1-(k : ℤ) by omega,pow_succ]
    ring
  unfold marginalQmlStationaryVariance
  nth_rw 1 [(marginalQmlStationaryTerm_summable θ x hx t).tsum_eq_zero_add]
  simp only [h,tsum_mul_left]
  simp only [marginalQmlStationaryTerm,pow_zero,one_mul,Nat.cast_zero,sub_zero]

theorem marginalQmlStationaryVariance_unique (θ : MarginalQmlParam) (x v : ℤ → ℝ)
    (hx : ∀ t, (x t)^2 ≤ 2) (hv : ∀ t, (1/4 : ℝ) ≤ v t ∧ v t ≤ 4)
    (hRec : ∀ t, v t = θ.val.1+θ.val.2.1*(x (t-1))^2+θ.val.2.2*v (t-1)) (t : ℤ) :
    marginalQmlStationaryVariance θ x t = v t := by
  let H s := marginalQmlStationaryVariance θ x s
  obtain ⟨_,_,_,_,hb,hb'⟩ := bounds θ
  have h (k : ℕ) (s : ℤ) : |H s-v s| ≤ 4*(1/2 : ℝ)^k := by
    induction k generalizing s with
    | zero =>
      simp only [pow_zero,mul_one]
      rw [abs_le]
      have hh := marginalQmlStationaryVariance_bounds θ x hx s
      change (1/4 : ℝ) ≤ H s ∧ H s ≤ 4 at hh
      constructor <;> linarith only [(hv s).1,(hv s).2,hh.1,hh.2]
    | succ k ih =>
      have he : H s-v s = θ.val.2.2*(H (s-1)-v (s-1)) := by
        have h₁ := marginalQmlStationaryVariance_recursion θ x hx s
        change H s = _ at h₁
        change H s = θ.val.1+θ.val.2.1*(x (s-1))^2+θ.val.2.2*H (s-1) at h₁
        calc
          _ = (θ.val.1+θ.val.2.1*(x (s-1))^2+θ.val.2.2*H (s-1))-
              (θ.val.1+θ.val.2.1*(x (s-1))^2+θ.val.2.2*v (s-1)) := by rw [← h₁,← hRec s]
          _ = _ := by ring
      rw [he,abs_mul,abs_of_nonneg hb,pow_succ]
      exact (mul_le_mul hb' (ih (s-1)) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hl : Tendsto (fun k : ℕ => 4*(1/2 : ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  have hh := abs_le.mp (ge_of_tendsto hl (Eventually.of_forall fun k => h k t))
  change H t = v t
  linarith only [hh.1,hh.2]

theorem marginalQmlVariance_ceiling (θ : MarginalQmlParam) (x : ℕ → ℝ)
    (hx : ∀ k, (x k)^2 ≤ 2) (k : ℕ) : marginalQmlVariance θ x k ≤ 4 := by
  obtain ⟨_,hω,ha,ha',hb,hb'⟩ := bounds θ
  induction k with
  | zero => norm_num [marginalQmlVariance]
  | succ k hk =>
    rw [marginalQmlVariance]
    have hα := mul_le_mul ha' (hx k) (sq_nonneg _) (by norm_num)
    have hβ := mul_le_mul hb' hk ((by norm_num : (0 : ℝ) ≤ 1/4).trans
      (marginalQmlVariance_floor θ x k)) (by norm_num)
    linarith only [hω,hα,hβ]

theorem marginalQmlVariance_initialization_error (θ : MarginalQmlParam) (x : ℤ → ℝ)
    (hx : ∀ t, (x t)^2 ≤ 2) (k : ℕ) :
    |marginalQmlVariance θ (fun j : ℕ => x ((j : ℤ)+1)) k -
      marginalQmlStationaryVariance θ x ((k : ℤ)+1)| ≤ 3*(1/2 : ℝ)^k := by
  obtain ⟨_,_,_,_,hb,hb'⟩ := bounds θ
  induction k with
  | zero =>
    simp only [marginalQmlVariance,pow_zero,mul_one]
    change |1-marginalQmlStationaryVariance θ x 1| ≤ 3
    rw [abs_le]
    have h := marginalQmlStationaryVariance_bounds θ x hx 1
    constructor <;> linarith only [h.1,h.2]
  | succ k hk =>
    rw [marginalQmlVariance,marginalQmlStationaryVariance_recursion θ x hx]
    have ht : ((k+1 : ℕ) : ℤ)+1-1 = (k : ℤ)+1 := by omega
    rw [ht]
    rw [show θ.val.1+θ.val.2.1*(x ((k : ℤ)+1))^2+θ.val.2.2*
          marginalQmlVariance θ (fun j : ℕ => x ((j : ℤ)+1)) k -
        (θ.val.1+θ.val.2.1*(x ((k : ℤ)+1))^2+θ.val.2.2*
          marginalQmlStationaryVariance θ x ((k : ℤ)+1)) =
        θ.val.2.2*(marginalQmlVariance θ (fun j : ℕ => x ((j : ℤ)+1)) k-
          marginalQmlStationaryVariance θ x ((k : ℤ)+1)) by ring]
    rw [abs_mul,abs_of_nonneg hb,pow_succ]
    exact (mul_le_mul hb' hk (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem log_error_of_floor {u v : ℝ} (hu : (1/4 : ℝ) ≤ u) (hv : (1/4 : ℝ) ≤ v) :
    |Real.log u-Real.log v| ≤ 4*|u-v| := by
  have oneSide (s t : ℝ) (hs : (1/4 : ℝ) ≤ s) (ht : (1/4 : ℝ) ≤ t) :
      Real.log s-Real.log t ≤ 4*|s-t| := by
    have hs' := (by norm_num : (0 : ℝ) < 1/4).trans_le hs
    have ht' := (by norm_num : (0 : ℝ) < 1/4).trans_le ht
    calc
      _ = Real.log (s/t) := (Real.log_div hs'.ne' ht'.ne').symm
      _ ≤ s/t-1 := Real.log_le_sub_one_of_pos (div_pos hs' ht')
      _ = (s-t)/t := by rw [sub_div,div_self ht'.ne']
      _ ≤ |s-t|/t := div_le_div_of_nonneg_right (le_abs_self _) ht'.le
      _ ≤ |s-t|/(1/4 : ℝ) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) ht
      _ = _ := by ring
  rw [abs_le]
  refine ⟨?_,oneSide u v hu hv⟩
  have h := oneSide v u hv hu
  rw [abs_sub_comm v u] at h
  linarith only [h]

theorem marginalGaussianLoss_variance_error {u v x : ℝ} (hu : (1/4 : ℝ) ≤ u)
    (hv : (1/4 : ℝ) ≤ v) (hx : x^2 ≤ 2) :
    |marginalGaussianLoss u x-marginalGaussianLoss v x| ≤ 36*|u-v| := by
  have hu' := (by norm_num : (0 : ℝ) < 1/4).trans_le hu
  have hv' := (by norm_num : (0 : ℝ) < 1/4).trans_le hv
  have he : x^2/u-x^2/v = x^2*((v-u)/(u*v)) := by field_simp [hu'.ne',hv'.ne']
  have huv : (1/16 : ℝ) ≤ u*v := by
    have h := mul_le_mul hu hv (by norm_num : (0 : ℝ) ≤ 1/4) hu'.le
    linarith only [h]
  have hdiv : |x^2/u-x^2/v| ≤ 32*|u-v| := by
    rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,abs_of_pos (mul_pos hu' hv'),abs_sub_comm v u]
    have hh := div_le_div_of_nonneg_left (abs_nonneg (u-v)) (by norm_num : (0 : ℝ) < 1/16) huv
    exact (mul_le_mul hx hh (by positivity) (by norm_num)).trans_eq (by ring)
  unfold marginalGaussianLoss
  rw [show Real.log u+x^2/u-(Real.log v+x^2/v) =
    (Real.log u-Real.log v)+(x^2/u-x^2/v) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (log_error_of_floor hu hv) hdiv).trans_eq (by ring))

theorem marginalGaussianLoss_abs_le {v x : ℝ} (h₁ : (1/4 : ℝ) ≤ v) (h₂ : v ≤ 4) (hx : x^2 ≤ 2) :
    |marginalGaussianLoss v x| ≤ 11 := by
  have hp := (by norm_num : (0 : ℝ) < 1/4).trans_le h₁
  have hi : v⁻¹ ≤ 4 := ((inv_le_inv₀ hp (by norm_num : (0 : ℝ) < 1/4)).2 h₁).trans_eq (by norm_num)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
  rw [Real.log_inv] at hl
  have hu := Real.log_le_sub_one_of_pos hp
  have hLog : |Real.log v| ≤ 3 := abs_le.mpr ⟨by linarith only [hl,hi],by linarith only [hu,h₂]⟩
  have hs : |x^2/v| ≤ 8 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le),div_eq_mul_inv]
    exact (mul_le_mul hx hi (inv_nonneg.2 hp.le) (by norm_num)).trans_eq (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add hLog hs).trans_eq (by norm_num))

def marginalQmlStationaryLoss (θ : MarginalQmlParam) (x : ℤ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, marginalGaussianLoss
    (marginalQmlStationaryVariance θ x ((k : ℤ)+1)) (x ((k : ℤ)+1)))/(n : ℝ)

set_option maxHeartbeats 400000 in
/-- Initialization costs at most 216/n in the sample objective, uniformly
over the compact fitting domain and every bounded input path. -/
theorem marginalQmlLoss_initialization_error (θ : MarginalQmlParam) (x : ℤ → ℝ)
    (hx : ∀ t, (x t)^2 ≤ 2) (n : ℕ) :
    |marginalQmlLoss θ (fun j : ℕ => x ((j : ℤ)+1)) n-marginalQmlStationaryLoss θ x n| ≤ 216/(n : ℝ) := by
  let u (k : ℕ) := marginalGaussianLoss (marginalQmlVariance θ (fun j : ℕ => x ((j : ℤ)+1)) k) (x ((k : ℤ)+1))
  let v (k : ℕ) := marginalGaussianLoss (marginalQmlStationaryVariance θ x ((k : ℤ)+1)) (x ((k : ℤ)+1))
  have h (k : ℕ) : |u k-v k| ≤ 108*(1/2 : ℝ)^k := by
    have h₀ := marginalGaussianLoss_variance_error (marginalQmlVariance_floor θ (fun j : ℕ => x ((j : ℤ)+1)) k)
      (marginalQmlStationaryVariance_bounds θ x hx ((k : ℤ)+1)).1 (hx ((k : ℤ)+1))
    exact h₀.trans ((mul_le_mul_of_nonneg_left (marginalQmlVariance_initialization_error θ x hx k)
      (by norm_num)).trans_eq (by ring))
  change |(∑ k ∈ Finset.range n,u k)/(n : ℝ)-(∑ k ∈ Finset.range n,v k)/(n : ℝ)| ≤ _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_nonneg hn]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  calc
    _ ≤ ∑ k ∈ Finset.range n,|u k-v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n,108*(1/2 : ℝ)^k := Finset.sum_le_sum (fun k _ => h k)
    _ ≤ ∑' k : ℕ,108*(1/2 : ℝ)^k := (summable_geometric_two.mul_left _).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
      norm_num

private theorem marginalQmlParam_dist_bounds (θ ψ : MarginalQmlParam) :
    |θ.val.1-ψ.val.1| ≤ dist θ ψ ∧ |θ.val.2.1-ψ.val.2.1| ≤ dist θ ψ ∧
      |θ.val.2.2-ψ.val.2.2| ≤ dist θ ψ := by
  change _ ≤ dist θ.val ψ.val ∧ _ ≤ dist θ.val ψ.val ∧ _ ≤ dist θ.val ψ.val
  simp only [Prod.dist_eq,Real.dist_eq]
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

set_option maxHeartbeats 450000 in
theorem marginalQmlStationaryVariance_parameter_error (θ ψ : MarginalQmlParam) (x : ℤ → ℝ)
    (hx : ∀ t, (x t)^2 ≤ 2) (t : ℤ) :
    |marginalQmlStationaryVariance θ x t-marginalQmlStationaryVariance ψ x t| ≤ 14*dist θ ψ := by
  let U (s : ℤ) := marginalQmlStationaryVariance θ x s
  let V (s : ℤ) := marginalQmlStationaryVariance ψ x s
  let d := dist θ ψ
  obtain ⟨hω,ha,hβ⟩ := marginalQmlParam_dist_bounds θ ψ
  obtain ⟨_,_,_,_,hb₀,hb₁⟩ := bounds θ
  have hStep (s : ℤ) : |U s-V s| ≤ 7*d+(1/2)*|U (s-1)-V (s-1)| := by
    have he : U s-V s = ((θ.val.1-ψ.val.1)+(θ.val.2.1-ψ.val.2.1)*(x (s-1))^2)+
        ((θ.val.2.2-ψ.val.2.2)*V (s-1)+θ.val.2.2*(U (s-1)-V (s-1))) := by
      dsimp only [U,V]
      nth_rw 1 [marginalQmlStationaryVariance_recursion θ x hx s]
      nth_rw 1 [marginalQmlStationaryVariance_recursion ψ x hx s]
      ring
    have hV₀ : 0 ≤ V (s-1) := (by norm_num : (0 : ℝ) ≤ 1/4).trans
      (marginalQmlStationaryVariance_bounds ψ x hx (s-1)).1
    calc
      _ ≤ (|θ.val.1-ψ.val.1| + |θ.val.2.1-ψ.val.2.1| * (x (s-1))^2)+
          (|θ.val.2.2-ψ.val.2.2| * V (s-1)+θ.val.2.2 * |U (s-1)-V (s-1)|) := by
        rw [he]
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)) |>.trans_eq ?_
        simp only [abs_mul,abs_of_nonneg (sq_nonneg (x (s-1))),abs_of_nonneg hV₀,abs_of_nonneg hb₀]
      _ ≤ (d+d*2)+(d*4+(1/2)*|U (s-1)-V (s-1)|) := add_le_add
        (add_le_add hω (mul_le_mul ha (hx _) (sq_nonneg _) dist_nonneg))
        (add_le_add (mul_le_mul hβ (marginalQmlStationaryVariance_bounds ψ x hx _).2 hV₀ dist_nonneg)
          (mul_le_mul_of_nonneg_right hb₁ (abs_nonneg _)))
      _ = _ := by ring
  have h (n : ℕ) (s : ℤ) : |U s-V s| ≤ 14*d+4*(1/2 : ℝ)^n := by
    induction n generalizing s with
    | zero =>
      simp only [pow_zero,mul_one]
      rw [abs_le]
      have hu := marginalQmlStationaryVariance_bounds θ x hx s
      have hv := marginalQmlStationaryVariance_bounds ψ x hx s
      change (1/4 : ℝ) ≤ U s ∧ U s ≤ 4 at hu
      change (1/4 : ℝ) ≤ V s ∧ V s ≤ 4 at hv
      have hd : 0 ≤ d := dist_nonneg
      constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,hd]
    | succ n ih =>
      refine (hStep s).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (s-1)) (by norm_num))).trans_eq ?_)
      rw [pow_succ]
      ring
  have hLim : Tendsto (fun n : ℕ => 14*d+4*(1/2 : ℝ)^n) atTop (𝓝 (14*d)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x := 14*d)).add ((tendsto_const_nhds (x := (4 : ℝ))).mul hp)
  exact ge_of_tendsto hLim (Eventually.of_forall fun n => h n t)

theorem marginalQmlStationaryLoss_parameter_error (θ ψ : MarginalQmlParam) (x : ℤ → ℝ)
    (hx : ∀ t, (x t)^2 ≤ 2) (n : ℕ) :
    |marginalQmlStationaryLoss θ x n-marginalQmlStationaryLoss ψ x n| ≤ 504*dist θ ψ := by
  by_cases hn : n = 0
  · simp only [hn,marginalQmlStationaryLoss,Nat.cast_zero,div_zero,sub_self,abs_zero]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold marginalQmlStationaryLoss
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hn',div_le_iff₀ hn']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range n, 504*dist θ ψ := by
      apply Finset.sum_le_sum
      intro k _
      let t : ℤ := (k : ℤ)+1
      have h := marginalGaussianLoss_variance_error (marginalQmlStationaryVariance_bounds θ x hx t).1
        (marginalQmlStationaryVariance_bounds ψ x hx t).1 (hx t)
      exact h.trans ((mul_le_mul_of_nonneg_left (marginalQmlStationaryVariance_parameter_error θ ψ x hx t)
        (by norm_num)).trans_eq (by ring))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end
end PoetFormal.DCC
