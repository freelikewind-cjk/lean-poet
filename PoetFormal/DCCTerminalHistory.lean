import PoetFormal.DCCRawPerturbation
import PoetFormal.DCCJointSampleCovariance
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Measure.Real

/-! For a highly persistent DCC fit, only averages of sufficiently long
suffixes are needed to bound the old centered shock contribution. -/

open Filter MeasureTheory Preorder
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace PoetFormal.DCC

noncomputable section

private theorem geometric_sum_by_parts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℕ → ℝ) (x : ℕ → E) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j • x j) =
      f (n-1) • (∑ j ∈ Finset.range n, x j) +
      ∑ j ∈ Finset.range (n-1), (f j-f (j+1)) • (∑ k ∈ Finset.range (j+1), x k) := by
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← neg_smul, neg_sub]

/-- A common bound on older sample averages controls every legal
geometric weighting, with the short histories charged only at weight a. -/
theorem terminalGeometricShock_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (n : ℕ) {a b ε B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hSum : ∀ m ≤ n, ‖∑ j ∈ Finset.range m, x j‖ ≤ ε*(m : ℝ)+B) :
    ‖∑ j ∈ Finset.range n, (a*b^j) • x j‖ ≤ ε+a*B := by
  by_cases hn : n = 0
  · subst n
    simpa using add_nonneg hε (mul_nonneg ha hB)
  have hb₁ : b ≤ 1 := by linarith only [ha,hab]
  let f (j : ℕ) := a*b^j
  let Δ (j : ℕ) := f j-f (j+1)
  let S (m : ℕ) := ∑ j ∈ Finset.range m, x j
  have hf (j : ℕ) : 0 ≤ f j := mul_nonneg ha (pow_nonneg hb j)
  have hΔ (j : ℕ) : 0 ≤ Δ j :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb hb₁ (by omega)) ha)
  have hTel (m : ℕ) : (∑ j ∈ Finset.range m, Δ j) = f 0-f m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; simp only [Δ]; ring
  have hLength : f (n-1)*(n : ℝ)+∑ j ∈ Finset.range (n-1), Δ j*((j+1 : ℕ) : ℝ) ≤ 1 := by
    have h := geometric_sum_by_parts f (fun _ => (1 : ℝ)) n
    simp only [smul_eq_mul,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    change (∑ j ∈ Finset.range n, f j) = f (n-1)*(n : ℝ)+
      ∑ j ∈ Finset.range (n-1), Δ j*((j+1 : ℕ) : ℝ) at h
    rw [← h]
    unfold f
    rw [← Finset.mul_sum]
    calc
      _ ≤ (1-b)*(∑ j ∈ Finset.range n, b^j) := mul_le_mul_of_nonneg_right
        (by linarith only [hab]) (Finset.sum_nonneg fun j _ => pow_nonneg hb j)
      _ = 1-b^n := by rw [mul_comm,geom_sum_mul_neg]
      _ ≤ 1 := sub_le_self _ (pow_nonneg hb n)
  change ‖∑ j ∈ Finset.range n, f j • x j‖ ≤ _
  rw [geometric_sum_by_parts]
  change ‖f (n-1) • S n + ∑ j ∈ Finset.range (n-1), Δ j • S (j+1)‖ ≤ _
  calc
    _ ≤ f (n-1)*‖S n‖+∑ j ∈ Finset.range (n-1), Δ j*‖S (j+1)‖ := by
      apply (norm_add_le _ _).trans
      refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf _)]
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hΔ _)]
    _ ≤ f (n-1)*(ε*(n : ℝ)+B)+∑ j ∈ Finset.range (n-1), Δ j*(ε*((j+1 : ℕ) : ℝ)+B) :=
      add_le_add (mul_le_mul_of_nonneg_left (hSum n le_rfl) (hf _))
        (Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hSum (j+1) (by have := Finset.mem_range.mp hj; omega)) (hΔ j))
    _ = ε*(f (n-1)*(n : ℝ)+∑ j ∈ Finset.range (n-1), Δ j*((j+1 : ℕ) : ℝ))+
        B*(f (n-1)+∑ j ∈ Finset.range (n-1), Δ j) := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      have he₁ : (∑ j ∈ Finset.range (n-1), Δ j*(ε*((j+1 : ℕ) : ℝ))) =
          ∑ j ∈ Finset.range (n-1), ε*(Δ j*((j+1 : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun j _ => by ring
      have he₂ : (∑ j ∈ Finset.range (n-1), Δ j*B) =
          ∑ j ∈ Finset.range (n-1), B*Δ j := Finset.sum_congr rfl fun j _ => by ring
      rw [he₁,he₂]
      ring
    _ ≤ _ := by
      rw [hTel,add_sub_cancel,show f 0 = a by simp [f]]
      exact (add_le_add (mul_le_mul_of_nonneg_left hLength hε) le_rfl).trans_eq (by ring)

private theorem rawState_centered_succ {p : ℕ} (d : DCCInputs p) (t : ℕ) :
    rawState d (t+1)-(d.target+d.b^(t+1) • (d.initial-d.target)) =
      d.a • (Matrix.vecMulVec (d.shock t) (d.shock t)-d.target) +
      d.b • (rawState d t-(d.target+d.b^t • (d.initial-d.target))) := by
  ext i j
  simp only [rawState,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,pow_succ]
  ring

/-- An exact expression for the old centered shock contribution, with
the initial state contribution kept explicitly. -/
theorem rawState_centered_geometric {p : ℕ} (d : DCCInputs p) (n : ℕ) :
    rawState d n-(d.target+d.b^n • (d.initial-d.target)) =
      ∑ j ∈ Finset.range n, (d.a*d.b^j) •
        (Matrix.vecMulVec (d.shock (n-1-j)) (d.shock (n-1-j))-d.target) := by
  induction n with
  | zero => simp [rawState]
  | succ n ih =>
    let H (t : ℕ) := Matrix.vecMulVec (d.shock t) (d.shock t)
    let D (t : ℕ) := rawState d t-(d.target+d.b^t • (d.initial-d.target))
    have hNext : D (n+1) = d.a • (H n-d.target)+d.b • D n := rawState_centered_succ d n
    change D n = ∑ j ∈ Finset.range n, (d.a*d.b^j) • (H (n-1-j)-d.target) at ih
    change D (n+1) = _
    rw [hNext,ih,Finset.smul_sum,Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero,pow_zero,mul_one]
    rw [add_comm (d.a • (H n-d.target))]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul,pow_succ,show n-(j+1) = n-1-j by omega]
    congr 1
    ring

/-- A finite interval contributes at most its length times the newest
shock weight, in addition to the decayed centered state at its start. -/
theorem rawState_centered_carry_le {p : ℕ} (fit : DCCInputs p) (n len : ℕ)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hAB : fit.a+fit.b ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hShock : ∀ j < len,
      ‖Matrix.vecMulVec (fit.shock (n+j)) (fit.shock (n+j))-fit.target‖ ≤ M) :
    ‖rawState fit (n+len)-(fit.target+fit.b^(n+len) • (fit.initial-fit.target))‖ ≤
      fit.b^len*‖rawState fit n-(fit.target+fit.b^n • (fit.initial-fit.target))‖ + fit.a*M*(len : ℝ) := by
  have hb₁ : fit.b ≤ 1 := by linarith
  let D (t : ℕ) := rawState fit t-(fit.target+fit.b^t • (fit.initial-fit.target))
  change ‖D (n+len)‖ ≤ fit.b^len*‖D n‖ + fit.a*M*(len : ℝ)
  induction len with
  | zero => simp
  | succ len ih =>
    let H := Matrix.vecMulVec (fit.shock (n+len)) (fit.shock (n+len))-fit.target
    have hNext : D (n+(len+1)) = fit.a • H + fit.b • D (n+len) := by
      rw [← Nat.add_assoc]
      exact rawState_centered_succ fit (n+len)
    rw [hNext]
    have hOld := ih (fun j hj => hShock j (hj.trans (Nat.lt_succ_self len)))
    have hNow : ‖H‖ ≤ M := hShock len (Nat.lt_succ_self len)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    refine (add_le_add (mul_le_mul_of_nonneg_left hNow ha) (mul_le_mul_of_nonneg_left hOld hb)).trans ?_
    rw [pow_succ,Nat.cast_succ]
    have hShort := mul_le_of_le_one_left (show 0 ≤ fit.a*M*(len : ℝ) by positivity) hb₁
    nlinarith only [hShort]

/-- A uniform bound on centered shocks bounds the centered state for
all dates under every legal pair of coefficients. -/
theorem rawState_centered_norm_le {p : ℕ} (fit : DCCInputs p) (n : ℕ)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hAB : fit.a+fit.b ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hShock : ∀ j < n, ‖Matrix.vecMulVec (fit.shock j) (fit.shock j)-fit.target‖ ≤ M) :
    ‖rawState fit n-(fit.target+fit.b^n • (fit.initial-fit.target))‖ ≤ M := by
  rw [rawState_centered_geometric]
  let X (j : ℕ) := Matrix.vecMulVec (fit.shock (n-1-j)) (fit.shock (n-1-j))-fit.target
  have hPre (m : ℕ) (hm : m ≤ n) : ‖∑ j ∈ Finset.range m, X j‖ ≤ M*(m : ℝ)+0 := by
    have h := (norm_sum_le (Finset.range m) X :
      ‖∑ j ∈ Finset.range m, X j‖ ≤ ∑ j ∈ Finset.range m, ‖X j‖)
    refine h.trans ((Finset.sum_le_sum (g := fun _ => M) (fun j hj => ?_)).trans_eq ?_)
    · have hn : 0 < n := by have := Finset.mem_range.mp hj; omega
      exact hShock _ (by omega)
    · simp [nsmul_eq_mul,mul_comm]
  simpa only [mul_zero,add_zero] using terminalGeometricShock_norm_le X n ha hb hAB hM (by norm_num) hPre

def terminalBlockAverage {E : Type*} [AddCommMonoid E] [SMul ℝ E] (x : ℕ → E) (m : ℕ) : E :=
  (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, x j

theorem terminalBlockSum_norm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) {m : ℕ} (hm : 0 < m) :
    ‖∑ j ∈ Finset.range m, x j‖ = (m : ℝ)*‖terminalBlockAverage x m‖ := by
  rw [terminalBlockAverage,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),one_mul]

private theorem terminalBlockAverage_square_grid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (m : ℕ) {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ j < m, ‖x j‖ ≤ M)
    (hk : 0 < m.sqrt) :
    ‖terminalBlockAverage x m‖ ≤ ‖terminalBlockAverage x (m.sqrt^2)‖+3*M/(m.sqrt : ℝ) := by
  let k := m.sqrt
  let s := k^2
  have hs : s ≤ m := Nat.le_sqrt'.1 le_rfl
  have hs₀ : 0 < s := pow_pos hk _
  have hm : 0 < m := hs₀.trans_le hs
  have hKr : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsR : (k : ℝ)^2 ≤ (m : ℝ) := by exact_mod_cast hs
  have hGap : ((m-s : ℕ) : ℝ) ≤ 3*(k : ℝ) := by
    rw [Nat.cast_sub hs]
    have hTop : (m : ℝ) < ((k : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' m
    have hLow : (1 : ℝ) ≤ k := by exact_mod_cast hk
    change (m : ℝ)-(k^2 : ℕ) ≤ _
    rw [Nat.cast_pow]
    nlinarith only [hTop,hLow]
  have hTail : ‖∑ j ∈ Finset.range (m-s), x (s+j)‖ ≤ ((m-s : ℕ) : ℝ)*M := by
    calc
      _ ≤ ∑ j ∈ Finset.range (m-s), ‖x (s+j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range (m-s), M := Finset.sum_le_sum fun j hj =>
        hBound _ (by have := Finset.mem_range.mp hj; omega)
      _ = _ := by simp [nsmul_eq_mul]
  have hRest : ((m-s : ℕ) : ℝ)*M ≤ (m : ℝ)*(3*M/(k : ℝ)) := by
    calc
      _ ≤ (3*(k : ℝ))*M := mul_le_mul_of_nonneg_right hGap hM
      _ = (k : ℝ)^2*(3*M/(k : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsR (by positivity)
  have hSplit : ‖∑ j ∈ Finset.range m, x j‖ ≤
      ‖∑ j ∈ Finset.range s, x j‖+((m-s : ℕ) : ℝ)*M := by
    conv_lhs => rw [← Nat.add_sub_of_le hs, Finset.sum_range_add]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hTail)
  rw [terminalBlockSum_norm_eq x hm,terminalBlockSum_norm_eq x hs₀] at hSplit
  change ‖terminalBlockAverage x m‖ ≤ ‖terminalBlockAverage x s‖+3*M/(k : ℝ)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm)
  rw [mul_add]
  exact hSplit.trans (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (norm_nonneg _)) hRest)

/-- Uniform probability control of all long backward averages. Ordinary
one-window bounds of order 1/m suffice by checking square window lengths
and interpolating between them using bounded shocks. -/
theorem terminalBlockAverage_uniform_tail {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ K > (0 : ℕ), ∀ {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℕ → E),
      (∀ n ω j, j < n → ‖X n ω j‖ ≤ M) →
      (∀ n m, 0 < m → m ≤ n → ∀ τ > (0 : ℝ),
        μ.real {ω | τ ≤ ‖terminalBlockAverage (X n ω) m‖} ≤ C/((m : ℝ)*τ^2)) →
      ∀ n : ℕ, μ.real {ω | ∃ m, K ≤ m ∧ m ≤ n ∧ ε ≤ ‖terminalBlockAverage (X n ω) m‖} ≤ p := by
  let τ := ε/2
  have hτ : 0 < τ := half_pos hε
  let V (k : ℕ) := (C/τ^2)*(1/(k : ℝ)^2)
  have hV (k : ℕ) : 0 ≤ V k := by unfold V; positivity
  have hs : Summable V :=
    ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)).mul_left (C/τ^2)
  have hLim := tendsto_sum_nat_add V
  have hGap := tendsto_const_div_atTop_nhds_zero_nat (3*M)
  obtain ⟨k,hk,hG,hP⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((hGap.eventually (gt_mem_nhds hτ)).and (hLim.eventually (gt_mem_nhds hp)))).exists
  refine ⟨k^2,pow_pos hk 2,?_⟩
  intro Ω E _ _ _ μ _ X hBound hTail n
  let Evt (r : ℕ) : Set Ω :=
    {ω | (k+r)^2 ≤ n ∧ τ ≤ ‖terminalBlockAverage (X n ω) ((k+r)^2)‖}
  have hSub : {ω | ∃ m, k^2 ≤ m ∧ m ≤ n ∧ ε ≤ ‖terminalBlockAverage (X n ω) m‖} ⊆
      ⋃ r ∈ Finset.range (n+1), Evt r := by
    rintro ω ⟨m,hm₁,hm₂,hεm⟩
    have hmK : k ≤ m.sqrt := Nat.le_sqrt'.2 hm₁
    let r := m.sqrt-k
    have hr : k+r = m.sqrt := by dsimp [r]; omega
    have hmSq : m.sqrt^2 ≤ m := Nat.le_sqrt'.1 le_rfl
    have hrn : r ≤ n := by
      have hl := Nat.sqrt_le_self m
      dsimp [r]; omega
    have hI := terminalBlockAverage_square_grid (X n ω) m hM
      (fun j hj => hBound n ω j (hj.trans_le hm₂)) (hk.trans_le hmK)
    have hG' : 3*M/(m.sqrt : ℝ) ≤ 3*M/(k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hmK)
    have hE : τ ≤ ‖terminalBlockAverage (X n ω) (m.sqrt^2)‖ := by
      change 3*M/(k : ℝ) < τ at hG
      have hE' : ε = 2*τ := by unfold τ; ring
      linarith only [hI,hG',hG,hεm,hE']
    exact Set.mem_iUnion.2 ⟨r,Set.mem_iUnion.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 hrn), by
        change (k+r)^2 ≤ n ∧ τ ≤ ‖terminalBlockAverage (X n ω) ((k+r)^2)‖
        rw [hr]
        exact ⟨hmSq.trans hm₂,hE⟩⟩⟩
  have hOne (r : ℕ) : μ.real (Evt r) ≤ V (r+k) := by
    by_cases hnr : (k+r)^2 ≤ n
    · have hh := hTail n ((k+r)^2) (pow_pos (by omega : 0 < k+r) _) hnr τ hτ
      change μ.real {ω | τ ≤ ‖terminalBlockAverage (X n ω) ((k+r)^2)‖} ≤ _ at hh
      have hEq : μ.real (Evt r) = μ.real {ω | τ ≤ ‖terminalBlockAverage (X n ω) ((k+r)^2)‖} := by
        simp [Evt,hnr]
      rw [hEq]
      refine hh.trans_eq ?_
      simp only [V,Nat.cast_pow,Nat.add_comm r k,div_eq_mul_inv,mul_inv]
      ring
    · have hEmpty : Evt r = ∅ := by simp [Evt,hnr]
      rw [hEmpty,measureReal_empty]
      exact hV _
  have hSum : Summable (fun r => V (r+k)) := hs.comp_injective (fun _ _ hr => Nat.add_right_cancel hr)
  calc
    _ ≤ μ.real (⋃ r ∈ Finset.range (n+1), Evt r) := measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ ∑ r ∈ Finset.range (n+1), μ.real (Evt r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.range (n+1), V (r+k) := Finset.sum_le_sum fun r _ => hOne r
    _ ≤ ∑' r : ℕ, V (r+k) := hSum.sum_le_tsum _ (fun r _ => hV _)
    _ ≤ p := le_of_lt hP

def fullBiasTerminalCenteredShock {d k : ℕ} (rows : Fin k → Fin (2+d)) (x : FullBiasCompactState d) :
    Matrix (Fin k) (Fin k) ℝ :=
  let z (i : Fin k) := fullBiasCompactShock x (finSumFinEquiv.symm (rows i))
  Matrix.vecMulVec z z - (fullBiasPopulationGram d).submatrix rows rows

theorem fullBiasTerminalCenteredShock_norm_le {d k : ℕ} (rows : Fin k → Fin (2+d))
    (x : FullBiasCompactState d) :
    ‖fullBiasTerminalCenteredShock rows x‖ ≤ (k : ℝ)*(fullBiasShockRadius^2+1) := by
  let A := fullBiasTerminalCenteredShock rows x
  let M := fullBiasShockRadius
  have hM : 0 ≤ M := (abs_nonneg _).trans (fullBiasCompactShock_abs_le x (Sum.inl 0))
  have hEntry (i j : Fin k) : |A i j| ≤ M^2+1 := by
    let z (i : Fin k) := fullBiasCompactShock x (finSumFinEquiv.symm (rows i))
    change |z i*z j-fullBiasPopulationGram d (rows i) (rows j)| ≤ _
    calc
      _ ≤ |z i*z j|+|fullBiasPopulationGram d (rows i) (rows j)| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (z i*z j) (-fullBiasPopulationGram d (rows i) (rows j))
      _ ≤ _ := by
        rw [abs_mul,pow_two]
        exact add_le_add (mul_le_mul (fullBiasCompactShock_abs_le x _) (fullBiasCompactShock_abs_le x _)
          (abs_nonneg _) hM) (fullBiasPopulationGram_abs_le_one _ _ _)
  apply matrix_opNorm_le_of_row_col_bounds A (by positivity)
  · intro i
    exact (Finset.sum_le_sum (fun j _ => hEntry i j)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,M])
  · intro j
    exact (Finset.sum_le_sum (fun i _ => hEntry i j)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,M])

private theorem fullBiasTerminalBlockAverage_eq_gram {d k : ℕ} (rows : Fin k → Fin (2+d))
    (w : ℕ → FullBiasCompactState d) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    terminalBlockAverage (fun j => fullBiasTerminalCenteredShock rows (w (n-j))) m =
      (dccColumnGram (fullBiasStandardizedPanel m (fun t => w (t+(n-m)))) -
        fullBiasPopulationGram d).submatrix rows rows := by
  ext i j
  let G (t : ℕ) := fullBiasCompactShock (w t) (finSumFinEquiv.symm (rows i)) *
    fullBiasCompactShock (w t) (finSumFinEquiv.symm (rows j))
  let c := fullBiasPopulationGram d (rows i) (rows j)
  simp only [terminalBlockAverage,Matrix.smul_apply,Matrix.sum_apply,fullBiasTerminalCenteredShock,
    Matrix.sub_apply,Matrix.vecMulVec_apply,Matrix.submatrix_apply,dccColumnGram_entry,
    fullBiasStandardizedPanel,Matrix.of_apply,smul_eq_mul]
  change (m : ℝ)⁻¹ * (∑ t ∈ Finset.range m, (G (n-t)-c)) =
    (∑ t : Fin m, G (t.val+1+(n-m)))/(m : ℝ)-c
  rw [Fin.sum_univ_eq_sum_range (f := fun t => G (t+1+(n-m))),Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hReverse : (∑ t ∈ Finset.range m, G (n-t)) =
      ∑ t ∈ Finset.range m, G (t+1+(n-m)) := by
    calc
      _ = ∑ t ∈ Finset.range m, G (n-(m-1-t)) := (Finset.sum_range_reflect (fun t => G (n-t)) m).symm
      _ = _ := Finset.sum_congr rfl fun t ht => by
        have ht' := Finset.mem_range.mp ht
        congr 1
        omega
  rw [hReverse]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp

theorem fullBiasTerminalBlockAverage_tail {d k : ℕ} (rows : Fin k → Fin (2+d))
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (fullBiasPathLaw d).real {w | ε ≤
      ‖terminalBlockAverage (fun j => fullBiasTerminalCenteredShock rows (w (n-j))) m‖} ≤
      ((k : ℝ)^2*fullBiasSampleGramConstant)/((m : ℝ)*ε^2) := by
  let X (w : ℕ → FullBiasCompactState d) := fun t => w (t+(n-m))
  let A := {w | ε ≤ ‖(dccColumnGram (fullBiasStandardizedPanel m w)-fullBiasPopulationGram d).submatrix rows rows‖}
  have hP : MeasurePreserving X (fullBiasPathLaw d) (fullBiasPathLaw d) := fullBiasPathLaw_shiftBy d _
  have hEq : {w | ε ≤ ‖terminalBlockAverage
      (fun j => fullBiasTerminalCenteredShock rows (w (n-j))) m‖} = X ⁻¹' A := by
    ext w
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,A]
    rw [fullBiasTerminalBlockAverage_eq_gram rows w hm hmn]
  rw [hEq]
  exact (measureReal_preimage_le hP A).trans
    ((fullBiasStandardizedGram_submatrix_opNorm_tail hm rows hε).trans_eq (by rw [div_div]))

set_option maxHeartbeats 600000 in
private theorem fullBiasTerminalBlockAverage_norm_history {d k : ℕ} (rows : Fin k → Fin (2+d))
    (m n : ℕ) : Measurable[fullBiasHistorySigma d n] (fun w =>
      ‖terminalBlockAverage (fun j => fullBiasTerminalCenteredShock rows (w (n-j))) m‖) := by
  let F := Finset.Iic n → FullBiasCompactState d
  let G (h : F) (j : ℕ) :=
    fullBiasTerminalCenteredShock rows (h ⟨n-j,Finset.mem_Iic.mpr (Nat.sub_le _ _)⟩)
  have hC : Continuous (fullBiasTerminalCenteredShock rows) := by
    apply continuous_matrix
    intro i j
    exact ((fullBiasCompactShock_continuous _).mul (fullBiasCompactShock_continuous _)).sub continuous_const
  have hG (j : ℕ) : Continuous (fun h => G h j) := hC.comp (continuous_apply _)
  have hM : Continuous (fun h => ‖terminalBlockAverage (G h) m‖) := by
    have hSum : Continuous (fun h : F => ∑ j ∈ Finset.range m, G h j) :=
      continuous_finsetSum (Finset.range m) (fun j _ => hG j)
    have hAvg : Continuous (fun h : F => terminalBlockAverage (G h) m) :=
      hSum.const_smul ((m : ℝ)⁻¹)
    exact hAvg.norm
  have hF : Measurable[fullBiasHistorySigma d n]
      (frestrictLe n : (ℕ → FullBiasCompactState d) → F) := Measurable.of_comap_le le_rfl
  simpa only [Function.comp_def,G,frestrictLe_apply] using hM.measurable.comp hF

set_option maxHeartbeats 650000 in
/-- With arbitrarily high probability, one event determined by the old
trajectory controls all legal choices of a and b with b near one.
The cutoff and the probability do not depend on the full dimension. -/
theorem fullBiasTerminalOldShock_uniform (k : ℕ) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ B ∈ Set.Ico (0 : ℝ) 1, ∀ (d : ℕ) (rows : Fin k → Fin (2+d)) (n : ℕ),
      ∃ A : Set (ℕ → FullBiasCompactState d), MeasurableSet[fullBiasHistorySigma d n] A ∧
        1-p ≤ (fullBiasPathLaw d).real A ∧
        ∀ w ∈ A, ∀ a b : ℝ, 0 ≤ a → B ≤ b → a+b ≤ 1 →
          ‖∑ j ∈ Finset.range n, (a*b^j) • fullBiasTerminalCenteredShock rows (w (n-j))‖ ≤ ε := by
  let M := (k : ℝ)*(fullBiasShockRadius^2+1)
  let C := (k : ℝ)^2*fullBiasSampleGramConstant
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  have hM : 0 ≤ M := by unfold M; positivity
  have hC : 0 ≤ C := by
    unfold C fullBiasSampleGramConstant
    have h := fullBiasSampleCrossConstant_nonneg
    positivity
  obtain ⟨K,hK,hTail⟩ := terminalBlockAverage_uniform_tail hM hC hδ hp
  let U := M*(K : ℝ)
  let α := min (1/2 : ℝ) (δ/(U+1))
  let B := 1-α
  have hU : 0 ≤ U := mul_nonneg hM (Nat.cast_nonneg _)
  have hα : 0 < α := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hα₁ : α ≤ 1/2 := min_le_left _ _
  have hαU : α*U ≤ δ := by
    have hh := (le_div_iff₀ (show 0 < U+1 by linarith)).1 (min_le_right (1/2 : ℝ) (δ/(U+1)))
    change α*(U+1) ≤ δ at hh
    nlinarith only [hh,hα]
  refine ⟨B,⟨by dsimp [B]; linarith only [hα₁],by dsimp [B]; linarith only [hα]⟩,?_⟩
  intro d rows n
  let X (n : ℕ) (w : ℕ → FullBiasCompactState d) (j : ℕ) :=
    fullBiasTerminalCenteredShock rows (w (n-j))
  let Bad := {w | ∃ m, K ≤ m ∧ m ≤ n ∧ δ ≤ ‖terminalBlockAverage (X n w) m‖}
  have hBad : MeasurableSet[fullBiasHistorySigma d n] Bad := by
    have he : Bad = ⋃ m : ℕ, {w | K ≤ m ∧ m ≤ n ∧ δ ≤ ‖terminalBlockAverage (X n w) m‖} := by
      ext w
      simp [Bad]
    rw [he]
    apply MeasurableSet.iUnion
    intro m
    by_cases h : K ≤ m ∧ m ≤ n
    · simpa only [h.1,h.2,true_and] using
        measurableSet_le measurable_const (fullBiasTerminalBlockAverage_norm_history rows m n)
    · have he : {w | K ≤ m ∧ m ≤ n ∧ δ ≤ ‖terminalBlockAverage (X n w) m‖} = ∅ := by
        ext w
        constructor
        · exact fun hw => (h ⟨hw.1,hw.2.1⟩).elim
        · exact False.elim
      simp [he]
  have hBadMass : (fullBiasPathLaw d).real Bad ≤ p :=
    hTail (fullBiasPathLaw d) X (fun _ w j _ => fullBiasTerminalCenteredShock_norm_le rows (w _))
      (fun n m hm hmn τ hτ => fullBiasTerminalBlockAverage_tail rows hm hmn hτ) n
  refine ⟨Badᶜ,hBad.compl,?_ ,?_⟩
  · rw [measureReal_compl (fullBiasHistorySigma_le d n Bad hBad),probReal_univ]
    linarith only [hBadMass]
  intro w hw a b ha hb hab
  have hb₀ : 0 ≤ b := (by dsimp [B]; linarith only [hα₁] : 0 ≤ B).trans hb
  have haα : a ≤ α := by
    change 1-α ≤ b at hb
    linarith only [hb,hab]
  have hPre (m : ℕ) (hmn : m ≤ n) : ‖∑ j ∈ Finset.range m, X n w j‖ ≤ δ*(m : ℝ)+U := by
    by_cases hm : K ≤ m
    · have hAvg : ‖terminalBlockAverage (X n w) m‖ ≤ δ := by
        apply le_of_lt
        exact lt_of_not_ge (fun he => hw ⟨m,hm,hmn,he⟩)
      rw [terminalBlockSum_norm_eq _ (hK.trans_le hm),mul_comm δ]
      exact (mul_le_mul_of_nonneg_left hAvg (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right hU)
    · have hFit : (m : ℝ) ≤ K := by exact_mod_cast (le_of_lt (lt_of_not_ge hm))
      calc
        _ ≤ ∑ j ∈ Finset.range m, ‖X n w j‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range m, M := Finset.sum_le_sum fun j hj =>
          fullBiasTerminalCenteredShock_norm_le rows (w _)
        _ = M*(m : ℝ) := by simp [nsmul_eq_mul,mul_comm]
        _ ≤ U := mul_le_mul_of_nonneg_left hFit hM
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  refine (terminalGeometricShock_norm_le (X n w) n ha hb₀ hab hδ.le hU hPre).trans ?_
  have hh := (mul_le_mul_of_nonneg_right haα hU).trans hαU
  dsimp [δ] at hh ⊢
  linarith only [hh]

/-- The actual old shock path keeps the DCC raw state close to the
population target plus the surviving initialization for all persistent fits. -/
theorem fullBiasTerminalOldState_uniform (k : ℕ) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ B ∈ Set.Ico (0 : ℝ) 1, ∀ (d : ℕ) (rows : Fin k → Fin (2+d)) (n : ℕ),
      ∃ A : Set (ℕ → FullBiasCompactState d), MeasurableSet[fullBiasHistorySigma d n] A ∧
        1-p ≤ (fullBiasPathLaw d).real A ∧
        ∀ w ∈ A, ∀ fit : DCCInputs k, 0 ≤ fit.a → B ≤ fit.b → fit.a+fit.b ≤ 1 →
          fit.target = (fullBiasPopulationGram d).submatrix rows rows →
          (∀ t < n, ∀ i, fit.shock t i = fullBiasCompactShock (w (t+1)) (finSumFinEquiv.symm (rows i))) →
          ‖rawState fit n-(fit.target+fit.b^n • (fit.initial-fit.target))‖ ≤ ε := by
  obtain ⟨B,hB,hGood⟩ := fullBiasTerminalOldShock_uniform k hε hp
  refine ⟨B,hB,?_⟩
  intro d rows n
  obtain ⟨A,hA,hP,hBound⟩ := hGood d rows n
  refine ⟨A,hA,hP,?_⟩
  intro w hw fit ha hb hab hTarget hShock
  rw [rawState_centered_geometric]
  have hEq :
      (∑ j ∈ Finset.range n, (fit.a*fit.b^j) •
        (Matrix.vecMulVec (fit.shock (n-1-j)) (fit.shock (n-1-j))-fit.target)) =
        ∑ j ∈ Finset.range n, (fit.a*fit.b^j) • fullBiasTerminalCenteredShock rows (w (n-j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have ht : n-1-j < n := by omega
    have he : n-1-j+1 = n-j := by omega
    have hF : fit.shock (n-1-j) =
        fun i => fullBiasCompactShock (w (n-j)) (finSumFinEquiv.symm (rows i)) := by
      funext i
      rw [hShock _ ht i,he]
    rw [hF,hTarget]
    rfl
  rw [hEq]
  exact hBound w hw fit.a fit.b ha hb hab

/-- The favorable old-state control and the stable terminal run occur
on the same trajectory, with a dimension-free positive probability. -/
theorem fullBiasTerminalOldState_and_stableRun (k : ℕ) {εOld εRun : ℝ}
    (hOld : 0 < εOld) (hRun : 0 < εRun) :
    ∃ B ∈ Set.Ico (0 : ℝ) 1, ∃ xStar ≥ (16/31 : ℝ), xStar ≤ fullBiasStateRadius ∧
      ∃ burn : ℕ, ∀ (d : ℕ) (rows : Fin k → Fin (2+d)) (i : Fin d) (n len : ℕ),
        (1/16 : ℝ)*(1/32 : ℝ)^(burn+len) ≤ (fullBiasPathLaw d).real {w |
          (∀ fit : DCCInputs k, 0 ≤ fit.a → B ≤ fit.b → fit.a+fit.b ≤ 1 →
            fit.target = (fullBiasPopulationGram d).submatrix rows rows →
            (∀ t < n, ∀ j, fit.shock t j =
              fullBiasCompactShock (w (t+1)) (finSumFinEquiv.symm (rows j))) →
            ‖rawState fit n-(fit.target+fit.b^n • (fit.initial-fit.target))‖ ≤ εOld) ∧
          ∀ j ≤ len, (w (n+1+burn+j)).1 = (true,true,false) ∧
            |(w (n+1+burn+j)).2 i - xStar| ≤ εRun} := by
  obtain ⟨B,hB,hGood⟩ := fullBiasTerminalOldState_uniform k hOld (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨xStar,hStar,hR,hStable⟩ := fullBiasPathLaw_stable_auxiliary_run
  obtain ⟨burn,hBurn⟩ := hStable εRun hRun
  refine ⟨B,hB,xStar,hStar,hR,burn,?_⟩
  intro d rows i n len
  obtain ⟨A,hA,hMass,hRaw⟩ := hGood d rows n
  let P := fullBiasPathLaw d
  let R := {w : ℕ → FullBiasCompactState d | ∀ j ≤ len,
    (w (n+1+burn+j)).1 = (true,true,false) ∧ |(w (n+1+burn+j)).2 i - xStar| ≤ εRun}
  have hJoint := ENNReal.toReal_mono (measure_ne_top P (A ∩ R)) (hBurn len d i n A hA)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/8),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/32), ← measureReal_def] at hJoint
  have hLower : (1/16 : ℝ)*(1/32 : ℝ)^(burn+len) ≤ P.real (A ∩ R) := by
    calc
      _ = ((1/8 : ℝ)*(1/32 : ℝ)^(burn+len))*(1-1/2) := by ring
      _ ≤ ((1/8 : ℝ)*(1/32 : ℝ)^(burn+len))*P.real A :=
        mul_le_mul_of_nonneg_left hMass (by positivity)
      _ ≤ _ := hJoint
  refine hLower.trans (measureReal_mono ?_ (measure_ne_top _ _))
  exact fun w hw => ⟨hRaw w hw.1,hw.2⟩

end
end PoetFormal.DCC
