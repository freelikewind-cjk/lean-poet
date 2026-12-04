import PoetFormal.EndogenousSpotEndpointAudit
import Mathlib.Probability.BrownianMotion.Basic

/-! # The last two triangular pre-averages along a continuous price path

The fine-grid size is 2m²⁰, the pseudo-grid size m⁴, and the last pseudo-time
is 1-b/2. We evaluate the triangular sums by indexing the left half from its
leftmost node and the right half from its centre.
-/

namespace PoetFormal.EndogenousSpotEndpointPath

open PoetFormal.EndogenousSpotEndpointAudit
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

noncomputable section

def fineCount (m : ℕ) := 2*m^20
def pseudoCount (m : ℕ) := m^4
def halfWidth (m : ℕ) := m^15
def fineStep (m : ℕ) : ℝ := 1/(fineCount m : ℝ)
def band (m : ℕ) : ℝ := 1/(m:ℝ)^5
def covBand (m : ℕ) : ℝ := 1/(m:ℝ)^3
def lastTime (m : ℕ) : ℝ := 1-band m/2
def pseudoStep (m : ℕ) : ℝ := lastTime m/(pseudoCount m : ℝ)
def prevTime (m : ℕ) : ℝ := lastTime m-pseudoStep m

theorem width_in_nodes (m : ℕ) :
    2*(halfWidth m : ℝ)*fineStep m = band m := by
  by_cases hm : m = 0
  · simp [hm, halfWidth, fineStep, fineCount, band]
  · simp only [halfWidth, fineStep, fineCount, band, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    field_simp

/-- Both kernel centres are aligned with integer fine-grid indices. -/
theorem centres_on_grid {m : ℕ} (hm : 1 ≤ m) :
    lastTime m = ((fineCount m : ℝ)-(halfWidth m : ℝ))*fineStep m ∧
    pseudoStep m = (2*(m:ℝ)^16-(m:ℝ)^11)*fineStep m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  simp only [lastTime, band, fineStep, fineCount, halfWidth, pseudoStep, pseudoCount,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  constructor <;> field_simp

theorem published_floor {m : ℕ} (hm : 2 ≤ m) : ⌊1/pseudoStep m⌋₊ = pseudoCount m := by
  have hp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : (0:ℝ) < m := by linarith
  apply floor_grid (r := band m/2) (pow_pos (by omega) 4) (by unfold band; positivity)
  unfold band
  push_cast
  have h1 : 1 ≤ (m:ℝ)^4 := one_le_pow₀ (by linarith)
  have h2 : 2*(m:ℝ)^4 ≤ (m:ℝ)^5 := by
    calc
      _ ≤ (m:ℝ)*(m:ℝ)^4 := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by ring
  field_simp
  nlinarith

private def row (q R : ℕ) (left right : ℕ → ℝ) : ℝ :=
  ((∑ j ∈ Finset.range (2*q), ((j:ℝ)/(2*(q:ℝ)))*left j) +
   ∑ j ∈ Finset.range (R+1), (1-(j:ℝ)/(2*(q:ℝ)))*right j)/(2*(q:ℝ))

private theorem row_const (q R : ℕ) (x : ℝ) :
    row q R (fun _ => x) (fun _ => x) = sampledMass q R*x := by
  simp only [row, sampledMass, ← Finset.sum_mul]
  ring

private theorem row_mono {q R : ℕ} (hq : 0 < q) (hR : R ≤ 2*q)
    {f g f' g' : ℕ → ℝ}
    (hf : ∀ j ∈ Finset.range (2*q), f j ≤ f' j)
    (hg : ∀ j ∈ Finset.range (R+1), g j ≤ g' j) :
    row q R f g ≤ row q R f' g' := by
  unfold row
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add
  · exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hf j hj) (by positivity)
  · apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left (hg j hj)
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0 < 2*(q:ℝ))).mpr
    have hj' : j ≤ 2*q := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hR
    simpa using (show (j:ℝ) ≤ (2*q:ℕ) by exact_mod_cast hj')

private theorem row_error {q R : ℕ} (hq : 0 < q) (hR : R ≤ 2*q)
    {f g : ℕ → ℝ} {x ε : ℝ}
    (hf : ∀ j ∈ Finset.range (2*q), |f j-x| ≤ ε)
    (hg : ∀ j ∈ Finset.range (R+1), |g j-x| ≤ ε) :
    |row q R f g - sampledMass q R*x| ≤ sampledMass q R*ε := by
  have lo := row_mono hq hR (f := fun _ => x-ε) (g := fun _ => x-ε) (f' := f) (g' := g)
    (fun j hj => by linarith [(abs_le.mp (hf j hj)).1])
    (fun j hj => by linarith [(abs_le.mp (hg j hj)).1])
  have hi := row_mono hq hR (f := f) (g := g) (f' := fun _ => x+ε) (g' := fun _ => x+ε)
    (fun j hj => by linarith [(abs_le.mp (hf j hj)).2])
    (fun j hj => by linarith [(abs_le.mp (hg j hj)).2])
  rw [row_const] at lo hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def leftNode (m j : ℕ) (c : ℝ) : ℝ := c-band m+(j:ℝ)*fineStep m
def rightNode (m j : ℕ) (c : ℝ) : ℝ := c+(j:ℝ)*fineStep m

/-- The full left triangular ramp and the R+1 observed nodes of the right ramp,
with each observation multiplied by its right-endpoint quadrature weight. -/
def priceAt (X : ℝ → ℝ) (m R : ℕ) (c : ℝ) : ℝ :=
  row (halfWidth m) R (fun j => X (leftNode m j c)) (fun j => X (rightNode m j c))

def lastPrice (X : ℝ → ℝ) (m : ℕ) := priceAt X m (halfWidth m) (lastTime m)
def prevPrice (X : ℝ → ℝ) (m : ℕ) := priceAt X m (2*halfWidth m) (prevTime m)

private theorem nodes_in_band {m j : ℕ} (hj : j ≤ 2*halfWidth m) (c : ℝ) :
    leftNode m j c ∈ Icc (c-band m) (c+band m) ∧
    rightNode m j c ∈ Icc (c-band m) (c+band m) := by
  have hd : 0 ≤ fineStep m := by unfold fineStep; positivity
  have hb : 0 ≤ band m := by unfold band; positivity
  have hj0 : 0 ≤ (j:ℝ)*fineStep m := by positivity
  have hj' : (j:ℝ) ≤ 2*(halfWidth m : ℝ) := by exact_mod_cast hj
  have hle := mul_le_mul_of_nonneg_right hj' hd
  rw [width_in_nodes] at hle
  simp only [leftNode, rightNode, mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem inv_pow_zero (k : ℕ) (hk : 0 < k) :
    Tendsto (fun m : ℕ => (1:ℝ)/(m:ℝ)^k) atTop (𝓝 0) := by
  have hi : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [one_div, inv_pow, zero_pow hk.ne'] using hi.pow k

private theorem lastTime_limit : Tendsto lastTime atTop (𝓝 1) := by
  change Tendsto (fun m : ℕ => 1-((1:ℝ)/(m:ℝ)^5)/2) atTop (𝓝 1)
  simpa using
    (tendsto_const_nhds (x := (1:ℝ))).sub ((inv_pow_zero 5 (by decide)).div_const 2)

private theorem prevTime_limit : Tendsto prevTime atTop (𝓝 1) := by
  have hs : Tendsto pseudoStep atTop (𝓝 0) := by
    change Tendsto (fun m => lastTime m/((m^4:ℕ):ℝ)) atTop (𝓝 0)
    simpa [div_eq_mul_inv] using
      lastTime_limit.mul (inv_pow_zero 4 (by decide))
  change Tendsto (fun m => lastTime m-pseudoStep m) atTop (𝓝 1)
  simpa using lastTime_limit.sub hs

private theorem price_limit {X : ℝ → ℝ} (hX : ContinuousAt X 1)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1)) (R : ℕ → ℕ)
    (hR : ∀ m, R m ≤ 2*halfWidth m) {s : ℝ}
    (hs : Tendsto (fun m => sampledMass (halfWidth m) (R m)) atTop (𝓝 s))
    (hbound : ∀ m, 0 < m → sampledMass (halfWidth m) (R m) ≤ 1) :
    Tendsto (fun m => priceAt X m (R m) (c m)) atTop (𝓝 (s*X 1)) := by
  have herr : Tendsto (fun m => priceAt X m (R m) (c m) -
      sampledMass (halfWidth m) (R m)*X 1) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hX (ε/2) (by positivity)
    have hb := (inv_pow_zero 5 (by decide)).eventually (Iio_mem_nhds (by
      positivity : (0:ℝ) < δ/2))
    filter_upwards [Metric.tendsto_nhds.mp hc (δ/2) (by positivity), hb,
      eventually_ge_atTop 1] with m hcm hbm hm
    change band m < δ/2 at hbm
    rw [Real.dist_eq] at hcm
    have near {y : ℝ} (hy : y ∈ Icc (c m-band m) (c m+band m)) :
        |X y-X 1| ≤ ε/2 := by
      apply le_of_lt
      rw [← Real.dist_eq]
      apply hclose
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, (abs_lt.mp hcm).1], by linarith [hy.2, (abs_lt.mp hcm).2]⟩
    have hp : 0 < halfWidth m := pow_pos (by omega) _
    have hh := row_error hp (hR m)
      (f := fun j => X (leftNode m j (c m))) (g := fun j => X (rightNode m j (c m)))
      (fun j hj => near (nodes_in_band (Finset.mem_range.mp hj).le (c m)).1)
      (fun j hj => near (nodes_in_band ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans
        (hR m)) (c m)).2)
    rw [Real.dist_eq, sub_zero]
    change |row _ _ _ _ - _| < ε
    exact hh.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (hbound m (by omega)) (by positivity)) (by linarith))
  simpa using herr.add (hs.mul (tendsto_const_nhds (x := X 1)))

theorem lastPrice_limit {X : ℝ → ℝ} (hX : ContinuousAt X 1) :
    Tendsto (lastPrice X) atTop (𝓝 ((7/8 : ℝ)*X 1)) := by
  apply price_limit hX lastTime lastTime_limit halfWidth (fun _ => by omega)
  · have hlim := (tendsto_const_nhds (x := (7/8:ℝ))).add
      ((inv_pow_zero 15 (by decide)).div_const 8)
    apply (show Tendsto (fun m : ℕ => (7/8:ℝ)+(1/(m:ℝ)^15)/8) atTop (𝓝 (7/8))
      from (by simpa using hlim)).congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [sampled_last_mass (q := halfWidth m) (pow_pos (by omega : 0<m) 15)]
    simp only [halfWidth, Nat.cast_pow]
    ring
  · intro m hm
    have hq : 0 < halfWidth m := pow_pos hm _
    rw [sampled_last_mass hq]
    have hq1 : (1:ℝ) ≤ halfWidth m := by exact_mod_cast hq
    have h : 1/(8*(halfWidth m:ℝ)) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
      (by linarith)
    linarith

theorem prevPrice_limit {X : ℝ → ℝ} (hX : ContinuousAt X 1) :
    Tendsto (prevPrice X) atTop (𝓝 (X 1)) := by
  rw [← one_mul (X 1)]
  apply price_limit hX prevTime prevTime_limit (fun m => 2*halfWidth m) (fun _ => le_rfl)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (sampled_full_mass (pow_pos (by omega : 0<m) 15)).symm
  · intro m hm
    exact (sampled_full_mass (pow_pos hm 15)).le

/-- The unmodified first-stage formula on the fine grid k/n, 1 ≤ k ≤ n. -/
def observedPrice (X : ℝ → ℝ) (m : ℕ) (c : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico 1 (fineCount m+1),
    triangle (((k:ℝ)*fineStep m-c)/band m)*X ((k:ℝ)*fineStep m))/(2*(halfWidth m:ℝ))

theorem weight_scale {m : ℕ} (hm : 0 < m) :
    fineStep m / band m = 1/(2*(halfWidth m:ℝ)) := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  simp only [fineStep, band, halfWidth, fineCount, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  field_simp

theorem observedPrice_eq_weighted_right_endpoints {m : ℕ} (hm : 0 < m)
    (X : ℝ → ℝ) (c : ℝ) :
    observedPrice X m c = ∑ k ∈ Finset.Ico 1 (fineCount m+1),
      fineStep m * (triangle (((k:ℝ)*fineStep m-c)/band m)/band m) *
        X ((k:ℝ)*fineStep m) := by
  unfold observedPrice
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have hw := weight_scale hm
  calc
    _ = (1/(2*(halfWidth m:ℝ))) * (triangle (((k:ℝ)*fineStep m-c)/band m) *
        X ((k:ℝ)*fineStep m)) := by ring
    _ = _ := by rw [← hw]; ring

private theorem left_kernel {m j : ℕ} (hm : 0 < m) (hj : j ≤ 2*halfWidth m) (c : ℝ) :
    triangle ((leftNode m j c-c)/band m) = (j:ℝ)/(2*(halfWidth m:ℝ)) := by
  have hb : 0 < band m := by unfold band; positivity
  have hq : 0 < (halfWidth m : ℝ) := by unfold halfWidth; positivity
  have hj' : (j:ℝ) ≤ 2*(halfWidth m:ℝ) := by exact_mod_cast hj
  have he : (leftNode m j c-c)/band m = (j:ℝ)/(2*(halfWidth m:ℝ))-1 := by
    unfold leftNode
    rw [show c-band m+(j:ℝ)*fineStep m-c = (j:ℝ)*fineStep m-band m by ring,
      sub_div, div_self hb.ne', mul_div_assoc, weight_scale hm]
    ring
  rw [he, triangle_left]
  · ring
  · constructor
    · have : 0 ≤ (j:ℝ)/(2*(halfWidth m:ℝ)) := by positivity
      linarith
    · have : (j:ℝ)/(2*(halfWidth m:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hj'
      linarith

private theorem right_kernel {m j : ℕ} (hm : 0 < m) (hj : j ≤ 2*halfWidth m) (c : ℝ) :
    triangle ((rightNode m j c-c)/band m) = 1-(j:ℝ)/(2*(halfWidth m:ℝ)) := by
  have hq : 0 < (halfWidth m : ℝ) := by unfold halfWidth; positivity
  have hj' : (j:ℝ) ≤ 2*(halfWidth m:ℝ) := by exact_mod_cast hj
  have he : (rightNode m j c-c)/band m = (j:ℝ)/(2*(halfWidth m:ℝ)) := by
    unfold rightNode
    rw [add_sub_cancel_left, mul_div_assoc, weight_scale hm]
    ring
  rw [he, triangle_right ⟨by positivity, (div_le_one (by positivity)).mpr hj'⟩]

private theorem outside_left {u : ℝ} (hu : u ≤ -1) : triangle u = 0 := by
  simp only [triangle, abs_of_nonpos (by linarith : u ≤ 0)]
  exact max_eq_left (by linarith)

private theorem outside_right {u : ℝ} (hu : 1 ≤ u) : triangle u = 0 := by
  simp only [triangle, abs_of_nonneg (by linarith : 0 ≤ u)]
  exact max_eq_left (by linarith)

/-- Re-index the actual full finite sum. A is the leftmost fine index in the
kernel window and A+2q is its centre. The right side either ends after 2q
steps or at the last available observation. -/
theorem reindex_price {m A R : ℕ} (X : ℝ → ℝ) (hm : 0<m) (hA : 1 ≤ A)
    (hR : R ≤ 2*halfWidth m) (hfit : A+2*halfWidth m+R ≤ fineCount m)
    (hend : R=2*halfWidth m ∨ A+2*halfWidth m+R = fineCount m) :
    let c := ((A+2*halfWidth m:ℕ):ℝ)*fineStep m
    observedPrice X m c = priceAt X m R c := by
  let C := A+2*halfWidth m
  let c := (C:ℝ)*fineStep m
  let f (k : ℕ) := triangle (((k:ℝ)*fineStep m-c)/band m)*X ((k:ℝ)*fineStep m)
  change (∑ k ∈ Finset.Ico 1 (fineCount m+1), f k)/(2*(halfWidth m:ℝ)) =
    row (halfWidth m) R (fun j => X (leftNode m j c)) (fun j => X (rightNode m j c))
  have hb : 0 < band m := by unfold band; positivity
  have hd : 0 ≤ fineStep m := by unfold fineStep; positivity
  have hc : c = (A:ℝ)*fineStep m+band m := by
    dsimp [c, C]
    push_cast
    rw [← width_in_nodes m]
    ring
  have hfit' : C+R ≤ fineCount m := hfit
  have htrunc : ∑ k ∈ Finset.Ico (1:ℕ) (fineCount m+1), f k =
      ∑ k ∈ Finset.Ico A (C+R+1), f k := by
    symm
    apply Finset.sum_subset (Finset.Ico_subset_Ico hA (by omega))
    intro k hk hout
    have hk' := Finset.mem_Ico.mp hk
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hout
    rcases hout with h | h
    · have hka : (k:ℝ) ≤ A := by exact_mod_cast h.le
      have hm' := mul_le_mul_of_nonneg_right hka hd
      unfold f
      rw [outside_left ((div_le_iff₀ hb).mpr (by rw [hc]; linarith)), zero_mul]
    · rcases hend with hre | hright
      · have hck : C+2*halfWidth m ≤ k := by omega
        have hh : (C:ℝ)+2*(halfWidth m:ℝ) ≤ k := by exact_mod_cast hck
        have hmul := mul_le_mul_of_nonneg_right hh hd
        rw [add_mul, width_in_nodes] at hmul
        unfold f
        rw [outside_right ((le_div_iff₀ hb).mpr (by dsimp [c]; linarith)), zero_mul]
      · change C+R = _ at hright
        omega
  rw [htrunc, ← Finset.sum_Ico_consecutive f (show A ≤ C by dsimp [C]; omega)
    (show C ≤ C+R+1 by omega), Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  unfold row
  rw [show C-A=2*halfWidth m by dsimp [C]; omega, show C+R+1-C=R+1 by omega]
  congr 2
  · apply Finset.sum_congr rfl
    intro j hj
    have hn : ((A+j:ℕ):ℝ)*fineStep m = leftNode m j c := by
      unfold leftNode
      rw [hc, Nat.cast_add]
      ring
    dsimp [f]
    rw [hn, left_kernel hm (Finset.mem_range.mp hj).le]
  · apply Finset.sum_congr rfl
    intro j hj
    have hn : ((C+j:ℕ):ℝ)*fineStep m = rightNode m j c := by
      unfold rightNode c
      rw [Nat.cast_add, add_mul]
    dsimp [f]
    rw [hn, right_kernel hm ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hR)]

private def stride (m : ℕ) := 2*m^16-m^11

private theorem stride_bounds {m : ℕ} (hm : 2 ≤ m) :
    halfWidth m ≤ stride m ∧ 1+3*halfWidth m+stride m ≤ fineCount m := by
  have h11 : m^11 ≤ m^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h15 : m^15 ≤ m^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h16 : 0 < m^16 := pow_pos (by omega) _
  have h4 : 3 ≤ m^4 := le_trans (by decide : 3 ≤ 2^4) (Nat.pow_le_pow_left hm _)
  have h6 : 6*m^16 ≤ 2*m^20 := calc
    _ = 2*m^16*3 := by ring
    _ ≤ 2*m^16*m^4 := Nat.mul_le_mul_left _ h4
    _ = _ := by ring
  unfold halfWidth stride fineCount
  omega

private theorem stride_time {m : ℕ} (hm : 2 ≤ m) :
    pseudoStep m = (stride m : ℝ)*fineStep m := by
  have h11 : m^11 ≤ m^16 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [stride, Nat.cast_sub (by omega : m^11 ≤ 2*m^16),
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  exact (centres_on_grid (by omega : 1≤m)).2

theorem observed_last_eq {m : ℕ} (X : ℝ → ℝ) (hm : 2 ≤ m) :
    observedPrice X m (lastTime m) = lastPrice X m := by
  obtain ⟨_,hb⟩ := stride_bounds hm
  let A := fineCount m-3*halfWidth m
  have he : A+2*halfWidth m = fineCount m-halfWidth m := by dsimp [A]; omega
  have hc : ((A+2*halfWidth m:ℕ):ℝ)*fineStep m = lastTime m := by
    rw [he, Nat.cast_sub (by omega : halfWidth m ≤ fineCount m)]
    exact (centres_on_grid (by omega : 1 ≤ m)).1.symm
  have hp := reindex_price (A := A) (R := halfWidth m) X (by omega : 0<m)
    (by dsimp [A]; omega) (by omega) (by omega) (Or.inr (by omega))
  change observedPrice X m _ = priceAt X m _ _ at hp
  rw [hc] at hp
  exact hp

theorem observed_prev_eq {m : ℕ} (X : ℝ → ℝ) (hm : 2 ≤ m) :
    observedPrice X m (prevTime m) = prevPrice X m := by
  obtain ⟨hst,hb⟩ := stride_bounds hm
  let A := fineCount m-3*halfWidth m-stride m
  have he : A+2*halfWidth m = fineCount m-halfWidth m-stride m := by dsimp [A]; omega
  have hc : ((A+2*halfWidth m:ℕ):ℝ)*fineStep m = prevTime m := by
    rw [he, Nat.cast_sub (by omega : stride m ≤ fineCount m-halfWidth m),
      Nat.cast_sub (by omega : halfWidth m ≤ fineCount m)]
    unfold prevTime
    rw [(centres_on_grid (by omega : 1≤m)).1, stride_time hm]
    ring
  have hp := reindex_price (A := A) (R := 2*halfWidth m) X (by omega : 0<m)
    (by dsimp [A]; omega) le_rfl (by omega) (Or.inl rfl)
  change observedPrice X m _ = priceAt X m _ _ at hp
  rw [hc] at hp
  exact hp

theorem observed_limits {X : ℝ → ℝ} (hX : ContinuousAt X 1) :
    Tendsto (fun m => observedPrice X m (lastTime m)) atTop (𝓝 ((7/8:ℝ)*X 1)) ∧
    Tendsto (fun m => observedPrice X m (prevTime m)) atTop (𝓝 (X 1)) := by
  constructor
  · apply (lastPrice_limit hX).congr'
    filter_upwards [eventually_ge_atTop 2] with m hm using (observed_last_eq X hm).symm
  · apply (prevPrice_limit hX).congr'
    filter_upwards [eventually_ge_atTop 2] with m hm using (observed_prev_eq X hm).symm

def gridTime (m j : ℕ) : ℝ := (j:ℝ)*pseudoStep m

def kernelWeight (m j : ℕ) : ℝ :=
  triangle ((gridTime m j-(1-covBand m))/covBand m)/covBand m

/-- Raw diagonal of LLZ (2.8) at τ=1-h, with all N pseudo-grid returns and
both prices in each return computed by the original full fine-grid sum. -/
def rawDiagonal (X : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 (pseudoCount m+1), kernelWeight m j *
    (observedPrice X m (gridTime m j)-observedPrice X m (gridTime m (j-1)))^2

private theorem final_grid_times {m : ℕ} (hm : 2 ≤ m) :
    gridTime m (pseudoCount m) = lastTime m ∧
    gridTime m (pseudoCount m-1) = prevTime m := by
  have hN : 0<pseudoCount m := pow_pos (by omega) _
  have hp : (0:ℝ)<pseudoCount m := by exact_mod_cast hN
  have he : (pseudoCount m:ℝ)*pseudoStep m = lastTime m := by
    unfold pseudoStep
    field_simp
  refine ⟨he, ?_⟩
  unfold gridTime prevTime
  rw [Nat.cast_sub hN, Nat.cast_one, sub_mul, he, one_mul]

theorem last_return_le_raw {m : ℕ} (X : ℝ → ℝ) (hm : 2 ≤ m) :
    ((m:ℝ)/2)*(observedPrice X m (lastTime m)-observedPrice X m (prevTime m))^2 ≤
      rawDiagonal X m := by
  have hN : 0<pseudoCount m := pow_pos (by omega) _
  obtain ⟨hend,hprev⟩ := final_grid_times hm
  have hw : kernelWeight m (pseudoCount m) = (m:ℝ)/2 := by
    unfold kernelWeight
    rw [hend]
    apply concrete_weight
    exact_mod_cast (by omega : 1≤m)
  have hnonneg (j : ℕ) (_hj : j∈Finset.Ico 1 (pseudoCount m+1)) : 0 ≤
      kernelWeight m j * (observedPrice X m (gridTime m j)-
        observedPrice X m (gridTime m (j-1)))^2 := by
    apply mul_nonneg _ (sq_nonneg _)
    exact div_nonneg (le_max_left _ _) (by unfold covBand; positivity)
  have hs := Finset.single_le_sum hnonneg (a := pseudoCount m) (Finset.mem_Ico.mpr ⟨hN,by omega⟩)
  rw [hw, hend, hprev] at hs
  exact hs

theorem rawDiagonal_diverges {X : ℝ → ℝ} (hX : ContinuousAt X 1) (hx : X 1 ≠ 0) :
    Tendsto (rawDiagonal X) atTop atTop := by
  obtain ⟨hL,hP⟩ := observed_limits hX
  apply diagonal_diverges hx hL hP (weight := fun m : ℕ => (m:ℝ)/2)
  · simpa only [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos
        (by norm_num : 0 < (2:ℝ)⁻¹) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with m hm using last_return_le_raw X hm

/-- In a diagonal entry the POET shrinkage changes the raw value by at most
the threshold. Any eventually bounded change leaves this divergence intact. -/
theorem bounded_shrinkage_diverges {X : ℝ → ℝ} (hX : ContinuousAt X 1) (hx : X 1 ≠ 0)
    {estimate : ℕ → ℝ} {E : ℝ} (hE : ∀ᶠ m in atTop, |estimate m-rawDiagonal X m| ≤ E) :
    Tendsto estimate atTop atTop := by
  apply tendsto_atTop.mpr
  intro y
  filter_upwards [(rawDiagonal_diverges hX hx).eventually_ge_atTop (y+E), hE] with m hy he
  linarith [(abs_le.mp he).1]

private def clip (t : ℝ) := max 0 (min 1 t)

private theorem clip_mem (t : ℝ) : clip t ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clip_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : clip t = t := by
  rw [clip, min_eq_right ht.2, max_eq_right ht.1]

private theorem continuousAt_clip {X : ℝ → ℝ} (hX : ContinuousWithinAt X (Icc 0 1) 1) :
    ContinuousAt (X ∘ clip) 1 := by
  have h1 : clip 1 = 1 := by norm_num [clip]
  have hc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have h : Tendsto clip (𝓝 1) (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [h1] using hc.tendsto (1:ℝ),
      Eventually.of_forall clip_mem⟩
  change Tendsto (X ∘ clip) (𝓝 1) (𝓝 (X (clip 1)))
  rw [h1]
  exact (show Tendsto X (𝓝[Icc 0 1] 1) (𝓝 (X 1)) from hX).comp h

private theorem observed_clipped (X : ℝ → ℝ) (m : ℕ) (t : ℝ) :
    observedPrice (X ∘ clip) m t = observedPrice X m t := by
  unfold observedPrice
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hm := Finset.mem_Ico.mp hk
  have hn : (0:ℝ)<fineCount m := by exact_mod_cast (show 0<fineCount m by omega)
  have hk' : (k:ℝ)≤fineCount m := by exact_mod_cast (show k≤fineCount m by omega)
  have hx : (k:ℝ)*fineStep m ∈ Icc 0 1 := by
    unfold fineStep
    rw [← mul_div_assoc, mul_one]
    exact ⟨by positivity, (div_le_one hn).mpr hk'⟩
  rw [Function.comp_apply, clip_of_mem hx]

/-- The first-stage limits use only continuity from within the trading day. -/
theorem observed_limits_within {X : ℝ → ℝ} (hX : ContinuousWithinAt X (Icc 0 1) 1) :
    Tendsto (fun m => observedPrice X m (lastTime m)) atTop (𝓝 ((7/8:ℝ)*X 1)) ∧
    Tendsto (fun m => observedPrice X m (prevTime m)) atTop (𝓝 (X 1)) := by
  simpa only [observed_clipped, Function.comp_apply, clip_of_mem (right_mem_Icc.mpr
    (by norm_num : (0:ℝ) ≤ 1))] using observed_limits (continuousAt_clip hX)

theorem bounded_shrinkage_diverges_within {X : ℝ → ℝ} (hX : ContinuousWithinAt X (Icc 0 1) 1)
    (hx : X 1 ≠ 0) {estimate : ℕ → ℝ} {E : ℝ}
    (hE : ∀ᶠ m in atTop, |estimate m-rawDiagonal X m| ≤ E) :
    Tendsto estimate atTop atTop := by
  have hc : (X ∘ clip) 1 ≠ 0 := by simpa [clip] using hx
  apply bounded_shrinkage_diverges (continuousAt_clip hX) hc (E := E)
  simpa only [rawDiagonal, observed_clipped] using hE

/-- Exact POET diagonal algebra for any estimated common factor component.
Shrinkage is applied to the raw residual before adding the component back. -/
theorem poet_diagonal_diverges {X : ℝ → ℝ} (hX : ContinuousWithinAt X (Icc 0 1) 1)
    (hx : X 1 ≠ 0) (common : ℕ → ℝ) (shrink : ℕ → ℝ → ℝ) (ρ : ℕ → ℝ)
    (hshrink : ∀ m z, |shrink m z-z| ≤ ρ m) {E : ℝ} (hρ : ∀ᶠ m in atTop, ρ m ≤ E) :
    Tendsto (fun m => common m+shrink m (rawDiagonal X m-common m)) atTop atTop := by
  apply bounded_shrinkage_diverges_within hX hx (E := E)
  filter_upwards [hρ] with m hm
  rw [show common m+shrink m (rawDiagonal X m-common m)-rawDiagonal X m =
    shrink m (rawDiagonal X m-common m)-(rawDiagonal X m-common m) by ring]
  exact (hshrink _ _).trans hm

private theorem brownian_at_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ ω ∂P, ContinuousAt (fun t : ℝ => σ*B t.toNNReal ω) 1 ∧ σ*B (1:ℝ).toNNReal ω ≠ 0 := by
  have hLaw := hB.toIsPreBrownianReal.hasLaw_eval 1
  have hnon : ∀ᵐ ω ∂P, B 1 ω ≠ 0 := by
    apply ae_of_ae_map (p := fun x : ℝ => x ≠ 0) hLaw.aemeasurable
    rw [hLaw.map_eq]
    let _ := nullSingletonClass_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0)) one_ne_zero
    exact Measure.ae_ne _ _
  filter_upwards [hB.cont, hnon] with ω hc hn
  constructor
  · exact (continuous_const.mul (hc.comp continuous_real_toNNReal)).continuousAt
  · simpa using mul_ne_zero hσ hn

/-- The terminal law of a Brownian motion has no atom at zero. The scalar
√2 gives the variance-two marginal of the factor-plus-idiosyncratic model. -/
theorem brownian_diagonal_diverges_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (rawDiagonal (fun t : ℝ => σ*B t.toNNReal ω)) atTop atTop :=
  (brownian_at_close hB hσ).mono fun _ h => rawDiagonal_diverges h.1 h.2

/-- The common component and threshold may be data-dependent. Almost sure
eventual boundedness of the threshold is sufficient for this pathwise result. -/
theorem brownian_poet_diverges_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ : ℝ} (hσ : σ ≠ 0)
    (common ρ : Ω → ℕ → ℝ) (shrink : Ω → ℕ → ℝ → ℝ)
    (hshrink : ∀ ω m z, |shrink ω m z-z| ≤ ρ ω m)
    (hρ : ∀ᵐ ω ∂P, ∃ E : ℝ, ∀ᶠ m in atTop, ρ ω m ≤ E) :
    ∀ᵐ ω ∂P, Tendsto (fun m => common ω m+shrink ω m
      (rawDiagonal (fun t : ℝ => σ*B t.toNNReal ω) m-common ω m)) atTop atTop := by
  filter_upwards [brownian_at_close hB hσ, hρ] with ω hx hbound
  obtain ⟨E,he⟩ := hbound
  exact poet_diagonal_diverges hx.1.continuousWithinAt hx.2
    (common ω) (shrink ω) (ρ ω) (hshrink ω) he

end

end PoetFormal.EndogenousSpotEndpointPath
