import PoetFormal.CantorWindow

/-! # Absorption for the constructed gap and clipping schedules

Only one root parameter restriction is assumed. The envelopes at every node
and their common decay exponent are derived from the actual integer gaps.
-/

namespace PoetFormal
noncomputable section

def cantorWindowCoefficient (q c r ct : ℝ) : ℝ :=
  min (c * (1 / 2 : ℝ) ^ r / 8) (ct * (q / 2) ^ r / 8)

theorem cantorWindowCoefficient_pos {q c ct : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hct : 0 < ct) (r : ℝ) : 0 < cantorWindowCoefficient q c r ct := by
  unfold cantorWindowCoefficient
  apply lt_min <;> positivity

theorem geometricCantor_next_tail_lower {q r rt : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt)
    (A depth j : ℕ) :
    (q / 2) ^ r * (cantorGapTarget q A depth j) ^ r ≤
      (geometricCantorClipLevel q r rt A depth (j + 1)) ^ rt := by
  rw [geometricCantorClipLevel_tail_power hq0 hq1 hrt]
  rw [← Real.mul_rpow (by positivity : 0 ≤ q / 2)
    (cantorGapTarget_nonneg hq0 hq1 A depth j)]
  apply Real.rpow_le_rpow (mul_nonneg (by positivity)
    (cantorGapTarget_nonneg hq0 hq1 A depth j)) _ hr.le
  linarith [cantorGapTarget_step_lower hq1 A depth j]

theorem geometricCantor_separation_power_lower {q r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) {A depth : ℕ}
    (hbase : 2 ≤ cantorGapScale q * A / (2 : ℝ) ^ depth) (j : ℕ) :
    (1 / 2 : ℝ) ^ r * (cantorGapTarget q A depth j) ^ r ≤
      (geometricCantorGap q A depth j + 1 : ℕ) ^ r := by
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (cantorGapTarget_nonneg hq0 hq1 A depth j)]
  apply Real.rpow_le_rpow (mul_nonneg (by norm_num)
    (cantorGapTarget_nonneg hq0 hq1 A depth j)) _ hr.le
  have h := geometricCantorGap_lower hq0 hq1 hbase j
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

theorem geometricCantor_node_envelopes {q c r ct rt t : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hr : 0 < r)
    (hct : 0 < ct) (hrt : 0 < rt) {A depth : ℕ} (hA : 0 < A)
    (hbase : 2 ≤ cantorGapScale q * A / (2 : ℝ) ^ depth)
    (he : (q / 2) ^ (r / rt - r) ≤ 2)
    (ht : |t| * cantorWindowConstant q r rt * (A : ℝ) ^ (1 + r / rt - r) ≤
      cantorWindowCoefficient q c r ct) {j : ℕ} (hj : j < depth) :
    let n := cantorCount (cantorLeafSize A (geometricCantorGap q A depth) depth) (depth - (j + 1))
    let M := geometricCantorClipLevel q r rt A depth
    (|t| * (n * (2 * M j)) ≤ ct * M (j + 1) ^ rt / 4) ∧
      (4 * |t| * n * M j ≤ c * (geometricCantorGap q A depth j + 1 : ℕ) ^ r / 2) := by
  dsimp only
  let n := cantorCount (cantorLeafSize A (geometricCantorGap q A depth) depth) (depth - (j + 1))
  let M := geometricCantorClipLevel q r rt A depth
  let G := cantorGapTarget q A depth j
  have hG : 0 ≤ G ^ r := Real.rpow_nonneg (cantorGapTarget_nonneg hq0.le hq1 A depth j) r
  have henv := geometricCantor_child_envelope hq0 hq1 hr hrt hA (by linarith) he hj
  have hprod : |t| * (n * M j) ≤ cantorWindowCoefficient q c r ct * G ^ r := by
    calc
      _ ≤ |t| * (cantorWindowConstant q r rt * (A : ℝ) ^ (1 + r / rt - r) * G ^ r) :=
        mul_le_mul_of_nonneg_left henv (abs_nonneg t)
      _ = (|t| * cantorWindowConstant q r rt * (A : ℝ) ^ (1 + r / rt - r)) * G ^ r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht hG
  have htail := geometricCantor_next_tail_lower hq0.le hq1 hr hrt A depth j
  have hsep := geometricCantor_separation_power_lower hq0.le hq1 hr hbase j
  change (q / 2) ^ r * G ^ r ≤ M (j + 1) ^ rt at htail
  change (1 / 2 : ℝ) ^ r * G ^ r ≤ _ at hsep
  have htcoef := mul_le_mul_of_nonneg_right
    (min_le_right (c * (1 / 2 : ℝ) ^ r / 8) (ct * (q / 2) ^ r / 8)) hG
  have hscoef := mul_le_mul_of_nonneg_right
    (min_le_left (c * (1 / 2 : ℝ) ^ r / 8) (ct * (q / 2) ^ r / 8)) hG
  change cantorWindowCoefficient q c r ct * G ^ r ≤ _ at htcoef hscoef
  have htail' := mul_le_mul_of_nonneg_left htail hct.le
  have hsep' := mul_le_mul_of_nonneg_left hsep hc.le
  change (|t| * (n * (2 * M j)) ≤ ct * M (j + 1) ^ rt / 4) ∧ _
  constructor <;> nlinarith only [hprod, htcoef, hscoef, htail', hsep']

def cantorDecayExponent (q c r ct : ℝ) (A depth : ℕ) : ℝ :=
  min (ct * (1 + cantorGapScale q * A / (2 : ℝ) ^ depth) ^ r / 4)
    (c * (cantorGapScale q * A / (2 : ℝ) ^ depth / 2) ^ r / 2)

theorem cantorDecayExponent_pos {q c ct : ℝ} (hq : q < 1) (hc : 0 < c)
    (hct : 0 < ct) (r : ℝ) {A : ℕ} (hA : 0 < A) (depth : ℕ) :
    0 < cantorDecayExponent q c r ct A depth := by
  have hρ := cantorGapScale_pos hq
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  unfold cantorDecayExponent
  apply lt_min <;> positivity

theorem geometricCantor_decay_bounds {q c r ct rt : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : 0 < c) (hr : 0 < r)
    (hct : 0 < ct) (hrt : 0 < rt) {A depth : ℕ}
    (hbase : 2 ≤ cantorGapScale q * A / (2 : ℝ) ^ depth) (j : ℕ) :
    (cantorDecayExponent q c r ct A depth ≤
      ct * (geometricCantorClipLevel q r rt A depth (j + 1)) ^ rt / 4) ∧
    (cantorDecayExponent q c r ct A depth ≤
      c * (geometricCantorGap q A depth j + 1 : ℕ) ^ r / 2) := by
  have hb := cantorGapTarget_baseline_le hq0 hq1 A depth (j + 1)
  have hb' := cantorGapTarget_baseline_le hq0 hq1 A depth j
  have hg := geometricCantorGap_lower hq0 hq1 hbase j
  constructor
  · apply (min_le_left _ _).trans
    rw [geometricCantorClipLevel_tail_power hq0 hq1 hrt]
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 4)
    apply mul_le_mul_of_nonneg_left _ hct.le
    exact Real.rpow_le_rpow (by linarith) (by linarith) hr.le
  · apply (min_le_right _ _).trans
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.rpow_le_rpow (by linarith) _ hr.le
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

theorem geometricCantor_accumulated_absorbed {q c r ct rt t : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hr : 0 < r)
    (hct : 0 < ct) (hrt : 0 < rt) {A depth : ℕ} (hA : 0 < A)
    (hbase : 2 ≤ cantorGapScale q * A / (2 : ℝ) ^ depth)
    (he : (q / 2) ^ (r / rt - r) ≤ 2)
    (ht : |t| * cantorWindowConstant q r rt * (A : ℝ) ^ (1 + r / rt - r) ≤
      cantorWindowCoefficient q c r ct) :
    let gap := geometricCantorGap q A depth
    let leaf := cantorLeafSize A gap depth
    let M := geometricCantorClipLevel q r rt A depth
    cantorAccumulatedError leaf gap M c r ct rt t depth ≤
      8 * t ^ 2 * (cantorCount leaf depth : ℝ) ^ 2 *
        (M 0 * tailL4Budget ct rt + M 0 ^ 2) * Real.exp (-cantorDecayExponent q c r ct A depth) := by
  dsimp only
  have hp := geometricCantorClipLevel_pos hq0.le hq1 r rt A depth
  have hm := geometricCantorClipLevel_antitone hq0.le hq1 hr hrt A depth
  have hen (j : ℕ) (hj : j < depth) := geometricCantor_node_envelopes hq0 hq1 hc hr hct hrt hA hbase he ht hj
  have hdec := geometricCantor_decay_bounds hq0.le hq1 hc hr hct hrt hbase
  apply cantorAccumulatedError_absorbed _ _ _ _ (hp 0).le
    (fun j _ => ⟨(hp j).le, hm (Nat.zero_le j)⟩)
    (fun j hj => (hen j hj).1) (fun j hj => (hen j hj).2)
    (fun j _ => (hdec j).1) (fun j _ => (hdec j).2)

theorem cantor_root_window {q r rt c ct t : ℝ} (hq : q < 1) {A : ℕ} (hA : 0 < A)
    (ht : |t| ≤ (cantorWindowCoefficient q c r ct / cantorWindowConstant q r rt) *
      (A : ℝ) ^ (r - 1 - r / rt)) :
    |t| * cantorWindowConstant q r rt * (A : ℝ) ^ (1 + r / rt - r) ≤
      cantorWindowCoefficient q c r ct := by
  have hK := cantorWindowConstant_pos hq r rt
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  calc
    _ ≤ ((cantorWindowCoefficient q c r ct / cantorWindowConstant q r rt) *
        (A : ℝ) ^ (r - 1 - r / rt)) * cantorWindowConstant q r rt *
        (A : ℝ) ^ (1 + r / rt - r) := by gcongr
    _ = _ := by
      calc
        _ = (cantorWindowCoefficient q c r ct / cantorWindowConstant q r rt *
          cantorWindowConstant q r rt) *
          ((A : ℝ) ^ (r - 1 - r / rt) * (A : ℝ) ^ (1 + r / rt - r)) := by ring
        _ = _ := by
          rw [div_mul_cancel₀ _ hK.ne', ← Real.rpow_add hAr,
            show r - 1 - r / rt + (1 + r / rt - r) = 0 by ring,
            Real.rpow_zero, mul_one]

end
end PoetFormal
