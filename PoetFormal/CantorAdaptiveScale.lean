import PoetFormal.CantorCoverage

/-! # Adjacent actual remainder and clipping scales

Positive-depth extractions leave at least the root gap. Together with the
half-retention estimate this controls both sides of the next sample size.
The root clipping levels decrease even when the chosen depths change.
-/

namespace PoetFormal
noncomputable section

theorem cantorGapTarget_root_bounds {q : ℝ} (hq : q < 1) (A d : ℕ) :
    cantorGapScale q * A ≤ cantorGapTarget q A d 0 ∧
      cantorGapTarget q A d 0 ≤ 2 * cantorGapScale q * A := by
  have hs := (cantorGapScale_pos hq).le
  have hp : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hi : ((2 : ℝ) ^ d)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_one (by positivity)).mpr hp
  have hi0 : 0 ≤ ((2 : ℝ) ^ d)⁻¹ := by positivity
  have hA : 0 ≤ cantorGapScale q * A := mul_nonneg hs (Nat.cast_nonneg A)
  unfold cantorGapTarget
  simp only [pow_zero]
  constructor <;> nlinarith [mul_nonneg hA hi0, mul_le_mul_of_nonneg_left hi hA]

theorem cantorGapTarget_root_le_of_half {q : ℝ} (hq : q < 1)
    {A B : ℕ} (hhalf : 2 * B ≤ A) (d e : ℕ) :
    cantorGapTarget q B e 0 ≤ cantorGapTarget q A d 0 := by
  have hh : (2 : ℝ) * B ≤ A := by exact_mod_cast hhalf
  have h := mul_le_mul_of_nonneg_left hh (cantorGapScale_pos hq).le
  have hA := cantorGapTarget_root_bounds hq A d
  have hB := cantorGapTarget_root_bounds hq B e
  nlinarith only [h, hA.1, hB.2]

theorem geometricCantorClipLevel_root_le_of_half {q r rt : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt)
    {A B : ℕ} (hhalf : 2 * B ≤ A) (d e : ℕ) :
    geometricCantorClipLevel q r rt B e 0 ≤ geometricCantorClipLevel q r rt A d 0 := by
  apply Real.rpow_le_rpow
  · linarith [cantorGapTarget_nonneg hq0 hq1 B e 0]
  · exact add_le_add (le_refl _) (cantorGapTarget_root_le_of_half hq1 hhalf d e)
  · exact (div_pos hr hrt).le

theorem finiteCantorSubset_complement_root_gap {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {d : ℕ} (hd : 0 < d) :
    geometricCantorGap q s.card d 0 ≤ (s \ finiteCantorSubset s q d).card := by
  have hspan := geometricCantor_span_le hq0 hq1 s.card d
  rw [cantorSpan_eq] at hspan
  have hmass : geometricCantorGap q s.card d 0 ≤
      cantorGapMass (geometricCantorGap q s.card d) d := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [cantorGapMass_succ]
    omega
  rw [Finset.card_sdiff_of_subset (finiteCantorSubset_subset hq0 hq1 s d),
    finiteCantorSubset_card]
  omega

theorem finiteCantorSubset_complement_lower {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {d : ℕ} (hd : 0 < d)
    (hb : 2 ≤ cantorGapScale q * s.card / (2 : ℝ) ^ d) :
    cantorGapScale q * s.card / 2 ≤ ((s \ finiteCantorSubset s q d).card : ℝ) := by
  have hroot := (cantorGapTarget_root_bounds hq1 s.card d).1
  have hgap := geometricCantorGap_lower hq0 hq1 hb 0
  have hrem : (geometricCantorGap q s.card d 0 : ℝ) ≤
      ((s \ finiteCantorSubset s q d).card : ℝ) := by
    exact_mod_cast finiteCantorSubset_complement_root_gap hq0 hq1 s hd
  linarith

theorem geometricCantorClipLevel_previous_bound {q r rt : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt)
    (s : Finset ℤ) {d : ℕ} (hd : 0 < d)
    (hb : 2 ≤ cantorGapScale q * s.card / (2 : ℝ) ^ d) :
    geometricCantorClipLevel q r rt s.card d 0 ≤
      (1 + 4 * ((s \ finiteCantorSubset s q d).card : ℝ)) ^ (r / rt) := by
  apply Real.rpow_le_rpow
  · linarith [cantorGapTarget_nonneg hq0 hq1 s.card d 0]
  · have hu := (cantorGapTarget_root_bounds hq1 s.card d).2
    have hl := finiteCantorSubset_complement_lower hq0 hq1 s hd hb
    linarith
  · exact (div_pos hr hrt).le

theorem cantorRemainder_root_clip_step {q r rt : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt)
    (s : Finset ℤ) (depths : ℕ → ℕ) (j : ℕ)
    (hvalid : 4 * 2 ^ depths j ≤ (cantorRemainder s q depths j).card) :
    geometricCantorClipLevel q r rt (cantorRemainder s q depths (j + 1)).card (depths (j + 1)) 0 ≤
      geometricCantorClipLevel q r rt (cantorRemainder s q depths j).card (depths j) 0 := by
  apply geometricCantorClipLevel_root_le_of_half hq0 hq1 hr hrt
  have h := cantorRemainder_step_half hq0 hq1 s depths j hvalid
  omega

end
end PoetFormal
