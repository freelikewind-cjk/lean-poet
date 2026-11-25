import PoetFormal.CantorAdaptiveScale
import PoetFormal.CantorDepthSelection

/-! # A finite, automatically chosen Cantor extraction schedule

Each depth is computed from the actual remainder. Stop at the first remainder
of size at most B. The construction has no assumed per-step depth budgets.
-/

namespace PoetFormal
noncomputable section

def scaledCantorRemainder (s : Finset ℤ) (q : ℝ) (B : ℕ) (hB : 0 < B) : ℕ → Finset ℤ
  | 0 => s
  | j + 1 => let R := scaledCantorRemainder s q B hB j
      R \ finiteCantorSubset R q (cantorDepthAtScale R.card B hB)

def scaledCantorDepths (s : Finset ℤ) (q : ℝ) (B : ℕ) (hB : 0 < B) (j : ℕ) : ℕ :=
  cantorDepthAtScale (scaledCantorRemainder s q B hB j).card B hB

theorem scaledCantorRemainder_eq (s : Finset ℤ) (q : ℝ) (B : ℕ) (hB : 0 < B) (j : ℕ) :
    scaledCantorRemainder s q B hB j = cantorRemainder s q (scaledCantorDepths s q B hB) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [cantorRemainder, ← ih]
    rfl

theorem scaledCantorRemainder_antitone (s : Finset ℤ) (q : ℝ) (B : ℕ) (hB : 0 < B) :
    Antitone (scaledCantorRemainder s q B hB) := by
  intro i j hij
  rw [scaledCantorRemainder_eq, scaledCantorRemainder_eq]
  exact cantorRemainder_antitone s q _ hij

theorem scaledCantorDepths_antitone (s : Finset ℤ) (q : ℝ) (B : ℕ) (hB : 0 < B) :
    Antitone (scaledCantorDepths s q B hB) := by
  intro i j hij
  apply cantorDepthAtScale_mono
  exact Finset.card_le_card (scaledCantorRemainder_antitone s q B hB hij)

theorem scaledCantor_budget {q : ℝ} (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B)
    {j : ℕ} (hj : B < (scaledCantorRemainder s q B (by omega) j).card) :
    4 * 2 ^ scaledCantorDepths s q B (by omega) j ≤
      (cantorRemainder s q (scaledCantorDepths s q B (by omega)) j).card := by
  rw [← scaledCantorRemainder_eq]
  exact cantorDepthAtScale_budget hB hj

theorem scaledCantor_exists_stop {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) :
    ∃ k, (scaledCantorRemainder s q B (by omega) k).card ≤ B := by
  by_contra hn
  have hlarge (j : ℕ) : B < (scaledCantorRemainder s q B (by omega) j).card := by
    by_contra hj
    exact hn ⟨j, by omega⟩
  have hb := cantorRemainder_card_le hq0 hq1 s (scaledCantorDepths s q B (by omega)) s.card
    (fun j _ => scaledCantor_budget s hB (hlarge j))
  rw [← scaledCantorRemainder_eq, Nat.div_eq_of_lt Nat.lt_two_pow_self] at hb
  have hh := hlarge s.card
  omega

def scaledCantorStop {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) : ℕ :=
  Nat.find (scaledCantor_exists_stop hq0 hq1 s hB)

theorem scaledCantorStop_spec {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) :
    (scaledCantorRemainder s q B (by omega) (scaledCantorStop hq0 hq1 s hB)).card ≤ B :=
  Nat.find_spec (scaledCantor_exists_stop hq0 hq1 s hB)

theorem scaledCantorStop_before {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) {j : ℕ} (hj : j < scaledCantorStop hq0 hq1 s hB) :
    B < (scaledCantorRemainder s q B (by omega) j).card :=
  Nat.lt_of_not_ge (Nat.find_min (scaledCantor_exists_stop hq0 hq1 s hB) hj)

theorem scaledCantorStop_budget {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) {j : ℕ} (hj : j < scaledCantorStop hq0 hq1 s hB) :
    4 * 2 ^ scaledCantorDepths s q B (by omega) j ≤
      (cantorRemainder s q (scaledCantorDepths s q B (by omega)) j).card :=
  scaledCantor_budget s hB (scaledCantorStop_before hq0 hq1 s hB hj)

theorem scaledCantorStop_card_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) {j : ℕ} (hj : j ≤ scaledCantorStop hq0 hq1 s hB) :
    (scaledCantorRemainder s q B (by omega) j).card ≤ s.card / 2 ^ j := by
  rw [scaledCantorRemainder_eq]
  exact cantorRemainder_card_le hq0 hq1 s _ j
    (fun i hi => scaledCantorStop_budget hq0 hq1 s hB (hi.trans_le hj))

theorem scaledCantorStop_le_depth {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) :
    scaledCantorStop hq0 hq1 s hB ≤ cantorDepthAtScale s.card B (by omega) := by
  by_contra hn
  have hd : cantorDepthAtScale s.card B (by omega) < scaledCantorStop hq0 hq1 s hB := by omega
  have hlarge := scaledCantorStop_before hq0 hq1 s hB hd
  have hbound := scaledCantorStop_card_bound hq0 hq1 s hB hd.le
  have hratio : s.card / 2 ^ cantorDepthAtScale s.card B (by omega) ≤ B :=
    Nat.div_le_of_le_mul (by simpa only [mul_comm] using cantorDepthAtScale_spec s.card B (by omega))
  omega

theorem scaledCantorStop_baseline {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    {j : ℕ} (hj : j < scaledCantorStop hq0 hq1 s hB) :
    2 ≤ cantorGapScale q * (scaledCantorRemainder s q B (by omega) j).card /
      (2 : ℝ) ^ scaledCantorDepths s q B (by omega) j :=
  cantorDepthAtScale_baseline hq1 (by omega) (scaledCantorStop_before hq0 hq1 s hB hj) hscale

theorem scaledCantorStop_adjacent_lower {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    {j : ℕ} (hj : j < scaledCantorStop hq0 hq1 s hB) :
    cantorGapScale q * (scaledCantorRemainder s q B (by omega) j).card / 2 ≤
      ((scaledCantorRemainder s q B (by omega) (j + 1)).card : ℝ) := by
  exact finiteCantorSubset_complement_lower hq0 hq1 _
    (cantorDepthAtScale_pos (by omega) (scaledCantorStop_before hq0 hq1 s hB hj))
    (scaledCantorStop_baseline hq0 hq1 s hB hscale hj)

end
end PoetFormal
