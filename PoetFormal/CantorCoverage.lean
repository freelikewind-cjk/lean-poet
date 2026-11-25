import PoetFormal.FiniteCantorSelection

/-! # Exact coverage by successive Cantor extractions

The depth schedule is explicit. Each valid extraction halves the remainder;
the sum over all extracted pieces and the terminal remainder is exactly the
original sum. Combining their Laplace transforms remains a separate step.
-/

namespace PoetFormal
noncomputable section

def cantorRemainder (s : Finset ℤ) (q : ℝ) (depths : ℕ → ℕ) : ℕ → Finset ℤ
  | 0 => s
  | j + 1 => cantorRemainder s q depths j \
      finiteCantorSubset (cantorRemainder s q depths j) q (depths j)

def cantorPiece (s : Finset ℤ) (q : ℝ) (depths : ℕ → ℕ) (j : ℕ) : Finset ℤ :=
  finiteCantorSubset (cantorRemainder s q depths j) q (depths j)

theorem cantorRemainder_antitone (s : Finset ℤ) (q : ℝ) (depths : ℕ → ℕ) :
    Antitone (cantorRemainder s q depths) := by
  apply antitone_nat_of_succ_le
  intro j
  exact Finset.sdiff_subset

theorem cantorRemainder_subset (s : Finset ℤ) (q : ℝ) (depths : ℕ → ℕ) (j : ℕ) :
    cantorRemainder s q depths j ⊆ s := cantorRemainder_antitone s q depths (Nat.zero_le j)

theorem cantorPiece_subset_remainder {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (depths : ℕ → ℕ) (j : ℕ) :
    cantorPiece s q depths j ⊆ cantorRemainder s q depths j :=
  finiteCantorSubset_subset hq0 hq1 _ _

theorem cantorPieces_disjoint {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (depths : ℕ → ℕ) {i j : ℕ} (hij : i < j) :
    Disjoint (cantorPiece s q depths i) (cantorPiece s q depths j) := by
  apply Finset.disjoint_left.mpr
  intro z hzi hzj
  have hrem := cantorPiece_subset_remainder hq0 hq1 s depths j hzj
  have hnext := cantorRemainder_antitone s q depths (show i + 1 ≤ j by omega) hrem
  exact (Finset.mem_sdiff.mp hnext).2 hzi

theorem cantorPiece_disjoint_terminal (s : Finset ℤ) (q : ℝ) (depths : ℕ → ℕ)
    {i k : ℕ} (hik : i < k) :
    Disjoint (cantorPiece s q depths i) (cantorRemainder s q depths k) := by
  apply Finset.disjoint_left.mpr
  intro z hzi hzk
  have hnext := cantorRemainder_antitone s q depths (show i + 1 ≤ k by omega) hzk
  exact (Finset.mem_sdiff.mp hnext).2 hzi

theorem cantorRemainder_step_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (depths : ℕ → ℕ) (j : ℕ)
    (hvalid : 4 * 2 ^ depths j ≤ (cantorRemainder s q depths j).card) :
    (cantorRemainder s q depths (j + 1)).card ≤ (cantorRemainder s q depths j).card / 2 :=
  finiteCantorSubset_complement_half hq0 hq1 _ hvalid

theorem cantorRemainder_card_step {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (depths : ℕ → ℕ) (j : ℕ) :
    (cantorRemainder s q depths (j + 1)).card =
      (cantorRemainder s q depths j).card -
        cantorCount (cantorLeafSize (cantorRemainder s q depths j).card
          (geometricCantorGap q (cantorRemainder s q depths j).card (depths j)) (depths j)) (depths j) := by
  rw [cantorRemainder, Finset.card_sdiff_of_subset (finiteCantorSubset_subset hq0 hq1 _ _),
    finiteCantorSubset_card]

theorem cantorRemainder_card_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (depths : ℕ → ℕ) (k : ℕ)
    (hvalid : ∀ j < k, 4 * 2 ^ depths j ≤ (cantorRemainder s q depths j).card) :
    (cantorRemainder s q depths k).card ≤ s.card / 2 ^ k := by
  induction k with
  | zero => simp only [cantorRemainder, pow_zero, Nat.div_one, le_refl]
  | succ k ih =>
    have hprev := ih (fun j hj => hvalid j (by omega))
    have hstep := cantorRemainder_step_half hq0 hq1 s depths k (hvalid k (by omega))
    exact hstep.trans (by simpa only [Nat.div_div_eq_div_mul, pow_succ] using Nat.div_le_div_right (c := 2) hprev)

theorem cantorCoverage_sum {M : Type*} [AddCommMonoid M]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (s : Finset ℤ) (depths : ℕ → ℕ)
    (k : ℕ) (f : ℤ → M) :
    ∑ z ∈ s, f z = (∑ j ∈ Finset.range k, ∑ z ∈ cantorPiece s q depths j, f z) +
      ∑ z ∈ cantorRemainder s q depths k, f z := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, cantorRemainder]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hs := finiteCantorSubset_sum_split hq0 hq1 (cantorRemainder s q depths k) (depths k) f
    calc
      _ = (∑ j ∈ Finset.range k, ∑ z ∈ cantorPiece s q depths j, f z) +
          ∑ z ∈ cantorRemainder s q depths k, f z := ih
      _ = _ := by rw [hs, ← add_assoc]; rfl

theorem cantorCoverage_card {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (depths : ℕ → ℕ) (k : ℕ) :
    s.card = (∑ j ∈ Finset.range k, (cantorPiece s q depths j).card) +
      (cantorRemainder s q depths k).card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
    cantorCoverage_sum hq0 hq1 s depths k (fun _ => (1 : ℕ))

end
end PoetFormal
