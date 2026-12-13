module

public import RestrictedSums.Octet

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

variable {base : Points} {extra rank factor : ℕ}

theorem free_deletion (base : Points) (free rank : ℕ) :
    ((rank : ℤ) + 1) * padded base free (rank + 1) + rank * padded base free rank ≤
      free * padded base free rank + base.card * padded base (free + 1) rank := by
  induction free generalizing rank with
  | zero =>
    cases rank with
    | zero => simp [padded, sums_one, card_sums_zero]
    | succ rank =>
      have first := Int.ofNat_le.mpr (deletion_bound base rank)
      have next := Int.ofNat_le.mpr (deletion_bound base (rank + 1))
      rw [padded_step]
      simp only [padded, profile_zero, Nat.cast_zero, zero_mul, zero_add]
      push_cast at first next ⊢
      linarith
  | succ free ih =>
    cases rank with
    | zero =>
      simp only [Nat.zero_add, ← padded_coeff, coeff_padded_one, coeff_padded_zero]
      push_cast
      linarith
    | succ rank =>
      have lower := ih rank
      have upper := ih (rank + 1)
      rw [padded_step base (free + 1), padded_step base free (rank + 1),
        padded_step base free rank, Nat.cast_succ, Nat.cast_succ]
      rw [padded_step] at upper
      push_cast at upper
      linarith

theorem previous_free (base : Points) (free rank : ℕ) (enough : rank ≤ free) :
    ((rank : ℤ) + 1) * ((free : ℤ) + 1 - rank) * padded base (free + 2) (rank + 1) ≤
      (((free : ℤ) + 1) * ((free : ℤ) + 1 - rank) +
        ((base.card : ℤ) + rank + 1) * ((free : ℤ) + 1)) * padded base free rank := by
  have high := mul_le_mul_of_nonneg_left (free_deletion base free rank)
    (show 0 ≤ (free : ℤ) + 1 - rank by omega)
  have low := mul_le_mul_of_nonneg_left (padded_growth base free rank)
    (show 0 ≤ (base.card : ℤ) + rank + 1 by omega)
  rw [padded_step, padded_step]
  linarith

theorem ratio_free_scaled
    (bound : ((base.card : ℤ) + rank + 1) * rank ≤
      ((factor : ℤ) - (base.card + extra + 3 * (rank : ℤ) + 2)) *
        ((rank : ℤ) + extra + 1)) :
    (rank + 1) * compactWeight base extra (rank + 1) ≤ factor * compactWeight base extra rank := by
  let free := 2 * rank + extra
  have count : (free : ℤ) = 2 * (rank : ℤ) + extra := by unfold free; omega
  have control : ((free : ℤ) + 1) * ((free : ℤ) + 1 - rank) +
      ((base.card : ℤ) + rank + 1) * ((free : ℤ) + 1) ≤
      ((free : ℤ) + 1 - rank) * factor := by
    rw [count]
    linarith
  have result : ((rank : ℤ) + 1) * padded base (free + 2) (rank + 1) ≤
      (factor : ℤ) * padded base free rank := by
    apply le_of_mul_le_mul_left _ (show 0 < (free : ℤ) + 1 - rank by omega)
    rw [← mul_assoc, mul_comm _ ((rank : ℤ) + 1), ← mul_assoc]
    exact (previous_free base free rank (by omega)).trans
      (mul_le_mul_of_nonneg_right control (by rw [← padded_coeff]; omega))
  rw [← padded_coeff, ← padded_coeff] at result
  unfold compactWeight paddedCard
  rw [show 2 * (rank + 1) + extra = free + 2 by omega]
  exact_mod_cast result

theorem ratio_free
    (bound : ((base.card : ℤ) + rank + 1) * rank ≤
      (((rank : ℤ) + 1) * factor - (base.card + extra + 3 * (rank : ℤ) + 2)) *
        ((rank : ℤ) + extra + 1)) :
    compactWeight base extra (rank + 1) ≤ factor * compactWeight base extra rank := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos rank)
  rw [← mul_assoc]
  apply ratio_free_scaled
  push_cast
  exact bound

theorem ratio_four_scaled (few : base.card ≤ extra) (rank : ℕ) :
    (rank + 1) * compactWeight base extra (rank + 1) ≤
      (base.card + extra + 4 * rank + 2) * compactWeight base extra rank := by
  apply ratio_free_scaled
  push_cast
  rw [mul_comm]
  exact mul_le_mul (by omega) (by omega) (by omega) (by omega)

theorem ratio_four (few : base.card ≤ extra)
    (bound : base.card + extra + 4 * rank + 2 ≤ (rank + 1) * factor) :
    compactWeight base extra (rank + 1) ≤ factor * compactWeight base extra rank := by
  have allowance : (rank : ℤ) ≤
      ((rank : ℤ) + 1) * factor - (base.card + extra + 3 * (rank : ℤ) + 2) := by
    have scaled := Int.ofNat_le.mpr bound
    push_cast at scaled
    omega
  apply ratio_free
  rw [mul_comm]
  exact mul_le_mul allowance (by omega) (by omega) (by omega)

end RestrictedSums.Chain
