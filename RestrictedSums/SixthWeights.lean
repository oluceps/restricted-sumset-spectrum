module

public import RestrictedSums.SixthRows
public import RestrictedSums.FifthWeights

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Sixth

open Finset Polynomial Fifth

variable {base next piece : Points} {items : List ℕ} {digit weight free pair : ℕ}

theorem convolution_three (first second : ℕ[X]) :
    (first * second).coeff 3 = first.coeff 0 * second.coeff 3 +
      first.coeff 1 * second.coeff 2 + first.coeff 2 * second.coeff 1 +
      first.coeff 3 * second.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ]

theorem convolution_six (first second : ℕ[X]) :
    (first * second).coeff 6 = first.coeff 0 * second.coeff 6 +
      first.coeff 1 * second.coeff 5 + first.coeff 2 * second.coeff 4 +
      first.coeff 3 * second.coeff 3 + first.coeff 4 * second.coeff 2 +
      first.coeff 5 * second.coeff 1 + first.coeff 6 * second.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ]

theorem triple_weight (size : piece.card = 14) (pairs : (sums 2 piece).card = 91)
    (third : (sums 3 piece).card + digit = 364)
    (product : series next = series base * series piece) (enough : 6 ≤ free) :
    paddedCard next (free - 6) 3 + digit = paddedCard base (free + 8) 3 := by
  rw [paddedCard, product, mul_comm (series base), mul_assoc,
    paddedCard, show free + 8 = 14 + (free - 6) by omega, pow_add, mul_left_comm (series base),
    convolution_three, convolution_three ((1 + X) ^ 14)]
  simp only [coeff_one_add_X_pow, Nat.cast_id, Nat.choose_zero_right, Nat.choose_one_right,
    coeff_series, card_sums_zero, sums_one, size, pairs, coeff_padded_zero, mul_one,
    show (14 : ℕ).choose 2 = 91 by decide, show (14 : ℕ).choose 3 = 364 by decide]
  omega

def shift (pair weight : ℕ) (values : Coefficients) :=
  ((pair : ℤ) - 10 * weight) * values.1 + weight * values.2.1 + values.2.2

theorem contribution (size : piece.card = 14) (counts : ∀ index,
    (sums index piece).card = paddedSize items index) (pairs : paddedSize items 2 = 91)
    (third : paddedSize items 3 + digit = 364) (product : series next = series base * series piece)
    (total : weight = base.card + free + 4) :
    (paddedCard next free 6 : ℤ) + digit * (paddedCard base (free + 8) 3 : ℤ) +
      shift (paddedCard base (free + 6) 2) weight (coefficients digit items) =
        paddedCard base (14 + free) 6 := by
  unfold paddedCard
  rw [product, mul_comm (series base), mul_assoc, pow_add, pow_add, pow_add,
    mul_left_comm (series base) ((1 + X) ^ 14),
    ← mul_assoc (series base) ((1 + X) ^ free), mul_comm _ ((1 + X) ^ 8),
    ← mul_assoc (series base) ((1 + X) ^ free), mul_comm _ ((1 + X) ^ 6),
    convolution_six, convolution_six ((1 + X) ^ 14), convolution_three ((1 + X) ^ 8),
    convolution_two ((1 + X) ^ 6)]
  have thirdEq : (paddedSize items 3 : ℤ) = 364 - digit := by omega
  simp only [coeff_series, card_sums_zero, sums_one, size, counts 2, counts 3, counts 4, counts 5,
    counts 6, pairs, coeff_one_add_X_pow, Nat.cast_id, Nat.choose_zero_right, Nat.choose_one_right,
    coeff_padded_zero, coeff_padded_one, show (6 : ℕ).choose 2 = 15 by decide,
    show (8 : ℕ).choose 2 = 28 by decide, show (8 : ℕ).choose 3 = 56 by decide,
    show (14 : ℕ).choose 2 = 91 by decide, show (14 : ℕ).choose 3 = 364 by decide,
    show (14 : ℕ).choose 4 = 1001 by decide, show (14 : ℕ).choose 5 = 2002 by decide,
    show (14 : ℕ).choose 6 = 3003 by decide, shift, coefficients, total]
  push_cast
  rw [thirdEq]
  ring

theorem shift_mono {left right : Coefficients} (large : 10 * weight ≤ pair)
    (first : left.1 ≤ right.1) (second : left.2.1 ≤ right.2.1) (third : left.2.2 ≤ right.2.2) :
    shift pair weight left ≤ shift pair weight right :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left first (by omega))
    (mul_le_mul_of_nonneg_left second (by omega))) third

theorem choose_row {row : List (List ℕ)} {high : Coefficients} {prev : ℤ × ℤ}
    {gap target room : ℤ} (large : 35 ≤ weight) (many : 10 * weight ≤ pair)
    (enough : 7 * (pair : ℤ) + 22 * weight + 17 ≤ room)
    (basic : rowCheck digit row prev gap = true) (extra : inspectRow digit row high = true)
    (start : shift pair weight high ≤ target)
    (entry : high = (0, 0, 0) ∨
      shift pair weight high + room < target + (7 * pair + 22 * weight + 17 : ℤ))
    (stop : target ≤ 27 * pair + room) :
    ∃ items : List ℕ, items.Nodup ∧ items.length ≤ 14 ∧ paddedSize items 2 = 91 ∧
      paddedSize items 3 + digit = 364 ∧ shift pair weight (coefficients digit items) ≤ target ∧
      target ≤ shift pair weight (coefficients digit items) + room := by
  induction row generalizing prev high gap with
  | nil =>
    rw [inspectRow, decide_eq_true_eq] at extra
    rcases entry with rfl | before
    · norm_num at extra
    have lower := shift_mono (weight := weight) (left := (34, 365, -64)) (right := high)
      many extra.1 extra.2.1 extra.2.2
    unfold shift at lower before
    dsimp only at lower
    linarith
  | cons items rest ih =>
    rw [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at basic
    rw [inspectRow, Bool.and_eq_true, decide_eq_true_eq] at extra
    obtain ⟨⟨distinct, few, pairs, third, _, _⟩, later⟩ := basic
    obtain ⟨⟨first, second, last⟩, more⟩ := extra
    have small := (shift_mono (weight := weight) many first second last).trans start
    by_cases fits : target ≤ shift pair weight (coefficients digit items) + room
    · exact ⟨items, distinct, few, pairs, third, small, fits⟩
    refine ih later more ?_ (.inr ?_) <;> simp only [shift] at fits ⊢ <;> linarith

end RestrictedSums.Chain.Sixth
