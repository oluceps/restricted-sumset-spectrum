module

public import RestrictedSums.FifthRows
public import RestrictedSums.UnitTail

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Fifth

open Finset Polynomial

variable {base next piece : Points} {items : List ℕ} {digit weight free : ℕ}

theorem realize (distinct : items.Nodup) (few : items.length ≤ 14) :
    ∃ piece : Points, piece.card = 14 ∧ ∀ index, (sums index piece).card = paddedSize items index := by
  let core := items.toFinset.image Int.ofNat
  have count : core.card = items.length := by
    unfold core
    rw [card_image_of_injective _ Int.ofNat_injective, List.toFinset_card_of_nodup distinct]
  have nonneg : ∀ value ∈ core, 0 ≤ value := by
    intro value member
    obtain ⟨item, _, rfl⟩ := mem_image.mp member
    exact Int.natCast_nonneg _
  obtain ⟨piece, _, size, _, coeffs⟩ := exists_padded_profile core nonneg (14 - items.length)
  refine ⟨piece, by omega, fun index => Int.ofNat_inj.mp ?_⟩
  rw [coeffs, paddedSize, fastPad_eq (base := core) (row_card distinct), paddedCard, padded_coeff]
  rfl

theorem convolution_two (first second : ℕ[X]) :
    (first * second).coeff 2 = first.coeff 0 * second.coeff 2 +
      first.coeff 1 * second.coeff 1 + first.coeff 2 * second.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ]

theorem convolution_five (first second : ℕ[X]) :
    (first * second).coeff 5 = first.coeff 0 * second.coeff 5 +
      first.coeff 1 * second.coeff 4 + first.coeff 2 * second.coeff 3 +
      first.coeff 3 * second.coeff 2 + first.coeff 4 * second.coeff 1 +
      first.coeff 5 * second.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ]

theorem pair_weight (size : piece.card = 14) (pairs : (sums 2 piece).card = 91)
    (product : series next = series base * series piece) (enough : 6 ≤ free) :
    paddedCard next (free - 6) 2 = paddedCard base (free + 8) 2 := by
  rw [paddedCard, product, mul_comm (series base), mul_assoc,
    paddedCard, show free + 8 = 14 + (free - 6) by omega, pow_add, mul_left_comm (series base),
    convolution_two, convolution_two ((1 + X) ^ 14)]
  simp [coeff_one_add_X_pow, card_sums_zero, sums_one, size, pairs,
    show (14 : ℕ).choose 2 = 91 by decide]

def shift (weight : ℕ) (pair : ℤ × ℤ) := ((weight : ℤ) - 35) * pair.1 + pair.2

theorem contribution (size : piece.card = 14) (counts : ∀ index,
    (sums index piece).card = paddedSize items index) (pairs : paddedSize items 2 = 91)
    (third : paddedSize items 3 + digit = 364) (product : series next = series base * series piece)
    (total : weight = base.card + free + 6) :
    (paddedCard next free 5 : ℤ) + digit * (paddedCard base (free + 8) 2 : ℤ) +
      shift weight (correction digit items) = paddedCard base (14 + free) 5 := by
  unfold paddedCard
  rw [product, mul_comm (series base), mul_assoc, pow_add, pow_add,
    mul_left_comm (series base) ((1 + X) ^ 14),
    ← mul_assoc (series base) ((1 + X) ^ free), mul_comm _ ((1 + X) ^ 8),
    convolution_five, convolution_five ((1 + X) ^ 14), convolution_two ((1 + X) ^ 8)]
  have thirdEq : (paddedSize items 3 : ℤ) = 364 - digit := by omega
  simp only [coeff_series, card_sums_zero, sums_one, size, counts 2, counts 3, counts 4, counts 5,
    pairs, coeff_one_add_X_pow,
    Nat.cast_id, Nat.choose_zero_right, Nat.choose_one_right, coeff_padded_zero, coeff_padded_one,
    show (8 : ℕ).choose 2 = 28 by decide, show (14 : ℕ).choose 2 = 91 by decide,
    show (14 : ℕ).choose 3 = 364 by decide, show (14 : ℕ).choose 4 = 1001 by decide,
    show (14 : ℕ).choose 5 = 2002 by decide, shift, correction, total]
  push_cast
  rw [thirdEq]
  ring

theorem shift_step {prev next : ℤ × ℤ} {gap : ℤ} (large : 35 ≤ weight)
    (first : next.1 ≤ prev.1 + gap) (last : next.2 ≤ prev.2 + 35 * gap) :
    shift weight next ≤ shift weight prev + gap * weight := by
  unfold shift
  linarith only [last, mul_le_mul_of_nonneg_left first (show (0 : ℤ) ≤ weight - 35 by omega)]

theorem choose_row {row : List (List ℕ)} {prev : ℤ × ℤ} {gap target room scale : ℤ}
    (value : ℤ × ℤ → ℤ)
    (step : ∀ {left right : ℤ × ℤ} {delta : ℤ}, right.1 ≤ left.1 + delta →
      right.2 ≤ left.2 + 35 * delta → value right ≤ value left + delta * scale)
    (endpoint : ∀ pair : ℤ × ℤ, 29 ≤ pair.1 → 29 * 35 ≤ pair.2 → 29 * scale ≤ value pair)
    (enough : 7 * scale ≤ room + 1)
    (check : rowCheck digit row prev gap = true)
    (start : value prev + gap * scale ≤ target)
    (entry : prev = (0, 0) ∨ value prev + room < target)
    (stop : target ≤ 29 * scale + room) :
    ∃ items : List ℕ, items.Nodup ∧ items.length ≤ 14 ∧ paddedSize items 2 = 91 ∧
      paddedSize items 3 + digit = 364 ∧ value (correction digit items) ≤ target ∧
      target ≤ value (correction digit items) + room := by
  induction row generalizing prev gap with
  | nil =>
    rw [rowCheck, decide_eq_true_eq] at check
    have := endpoint prev check.1 check.2
    rcases entry with rfl | before
    · norm_num at check
    omega
  | cons items rest ih =>
    rw [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨distinct, few, pairs, third, first, last⟩, later⟩ := check
    have small := (step (left := prev) (right := correction digit items) first last).trans start
    by_cases enoughHere : target ≤ value (correction digit items) + room
    · exact ⟨items, distinct, few, pairs, third, small, enoughHere⟩
    exact ih later (by omega) (.inr (by omega))

end RestrictedSums.Chain.Fifth
