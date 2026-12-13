module

public import RestrictedSums.ChainBoundary

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

set_option maxHeartbeats 2000000 in
theorem pair_checked : (List.range 11).all (possible [4, 3]) = true ∧
    (List.range 8).all (possible [6]) = true ∧
    (List.range 32).all (possible [7, 6]) = true := by decide +kernel

theorem digits_of_range {steps : List ℕ} {limit digit : ℕ}
    (checked : (List.range limit).all (possible steps) = true) (small : digit < limit) :
    DigitSum steps digit :=
  possible_sound (List.all_eq_true.mp checked digit (List.mem_range.mpr small))

variable {size third fourth fifthDigit sixthDigit : ℕ}

theorem pair_first (first : third ≤ 10) (second : fourth ≤ 10) :
    ∃ points : Points, points.card = 17 ∧ (1 + X) ^ 17 =
      series points + (term 17 3 third + term 17 4 fourth) := by
  have start := (Ready.seed boundary_independent
    (size := 17) (by rw [boundary_size]; decide)).free (by rw [boundary_size]; decide)
  have next := (digits_of_range (digit := third) pair_checked.1 (by omega)).build start
    (degree := 3) (by decide) (by decide) (by simp [Fits]) (by decide)
  rw [zero_add (term 17 3 third)] at next
  obtain ⟨_, _, _, built⟩ :=
    (digits_of_range (digit := fourth) pair_checked.1 (by omega)).build next
      (degree := 4) (by decide) (by decide) (by simp [Fits]) (by decide)
  exact built.finish

theorem pair_second (enough : 20 ≤ size) (first : fourth ≤ 7) (second : fifthDigit ≤ 31)
    (last : sixthDigit ≤ 44) :
    ∃ points : Points, points.card = size ∧ (1 + X) ^ size =
      series points + (term size 4 fourth + term size 5 fifthDigit + term size 6 sixthDigit) := by
  have start := (Ready.seed boundary_independent
    (size := size) (by rw [boundary_size]; omega)).free (by rw [boundary_size]; omega)
  have next := (digits_of_range (digit := fourth) pair_checked.2.1 (by omega)).build start
    (degree := 4) (by decide) (by decide) (by simp [Fits]) (by simp; omega)
  rw [zero_add (term size 4 fourth)] at next
  have after := (digits_of_range (digit := fifthDigit) pair_checked.2.2 (by omega)).build next
    (degree := 5) (by decide) (by decide) (by simp [Fits]) (by simp; omega)
  obtain ⟨_, _, _, built⟩ :=
    (digits_of_range (digit := sixthDigit) sixth_checked (by omega)).build after
      (degree := 6) (by decide) (by decide) (by simp [Fits]) (by simpa using enough)
  exact built.finish

structure Starter (length cap : ℕ) : Prop where
  fits : 8 ≤ length
  realize : ∀ {third fourth : ℕ}, third ≤ cap → fourth ≤ cap →
    ∃ points : Points, points.card = length ∧ (1 + X) ^ length =
      series points + (term length 3 third + term length 4 fourth)

theorem large_starter : Starter 17 10 := ⟨by decide, pair_first⟩

variable {length cap : ℕ}

def paddedCard (base : Points) (free order : ℕ) :=
  (series base * (1 + X) ^ free).coeff order

theorem Starter.pad (start : Starter length cap) (base : Points)
    (first : third ≤ cap) (second : fourth ≤ cap) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + length ∧
      ∀ free order, paddedCard base (length + free) order = paddedCard points free order +
        ((if 3 ≤ order then third * paddedCard base (length + free - 6) (order - 3) else 0) +
         (if 4 ≤ order then fourth * paddedCard base (length + free - 8) (order - 4) else 0)) := by
  obtain ⟨chain, sizeEq, result⟩ := start.realize first second
  obtain ⟨points, kept, count, product⟩ := series_union base chain
  refine ⟨points, kept, sizeEq ▸ count, fun free order => ?_⟩
  have fits := start.fits
  have rule (degree digit : ℕ) (small : 2 * degree ≤ length) :
      term length degree digit * (1 + X) ^ free = term (length + free) degree digit := by
    rw [term, term, mul_assoc, ← pow_add,
      show length - 2 * degree + free = length + free - 2 * degree
      by omega]
  unfold paddedCard
  rw [pow_add, result, add_mul, add_mul, rule 3 third (by omega), rule 4 fourth (by omega),
    mul_add, mul_add, ← mul_assoc (series base) (series chain), ← product, coeff_add, coeff_add,
    coeff_term, coeff_term]

theorem pair_second_pad (base : Points) (enough : 20 ≤ size) (first : fourth ≤ 7)
    (second : fifthDigit ≤ 31) (last : sixthDigit ≤ 44) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      paddedCard base size 6 = (sums 6 points).card +
        (fourth * paddedCard base (size - 8) 2 + fifthDigit * (base.card + size - 10) +
          sixthDigit) := by
  obtain ⟨chain, length, result⟩ := pair_second enough first second last
  obtain ⟨points, kept, count, product⟩ := series_union base chain
  refine ⟨points, kept, length ▸ count, ?_⟩
  unfold paddedCard
  rw [result, mul_add, mul_add, mul_add, ← product, coeff_add, coeff_series, coeff_add,
    coeff_add, coeff_term, coeff_term, coeff_term]
  simp [coeff_padded_one, coeff_one_add_X_pow, card_sums_zero,
    show base.card + (size - 10) = base.card + size - 10 by omega]

theorem pair_extension (start : Starter length cap) (base : Points) (enough : length + 20 ≤ size)
    (small : third ≤ cap) (next : fourth ≤ cap + 7) (later : fifthDigit ≤ 31)
    (last : sixthDigit ≤ 44) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      paddedCard base size 6 = (sums 6 points).card +
        (third * paddedCard base (size - 6) 3 + fourth * paddedCard base (size - 8) 2 +
          fifthDigit * (base.card + size - 10) + sixthDigit) := by
  obtain ⟨middle, kept, middleSize, first⟩ := start.pad base small
    (show min fourth cap ≤ cap from min_le_right ..)
  obtain ⟨points, sub, count, second⟩ := pair_second_pad middle
    (size := size - length) (by omega) (show fourth - cap ≤ 7 by omega) later last
  have unchanged := first (size - length - 8) 2
  rw [show length + (size - length - 8) = size - 8 by omega] at unchanged
  simp only [show ¬ 3 ≤ 2 by decide, show ¬ 4 ≤ 2 by decide, ite_false, add_zero] at unchanged
  rw [← unchanged, middleSize,
    show base.card + length + (size - length) = base.card + size by omega] at second
  have result := first (size - length) 6
  rw [show length + (size - length) = size by omega,
    second, ite_eq_left (by decide : 3 ≤ 6), ite_eq_left (by decide : 4 ≤ 6)] at result
  refine ⟨points, kept.trans sub, by omega, ?_⟩
  rw [result, show fourth * paddedCard base (size - 8) 2 =
      min fourth cap * paddedCard base (size - 8) 2 +
        (fourth - cap) * paddedCard base (size - 8) 2 by
    rw [← add_mul, show min fourth cap + (fourth - cap) = fourth by omega]]
  change (sums 6 points).card + _ +
    (third * paddedCard base (size - 6) 3 + min fourth cap * paddedCard base (size - 8) 2) = _
  ac_rfl

def PairRoom (cap weight3 weight4 weight5 amount : ℕ) : Prop :=
  weight5 ≤ 45 ∧ weight4 ≤ 31 * weight5 + 45 ∧
    weight3 ≤ (cap + 7) * weight4 + (31 * weight5 + 45) ∧
    amount ≤ cap * weight3 + ((cap + 7) * weight4 + (31 * weight5 + 44))

theorem pair_interval (start : Starter length cap) (base : Points) (enough : length + 20 ≤ size)
    {amount : ℕ}
    (room : PairRoom cap (paddedCard base (size - 6) 3) (paddedCard base (size - 8) 2)
      (base.card + size - 10) amount) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      (sums 6 points).card + amount = paddedCard base size 6 := by
  obtain ⟨small, next, gap, fits⟩ := room
  obtain ⟨third, rest3, first, cap3, rfl⟩ := peel_digit (by omega) fits
  obtain ⟨fourth, rest4, second, cap4, rfl⟩ := peel_digit (by omega) cap3
  obtain ⟨fifthDigit, sixthDigit, later, last, rfl⟩ := peel_digit (by omega) cap4
  obtain ⟨points, kept, count, result⟩ := pair_extension start base enough first second later last
  exact ⟨points, kept, count, by rw [result]; ac_rfl⟩

end RestrictedSums.Chain
