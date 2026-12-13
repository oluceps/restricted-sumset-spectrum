module

public import RestrictedSums.TwinRows
public import RestrictedSums.BinaryFill

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Twin

open Binary (payoff)

variable {order excess copies extra : ℕ} {base : Points}

theorem choose_copies (large : 17 ≤ order) (far : 33 ≤ excess) :
    ∃ copies : ℕ, 1 ≤ copies ∧ 2 * excess + 11 * copies ≤ 7 * (copies * order) ∧
      7 * ((copies - 1) * order) < 2 * excess + 11 * (copies - 1) := by
  have existsCount : ∃ count : ℕ, 2 * excess + 11 * count ≤ 7 * (count * order) :=
    ⟨excess, by nlinarith [Nat.mul_le_mul_left excess large]⟩
  let copies := Nat.find existsCount
  have bound : 2 * excess + 11 * copies ≤ 7 * (copies * order) := Nat.find_spec existsCount
  have pos : 1 ≤ copies := by
    by_contra! zero
    rw [show copies = 0 by omega, zero_mul] at bound
    omega
  exact ⟨copies, pos, bound, lt_of_not_ge (Nat.find_min existsCount
    (show copies - 1 < copies by omega))⟩

theorem positions (large : 17 ≤ order) (far : 33 ≤ excess)
    (available : excess ≤ extra + max 11 ((excess + 25) / 7)) (many : 1 ≤ copies)
    (lower : 7 * ((copies - 1) * order) < 2 * excess + 11 * (copies - 1)) :
    copies * need order ≤ 2 * order + extra := by
  by_cases single : copies = 1
  · rw [single, one_mul]
    unfold need stop
    split <;> omega
  have expand := congrArg (· * order) (Nat.sub_add_cancel many)
  rw [add_mul, one_mul] at expand
  rw [need, mul_add, mul_left_comm copies 2]
  unfold stop
  split
  · have := Nat.mul_le_mul_left (copies - 1) large
    omega
  · have := Nat.mul_le_mul_left (copies - 1) (show 22 ≤ order by omega)
    omega

theorem capacity (large : 17 ≤ order) (small : order ≤ 44) (far : 33 ≤ excess)
    (total : base.card + extra = excess) (fixed : base.card ≤ max 11 ((excess + 25) / 7))
    (many : 1 ≤ copies) (bound : 2 * excess + 11 * copies ≤ 7 * (copies * order)) :
    Binary.CanPay base extra order copies (digits order) := by
  have few : base.card ≤ extra := by omega
  intro degree started le
  have range : 10 ≤ stop order ∧ stop order ≤ 12 := by unfold stop; split <;> omega
  by_cases first : degree = 3
  · subst degree
    rw [digits, ite_eq_left (by omega), show early (3 + 1) = 6 by rfl]
    by_cases single : copies = 1
    · subst copies
      rw [one_mul] at bound
      exact Binary.scale (Binary.first_ratio large total few fixed le_rfl (by omega)) (by decide)
    have two : 2 ≤ copies := by omega
    apply Binary.scale (factor := 5 * copies + 1)
    · apply Binary.first_ratio large total few fixed (by omega)
      have rank := congrArg (copies * ·) (Nat.sub_add_cancel (show 2 ≤ order by omega))
      rw [mul_add] at rank
      nlinarith [Nat.mul_le_mul_left order two, Nat.mul_le_mul_left copies large]
    rw [payoff, ite_eq_right single]
    omega
  have spend (factor : ℕ) (fits : base.card + extra + 4 * (order - degree) + 2 ≤
      (order - degree + 1) * factor)
      (room : 6 * factor ≤ 6 + copies * (digits order degree * payoff copies)) :
      6 * compactWeight base extra (order - degree + 1) ≤
        6 * compactWeight base extra (order - degree) +
        copies * (digits order degree * (payoff copies * compactWeight base extra (order - degree))) :=
    Binary.scale (ratio_four few fits) room
  by_cases start : degree < stop order
  · by_cases earlyStep : degree ≤ 7
    · apply spend (5 * copies + 4)
      · have enough : 7 * order ≤ 10 * (order - degree + 1) + 11 := by omega
        nlinarith [Nat.mul_le_mul_left copies enough]
      rw [digits, ite_eq_left start, early, ite_eq_right (by omega), ite_eq_left (by omega)]
      unfold payoff
      split <;> omega
    apply spend (8 * copies + 4)
    · have enough : 7 * order ≤ 16 * (order - degree + 1) + 11 := by omega
      nlinarith [Nat.mul_le_mul_left copies enough]
    rw [digits, ite_eq_left start, early, ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold payoff
    split <;> omega
  have full : excess + 1 ≤ (if order ≤ 21 then 75 else 150) * copies := by
    split
    · have := Nat.mul_le_mul_left copies (show order ≤ 21 by omega)
      omega
    have := Nat.mul_le_mul_left copies small
    omega
  by_cases last : degree = order
  · apply spend (excess + 2)
    · rw [last, Nat.sub_self]
      omega
    rw [digits, ite_eq_right start, ite_eq_left last]
    unfold lastTop payoff
    split_ifs at * <;> omega
  have pair : excess ≤ (if order ≤ 21 then 75 else 150) * copies := by omega
  by_cases short : order ≤ 21
  · rw [ite_eq_left short] at pair
    apply spend (40 * copies + 1)
    · have width := Nat.mul_le_mul_left copies (show 2 ≤ order - degree + 1 by omega)
      nlinarith [Nat.mul_le_mul_left (order - degree - 1) many,
        Nat.sub_add_cancel (show 1 ≤ order - degree by omega)]
    rw [digits, ite_eq_right start, ite_eq_right last, pairTop, ite_eq_left short]
    unfold payoff
    split <;> omega
  rw [ite_eq_right short] at pair
  apply spend (83 * copies + 1)
  · have width := Nat.mul_le_mul_left copies (show 2 ≤ order - degree + 1 by omega)
    nlinarith [Nat.mul_le_mul_left (order - degree - 1) many,
      Nat.sub_add_cancel (show 1 ≤ order - degree by omega)]
  rw [digits, ite_eq_right start, ite_eq_right last, pairTop, ite_eq_right short]
  unfold payoff
  split <;> omega

theorem filling (large : 17 ≤ order) (small : order ≤ 44) (far : 33 ≤ excess) :
    GapFilling order excess (max 11 ((excess + 25) / 7)) := by
  intro base _ fixed
  let extra := excess - base.card
  have total : base.card + extra = excess := by unfold extra; omega
  have slots : 2 * order + excess - base.card = 2 * order + extra := by omega
  obtain ⟨copies, many, bound, lower⟩ := choose_copies large far
  have room := positions (extra := extra) large far (by omega) many lower
  have pay := capacity large small far total fixed many bound
  obtain ⟨core, good⟩ := supply
  dsimp only
  intro amount fits
  rw [slots, show 2 * order + extra - 4 = 2 * (order - 2) + extra by omega] at fits
  obtain ⟨points, kept, number, result⟩ := (model good large).extension
    (amount := amount) (by omega) many room pay fits
  exact ⟨points, kept, by omega, by simpa only [slots] using result⟩

end RestrictedSums.Chain.Twin
