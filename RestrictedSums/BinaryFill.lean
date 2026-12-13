module

public import RestrictedSums.BinaryCapacity
public import RestrictedSums.InitialBudget

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Binary

variable {order excess copies bits extra : ℕ}

theorem power_bound (bits : ℕ) (large : 8 ≤ bits) : 24 * bits + 9 ≤ 2 ^ bits := by
  induction bits, large using Nat.le_induction with
  | base => decide
  | succ bits _ ih => rw [pow_succ]; omega

theorem choose_bits (large : 45 ≤ order) (far : 33 ≤ excess) :
    ∃ bits : ℕ, 1 ≤ bits ∧ 6 * bits ≤ order + 3 ∧ 4 * bits ≤ excess ∧
      min (excess + 1) (4 * order + 1) ≤ 2 ^ bits := by
  let bits := min ((order + 3) / 6) (excess / 4)
  have bound := power_bound bits (by unfold bits; omega)
  exact ⟨bits, by unfold bits; omega, by unfold bits; omega, by unfold bits; omega,
    le_trans (by unfold bits; omega) bound⟩

theorem choose_copies (large : 45 ≤ order) (far : 33 ≤ excess) :
    ∃ copies : ℕ, 1 ≤ copies ∧ 3 * excess ≤ 10 * copies * order ∧
      10 * (copies - 1) * order < 3 * excess := by
  have existsCount : ∃ count : ℕ, 3 * excess ≤ 10 * count * order :=
    ⟨excess, by nlinarith [Nat.mul_le_mul_left excess large]⟩
  let copies := Nat.find existsCount
  have bound : 3 * excess ≤ 10 * copies * order := Nat.find_spec existsCount
  have pos : 1 ≤ copies := by
    by_contra! zero
    rw [show copies = 0 by omega, mul_zero, zero_mul] at bound
    omega
  exact ⟨copies, pos, bound, lt_of_not_ge (Nat.find_min existsCount
    (show copies - 1 < copies by omega))⟩

theorem positions (large : 45 ≤ order) (far : 33 ≤ excess)
    (available : excess ≤ extra + max 11 ((excess + 25) / 7))
    (short : 6 * bits ≤ order + 3) (few : 4 * bits ≤ excess)
    (many : 1 ≤ copies) (lower : 10 * (copies - 1) * order < 3 * excess) :
    copies * need order bits ≤ 2 * order + extra := by
  by_cases single : copies = 1
  · rw [single, one_mul, need]
    omega
  have two : 2 ≤ copies := by omega
  have enough := Nat.mul_le_mul_right order (show 1 ≤ copies - 1 by omega)
  rw [mul_assoc] at lower
  have spare : 6 * excess ≤ 7 * extra + 25 := by omega
  have price : 3 * need order bits ≤ 7 * order + 6 := by unfold need; omega
  have sold := Nat.mul_le_mul_left copies price
  have expand := congrArg (· * order) (Nat.sub_add_cancel many)
  rw [add_mul, one_mul] at expand
  have growth := Nat.mul_le_mul_left (copies - 2) (show 42 ≤ 11 * order by omega)
  have split := congrArg (· * order) (Nat.sub_add_cancel two)
  rw [add_mul] at split
  nlinarith [Nat.sub_add_cancel two]

theorem filling (large : 45 ≤ order) (far : 33 ≤ excess) :
    GapFilling order excess (max 11 ((excess + 25) / 7)) := by
  intro base _ fixed
  let extra := excess - base.card
  have total : base.card + extra = excess := by unfold extra; omega
  have slots : 2 * order + excess - base.card = 2 * order + extra := by omega
  obtain ⟨bits, positive, short, few, enough⟩ := choose_bits large far
  obtain ⟨copies, many, bound, lower⟩ := choose_copies large far
  have room := positions (extra := extra) large far (by omega) short few many lower
  have capacity := capacity large far (by omega : base.card ≤ extra) total (by omega)
    many bound short enough
  dsimp only
  intro amount fits
  change amount < paddedCard base (2 * order + excess - base.card - 4) (order - 2) at fits
  rw [slots, show 2 * order + extra - 4 = 2 * (order - 2) + extra by omega] at fits
  obtain ⟨points, kept, number, result⟩ := extension (amount := amount) (by omega)
    positive many room capacity fits
  exact ⟨points, kept, by omega, by simpa only [slots] using result⟩

end RestrictedSums.Chain.Binary
