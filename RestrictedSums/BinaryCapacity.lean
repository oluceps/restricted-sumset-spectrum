module

public import RestrictedSums.BinaryRows
public import RestrictedSums.FreeDeletion

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Binary

variable {order excess copies bits extra degree factor : ℕ} {base : Points}

theorem first_ratio (large : 17 ≤ order) (total : base.card + extra = excess)
    (few : base.card ≤ extra) (room : base.card ≤ max 11 ((excess + 25) / 7))
    (minimum : 7 ≤ factor) (small : 2 * excess + 7 * order ≤ 2 * factor * (order - 2) + 17) :
    compactWeight base extra (order - 3 + 1) ≤ factor * compactWeight base extra (order - 3) := by
  by_cases low : excess + 4 ≤ 3 * order
  · have := Nat.mul_le_mul_left (order - 3 + 1) minimum
    exact ratio_four few (by omega)
  apply ratio_free
  let rank : ℤ := ↑(order - 3)
  have half : 2 * (base.card + rank + 1) ≤ rank + extra + 1 := by unfold rank; omega
  have space : rank ≤ 2 * ((rank + 1) * factor - (base.card + extra + 3 * rank + 2)) := by
    have cast := Int.ofNat_le.mpr small
    push_cast [Nat.cast_sub (show 2 ≤ order by omega)] at cast
    have eq : rank = (order : ℤ) - 3 := by unfold rank; omega
    have sum : (base.card : ℤ) + extra = excess := by omega
    rw [eq, sum]
    linarith
  have next := mul_le_mul_of_nonneg_right half (show 0 ≤ rank by unfold rank; omega)
  have last := mul_le_mul_of_nonneg_right space
    (show 0 ≤ rank + extra + 1 by unfold rank; omega)
  unfold rank at *
  linarith

theorem scale {digit : ℕ} (ratio : compactWeight base extra (order - degree + 1) ≤
      factor * compactWeight base extra (order - degree))
    (room : 6 * factor ≤ 6 + copies * (digit * payoff copies)) :
    6 * compactWeight base extra (order - degree + 1) ≤
      6 * compactWeight base extra (order - degree) +
      copies * (digit * (payoff copies * compactWeight base extra (order - degree))) := by
  have result := Nat.mul_le_mul_right (compactWeight base extra (order - degree)) room
  simp only [add_mul, mul_assoc] at result
  exact (Nat.mul_le_mul_left 6 ratio).trans result

theorem capacity (large : 45 ≤ order) (far : 33 ≤ excess) (few : base.card ≤ extra)
    (total : base.card + extra = excess) (room : base.card ≤ max 11 ((excess + 25) / 7))
    (many : 1 ≤ copies) (bound : 3 * excess ≤ 10 * copies * order)
    (short : 6 * bits ≤ order + 3) (enough : min (excess + 1) (4 * order + 1) ≤ 2 ^ bits) :
    Capacity base extra order bits copies := by
  intro degree started le
  by_cases first : degree = 3
  · subst degree
    by_cases single : copies = 1
    · subst copies
      apply scale (factor := 7)
      · exact first_ratio (by omega) total few room le_rfl (by omega)
      simp [digits, payoff]
    have two : 2 ≤ copies := by omega
    apply scale (factor := 5 * copies + 1)
    · apply ratio_four few
      have rank := Nat.sub_add_cancel (show 3 ≤ order by omega)
      have := congrArg (copies * ·) rank
      rw [mul_add] at this
      nlinarith [Nat.mul_le_mul_left order two, Nat.mul_le_mul_left copies large]
    rw [digits, ite_eq_left rfl, payoff, ite_eq_right single]
    omega
  have final : 6 * (excess + 2) ≤ 6 + copies * (2 ^ bits * payoff copies) := by
    by_cases single : copies = 1
    · rw [payoff, ite_eq_left single, single, one_mul]
      simp only [single, mul_one] at bound
      omega
    rw [payoff, ite_eq_right single]
    by_cases low : excess + 1 ≤ 4 * order + 1
    · rw [min_eq_left low] at enough
      nlinarith [Nat.mul_le_mul_right (2 ^ bits) (show 2 ≤ copies by omega)]
    rw [min_eq_right (by omega)] at enough
    nlinarith [Nat.mul_le_mul_left copies enough]
  by_cases saturated : 12 ≤ degree ∧ 4 * bits ≤ degree
  · apply scale (factor := excess + 2)
    · apply ratio_four few
      nlinarith [Nat.mul_le_mul_right (order - degree) far]
    rwa [digits, ite_eq_right first, ite_eq_right (by omega), min_eq_left (by omega)]
  have spend (top cut : ℕ) (limit : top ≤ digits bits degree)
      (compare : 6 * (cut * copies + 4) ≤ 6 + copies * (top * payoff copies))
      (fits : excess ≤ cut * copies * (order - degree + 1) + 2) :
      6 * compactWeight base extra (order - degree + 1) ≤
        6 * compactWeight base extra (order - degree) +
        copies * (digits bits degree * (payoff copies * compactWeight base extra (order - degree))) := by
    apply scale (factor := cut * copies + 4)
    · apply ratio_four few
      nlinarith
    exact compare.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ limit)) _)
  by_cases early : degree ≤ 15
  · apply spend 8 5
    · rw [digits, ite_eq_right first]
      split
      · exact le_rfl
      · exact Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 3 ≤ min bits (degree / 4) by omega)
    · unfold payoff; split <;> omega
    have width : 10 * order ≤ 15 * (order - degree + 1) := by omega
    nlinarith [Nat.mul_le_mul_left copies width]
  apply spend 16 11
  · rw [digits, ite_eq_right first, ite_eq_right (by omega)]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ min bits (degree / 4) by omega)
  · unfold payoff; split <;> omega
  have width : 10 * order ≤ 33 * (order - degree + 1) := by omega
  nlinarith [Nat.mul_le_mul_left copies width]

end RestrictedSums.Chain.Binary
