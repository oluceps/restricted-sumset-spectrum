module

public import RestrictedSums.CompactMasks
public import RestrictedSums.FourBlock

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {order rank excess length remaining goal : ℕ}

theorem compact_block_band (few : length ≤ 4) (large : 3 ≤ order)
    (low : 7 ≤ excess) (small : excess ≤ 10)
    (count : length + (remaining + 1) = 2 * order + excess)
    (above : blockCap order remaining (length + 1) < goal)
    (below : goal ≤ blockCap order (remaining + 1) length)
    (space : blockCap order (remaining + 1) length ≤ blockCap order remaining (length + 1) +
      digitRoom (compactWeight (block length) (excess - length)) (finalDigit (excess - length))
        (order - 3) + 1) :
    ∃ points : Points, points.card = length + (remaining + 1) ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  obtain ⟨points, kept, number, result⟩ := compact_interval (base := block length)
    (extra := excess - length) (amount := blockCap order (remaining + 1) length - goal)
    (fun _ member => (mem_Icc.mp member).1) (by rwa [card_block]) large (by omega)
    (by rw [card_block]; omega) (by omega)
  rw [card_block] at number
  rw [block_padded, show 2 * order + (excess - length) = remaining + 1 by omega] at result
  exact ⟨points, by omega, kept, by omega⟩

theorem extended_three_band (large : 3 ≤ order) (low : 7 ≤ excess) (small : excess ≤ 10)
    (count : 3 + (remaining + 1) = 2 * order + excess)
    (above : blockCap order remaining 4 < goal) (below : goal ≤ blockCap order (remaining + 1) 3) :
    ∃ points : Points, points.card = 3 + (remaining + 1) ∧ block 3 ⊆ points ∧
      (sums order points).card = goal := by
  apply compact_block_band (by decide) large low small count above below
  have ratio := compact_weight_ratio (base := block (3 : ℕ)) (extra := excess - 3)
    (fun _ member => (mem_Icc.mp member).1) (by rw [card_block]; omega)
  have first : compactWeight (block (3 : ℕ)) (excess - 3) 1 ≤ finalDigit (excess - 3) + 1 := by
    rw [compactWeight, paddedCard, coeff_padded_one, card_block, finalDigit]
    split_ifs <;> omega
  have bound := (digits_interval (rank := order - 3) first ratio).1
  rw [compactWeight, block_padded, blockCap_of_le_three _ _ le_rfl,
    show order - 3 + 1 = order - 2 by omega,
    show 3 + (2 * (order - 2) + (excess - 3)) = 2 * (order - 2) + excess by omega] at bound
  have gap := triple_gap (order := order) (by omega) count
  rw [show 3 + (remaining + 1) - 4 = remaining by omega, centralWeight] at gap
  rw [blockCap_of_le_three _ _ le_rfl, show 3 + 1 = 4 by decide]
  omega

theorem four_weight (low : 4 ≤ excess) (rank : ℕ) :
    compactWeight (block (4 : ℕ)) (excess - 4) (rank + 2) + centralWeight excess rank =
      centralWeight excess (rank + 2) := by
  have gap := triple_gap (order := rank + 2) (size := 2 * (rank + 2) + excess)
    (excess := excess) (by omega) rfl
  rw [show 2 * (rank + 2) + excess - 4 = 2 * (rank + 2) + (excess - 4) by omega,
    Nat.add_sub_cancel] at gap
  rw [compactWeight, block_padded]
  exact gap

theorem four_sum (low : 7 ≤ excess) (rank : ℕ) :
    digitRoom (compactWeight (block (4 : ℕ)) (excess - 4)) (finalDigit (excess - 4)) (rank + 1) =
      7 * (centralWeight excess (rank + 1) + centralWeight excess rank) + (excess - 6) := by
  induction rank with
  | zero =>
    rw [digitRoom, digitRoom, compactWeight, paddedCard, coeff_padded_one, card_block, finalDigit]
    simp only [zero_add, centralWeight, Nat.choose_zero_right, Nat.choose_one_right]
    split_ifs <;> omega
  | succ rank ih =>
    rw [digitRoom, ih, show rank + 1 + 1 = rank + 2 by omega]
    have := four_weight (excess := excess) (by omega) rank
    omega

theorem four_large_enough (small : excess ≤ 10) (large : 9 ≤ rank) :
    2 * centralWeight excess (rank + 2) ≤
      7 * (centralWeight excess (rank + 1) + centralWeight excess rank) := by
  obtain ⟨index, rfl⟩ := Nat.exists_eq_add_of_le large
  have square := Nat.mul_le_mul_left excess small
  have first : 8 * centralWeight excess (9 + index + 1) ≤ 35 * centralWeight excess (9 + index) := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (Nat.succ_pos (9 + index)) (Nat.succ_pos (9 + index + excess)))
    rw [Nat.mul_assoc, central_ratio_eq, ← Nat.mul_assoc, Nat.mul_right_comm 35]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have next : 10 * centralWeight excess (9 + index + 2) ≤
      43 * centralWeight excess (9 + index + 1) := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (Nat.succ_pos (9 + index + 1)) (Nat.succ_pos (9 + index + 1 + excess)))
    rw [Nat.mul_assoc, central_ratio_eq, ← Nat.mul_assoc, Nat.mul_right_comm 43]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  omega

theorem extended_four_band (large : 5 ≤ order) (low : 7 ≤ excess) (small : excess ≤ 10)
    (count : 4 + (remaining + 1) = 2 * order + excess)
    (above : blockCap order remaining 5 < goal) (below : goal ≤ blockCap order (remaining + 1) 4) :
    ∃ points : Points, points.card = 4 + (remaining + 1) ∧ block 4 ⊆ points ∧
      (sums order points).card = goal := by
  by_cases short : order ≤ 12
  · have checked := List.all_eq_true.mp four_checked order (List.mem_range'_1.mpr (by omega))
    exact fourCheck_sound (by omega) count
      (List.all_eq_true.mp checked excess (List.mem_range'_1.mpr (by omega))) above below
  apply compact_block_band (by decide) (by omega) low small count above below
  let rank := order - 4
  have enough : 9 ≤ rank := by unfold rank; omega
  have peak := first_peak (length := 4) (by decide) remaining order
  rw [(four_rows 0).2.1, fastPad_add, ← fastPad_shift, fastPad_spike, ite_eq_left (by omega),
    one_mul, show order - (0 + 2) = rank + 2 by unfold rank; omega,
    show remaining + 1 = 2 * (rank + 2) + excess by unfold rank; omega] at peak
  change blockCap order remaining 5 + (centralWeight excess (rank + 2) +
    centralWeight excess (rank + 2)) = blockCap order (2 * (rank + 2) + excess) 4 at peak
  rw [show order - 3 = rank + 1 by unfold rank; omega, four_sum low, show 4 + 1 = 5 by decide,
    show remaining + 1 = 2 * (rank + 2) + excess by unfold rank; omega]
  have := four_large_enough small enough
  omega

end RestrictedSums.Chain
