module

public import RestrictedSums.LongStart

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length above rank free width order remaining goal : ℕ}

theorem double_coeff (long : 8 ≤ length) (above degree : ℕ) :
    pascal (pascal (flag length above 0)) degree +
        spike (above + 3) (2 * length - 8) degree + spike (above + 4) 9 degree +
        spike (above + length) 1 degree ≤
      pascal (trimmed length above) degree + depth length (above + 1) 0 degree +
        spike (above + 2) 1 degree + spike (above + length + 1) 1 degree := by
  rcases degree with _ | _ | degree
  · simp [pascal, flag, depth, spike, trimmed]; omega
  · simp [pascal, flag, depth, spike, trimmed]; split_ifs <;> omega
  rw [pascal, pascal, pascal, pascal, show degree + 1 + 1 = degree + 2 by omega]
  have current := flag_support (length := length) (above := above) (degree := degree + 2) 0
  have prev := flag_support (length := length) (above := above) (degree := degree + 1) 0
  have before := flag_support (length := length) (above := above) (degree := degree) 0
  have small (index : ℕ) : flag length above 0 index ≤ 1 := min_le_right ..
  have last := small degree
  have middle := small (degree + 1)
  have first := small (degree + 2)
  have lower := depth_A_lower (length := length) (above := above + 1) (degree := degree + 2)
  have one : trimmed length above (above + 3) = length - 3 := by
    simp (disch := omega) [trimmed, depth, ite_eq_left]
  have two : trimmed length above (above + 4) = 2 * (length - 4) := by
    simp (disch := omega) [trimmed, depth, ite_eq_left]
  have special : degree + 2 = above + 3 → trimmed length above (degree + 2) = length - 3 :=
    fun same => same ▸ one
  have extra : degree + 2 = above + 4 →
      trimmed length above (degree + 2) = 2 * (length - 4) ∧
      trimmed length above (degree + 1) = length - 3 := by
    intro same
    rw [same, show degree + 1 = above + 3 by omega, one, two]
    exact ⟨rfl, rfl⟩
  unfold spike
  split_ifs <;> omega

theorem double_left (long : 8 ≤ length) (large : 3 ≤ rank) (near : free + 15 ≤ 6 * length)
    (count : width + 1 = free + 2 * rank) :
    width.choose (rank + 1) ≤
      (2 * length - 8) * width.choose rank + 9 * width.choose (rank - 1) := by
  by_cases easy : width - rank ≤ (2 * length - 8) * (rank + 1)
  · apply Nat.le_add_right_of_le
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos rank)
    rw [Nat.choose_succ_right_eq, Nat.mul_comm (2 * length - 8), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ easy
  rw [show 2 * length - 8 = (2 * length - 9) + 1 by omega, Nat.add_mul, one_mul] at easy
  have low := Nat.mul_le_mul_left (2 * length - 9) (show 4 ≤ rank + 1 by omega)
  obtain rfl : rank = 3 := by
    by_contra other
    have := Nat.mul_le_mul_left (2 * length - 9) (show 5 ≤ rank + 1 by omega)
    omega
  have first := Nat.choose_succ_right_eq width 3
  have second := Nat.choose_succ_right_eq width 2
  change width.choose 4 * 4 = width.choose 3 * _ at first
  change width.choose 3 * 3 = width.choose 2 * _ at second
  rcases (show length = 8 ∨ length = 9 by omega) with rfl | rfl
  · have := Nat.mul_le_mul_left (width.choose 3) (show width - 3 ≤ 35 by omega)
    have := Nat.mul_le_mul_left (width.choose 2) (show width - 2 ≤ 36 by omega)
    change width.choose 4 ≤ 8 * width.choose 3 + 9 * width.choose 2
    omega
  · have := Nat.mul_le_mul_left (width.choose 3) (show width - 3 ≤ 41 by omega)
    have := Nat.mul_le_mul_left (width.choose 2) (show width - 2 ≤ 42 by omega)
    change width.choose 4 ≤ 10 * width.choose 3 + 9 * width.choose 2
    omega

theorem double_jump (long : 8 ≤ length) (large : 3 ≤ rank)
    (enough : 2 * length ≤ free + 2) (near : free + 15 ≤ 6 * length)
    (atRank : above + 3 + rank = order) (count : width + 1 = free + 2 * rank) :
    jump (depth length above 0) (width + 2) order ≤
      fastPad (trimmed length above) (width + 1) order +
        fastPad (depth length (above + 1) 0) width order := by
  have first : fastPad (spike (above + 2) 1) width order ≤
      fastPad (spike (above + 3) (2 * length - 8)) width order +
        fastPad (spike (above + 4) 9) width order := by
    simp only [fastPad_spike, one_mul, ite_eq_left (show above + 2 ≤ order by omega),
      ite_eq_left (show above + 3 ≤ order by omega), ite_eq_left (show above + 4 ≤ order by omega),
      show order - (above + 2) = rank + 1 by omega, show order - (above + 3) = rank by omega,
      show order - (above + 4) = rank - 1 by omega]
    exact double_left long large near count
  have last := right_weight (length := length) (above := above) (free := width)
    (order := order) (by omega) (by omega)
  have bound := fastPad_mono (first := fun degree => _)
    (fun degree => double_coeff long above degree) width order
  simp only [fastPad_add] at bound
  rw [jump, fastPad_shift, fastPad_shift, fastPad_shift]
  change fastPad (pascal (pascal (flag length above 0))) width order ≤ _
  omega

theorem seventh_rounds (long : 8 ≤ length) (large : 3 ≤ rank)
    (enough : 2 * length ≤ free + 2) (near : free + 15 ≤ 6 * length)
    (atRank : above + 2 + rank = order) :
    ∃ room, fastPad (depth length above 0) (free + 2 * rank - 1) order < room ∧
      SlicedTail length order (2 * above) (free + 2 * rank) room := by
  induction rank, large using Nat.le_induction generalizing above with
  | base =>
    rw [← atRank, show free + 2 * 3 - 1 = free + 5 by omega]
    exact third_round long enough near above
  | succ rank large ih =>
    obtain ⟨room, peak, later⟩ := ih (above := above + 1) (by omega)
    let width := free + 2 * rank - 1
    have count : width + 1 = free + 2 * rank := by unfold width; omega
    have second := trimmed_jump (length := length) (by omega) above width order
    have first := double_jump long large enough near (above := above) (order := order)
      (by omega) count
    rw [← count] at later
    change fastPad (depth length (above + 1) 0) width order < room at peak
    have mid := later.second (above := above) (by omega) (by omega) (by omega)
    have result := mid.first (by omega) (by omega) (by
      rw [show width + 1 + 1 = width + 2 by omega]
      omega)
    rw [show width + 1 + 1 = width + 2 by omega] at result
    rw [show free + 2 * (rank + 1) - 1 = width + 2 by omega,
      show free + 2 * (rank + 1) = width + 3 by omega]
    exact ⟨_, by omega, result⟩

theorem seventh_band (long : 8 ≤ length) (large : 5 ≤ order)
    (lower : 2 * order + 3 * length ≤ length + (remaining + 1) + 6)
    (upper : length + (remaining + 1) + 19 ≤ 2 * order + 7 * length)
    (above : blockCap order remaining (length + 1) < goal)
    (below : goal ≤ blockCap order (remaining + 1) length) :
    ∃ points : Points, points.card = length + (remaining + 1) ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  let rank := order - 2
  let free := remaining + 1 - 2 * rank
  have atRank : 0 + 2 + rank = order := by unfold rank; omega
  have count : free + 2 * rank = remaining + 1 := by unfold free; omega
  obtain ⟨room, peak, finish⟩ := seventh_rounds (free := free) long (by omega)
    (by omega) (by omega) atRank
  rw [count, Nat.add_sub_cancel] at peak
  rw [count, mul_zero] at finish
  have gap := first_peak (length := length) (by omega) remaining order
  change blockCap order remaining (length + 1) + fastPad (depth length 0 0) remaining order =
      blockCap order (remaining + 1) length at gap
  have start : SlicedState length 0 (block length) :=
    ⟨⟨0, 0, Edges.block length⟩, TopSlices.block length⟩
  obtain ⟨points, number, kept, result⟩ := finish _ start
    (blockCap order (remaining + 1) length - goal) (by omega)
  rw [block_padded] at result
  exact ⟨points, by omega, kept, by omega⟩

end RestrictedSums.Chain
