module

public import RestrictedSums.LongBlock
public import RestrictedSums.Threefold
public import RestrictedSums.UnitTail

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length above order rank free width remaining size goal : ℕ}

theorem wide_coeff (long : 5 ≤ length) (above degree : ℕ) :
    pascal (flag length above 1) degree + spike (above + 3) (length - 4) degree +
        spike (above + 4) 2 degree ≤
      depth length (above + 1) 0 degree + spike (above + 2) 1 degree +
        spike (above + length + 1) 1 degree := by
  by_cases special : degree = above + 4
  · subst degree
    rw [pascal, depth, ite_eq_left (by omega),
      show above + 3 + 1 - (above + 1) - 1 - 0 = 2 by omega,
      show above + 3 + 1 - (above + 1) = 3 by omega]
    unfold spike flag
    split_ifs <;> omega
  rw [show spike (above + 4) 2 degree = 0 by simp [spike, special], add_zero]
  exact after_B_coeff (by omega) above degree

theorem wide_left (long : 5 ≤ length) (enough : 2 ≤ free)
    (near : free + 3 ≤ 2 * length ∨ length = 5 ∧ free ≤ 9 ∧ 6 ≤ rank ∨
      length = 9 ∧ free ≤ 18 ∧ 3 ≤ rank ∨ length = 12 ∧ free ≤ 24 ∧ 2 ≤ rank)
    (count : width + 1 = free + 2 * rank) :
    width.choose (rank + 1) ≤ (length - 3) * width.choose rank +
      2 * (if rank = 0 then 0 else width.choose (rank - 1)) + 2 * (free + 1) := by
  by_cases zero : rank = 0
  · subst rank
    rw [Nat.choose_one_right]
    omega
  by_cases one : rank = 1
  · subst rank
    have bound : width.choose 2 ≤ ((length - 3) + 2) * width := by
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1 + 1)
      rw [Nat.choose_succ_right_eq, Nat.choose_one_right, Nat.mul_comm (length - 3 + 2),
        Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.choose_one_right, show 1 + 1 = 2 by decide]
    rw [Nat.add_mul] at bound
    omega
  by_cases small : width - rank ≤ (length - 3) * (rank + 1)
  · apply Nat.le_add_right_of_le
    apply Nat.le_add_right_of_le
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos rank)
    rw [Nat.choose_succ_right_eq, Nat.mul_comm (length - 3), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ small
  rcases near with near | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
  case inr.inl => omega
  case inr.inr.inl => omega
  case inr.inr.inr => omega
  have limits : length ≤ 6 ∧ rank ≤ 3 := by
    have first := Nat.mul_le_mul_left (length - 4) (show 3 ≤ rank + 1 by omega)
    rw [show length - 3 = (length - 4) + 1 by omega, Nat.add_mul, one_mul] at small
    by_cases five : length = 5
    · subst length; omega
    have second := Nat.mul_le_mul_right (rank + 1) (show 2 ≤ length - 4 by omega)
    omega
  rcases (show length = 5 ∨ length = 6 by omega) with rfl | rfl <;>
    rcases (show rank = 2 ∨ rank = 3 by omega) with rfl | rfl
  · rcases (show free = 6 ∨ free = 7 by omega) with rfl | rfl
    · obtain rfl : width = 9 := by omega
      decide
    · obtain rfl : width = 10 := by omega
      decide
  · obtain rfl : free = 7 := by omega
    obtain rfl : width = 12 := by omega
    decide
  · obtain rfl : free = 9 := by omega
    obtain rfl : width = 12 := by omega
    decide
  · omega

theorem wide_jump (long : 5 ≤ length) (enough : 2 ≤ free)
    (near : free + 3 ≤ 2 * length ∨ length = 5 ∧ free ≤ 9 ∧ 6 ≤ rank ∨
      length = 9 ∧ free ≤ 18 ∧ 3 ≤ rank ∨ length = 12 ∧ free ≤ 24 ∧ 2 ≤ rank)
    (atRank : above + 3 + rank = order) (count : width + 1 = free + 2 * rank) :
    jump (depth length above 1) (width + 1) order ≤
      fastPad (depth length (above + 1) 0) width order +
        jump (depth length (above + 1) 0) width order + 2 * (free + 1) := by
  have first : fastPad (spike (above + 2) 1) width order ≤
      fastPad (spike (above + 3) (length - 4)) width order +
      fastPad (spike (above + 3) 1) width order +
      fastPad (spike (above + 4) 2) width order + 2 * (free + 1) := by
    have bound := wide_left long enough near count
    simp only [fastPad_spike, one_mul, ite_eq_left (show above + 2 ≤ order by omega),
      ite_eq_left (show above + 3 ≤ order by omega),
      show order - (above + 2) = rank + 1 by omega, show order - (above + 3) = rank by omega,
      show order - (above + 4) = rank - 1 by omega]
    rw [show length - 3 = (length - 4) + 1 by omega, Nat.add_mul, one_mul] at bound
    split <;> split at bound <;> omega
  rw [jump, fastPad_shift]
  have bound := fastPad_mono (first := fun degree => _)
    (fun degree => wide_coeff long above degree) width order
  simp only [fastPad_add] at bound
  have extra := endpoints (length := length) (by omega) above width order
  have last := right_weight (length := length) (above := above) (free := width)
    (order := order) (by omega) (by omega)
  change fastPad (pascal (flag length above 1)) width order ≤ _
  omega

theorem fastPad_last {values : ℕ → ℕ} (early : ∀ degree < order, values degree = 0) (free : ℕ) :
    fastPad values free order = values order := by
  rw [fastPad_sum, sum_range_succ, Nat.sub_self, Nat.choose_zero_right, mul_one,
    sum_eq_zero, zero_add]
  intro degree member
  rw [early degree (mem_range.mp member), zero_mul]

theorem fastPad_drop {values : ℕ → ℕ} (zero : values 0 = 0) (free order : ℕ) :
    fastPad values free (order + 1) = fastPad (fun degree => values (degree + 1)) free order := by
  rw [fastPad_sum, fastPad_sum, sum_range_succ', zero, zero_mul, add_zero]
  simp only [Nat.add_sub_add_right]

theorem row_drop (length step degree : ℕ) :
    row length (step + 2) (degree + 1) = row length step degree := by
  rw [row, row, show (step + 2) / 2 = step / 2 + 1 by omega,
    show (step + 2) % 2 = step % 2 by omega, depth, depth,
    show degree + 1 - (step / 2 + 1) = degree - step / 2 by omega]
  split_ifs <;> omega

theorem capacity_drop (length order free room step steps : ℕ) :
    capacity length (order + 1) free room (step + 2) steps =
      capacity length order free room step steps := by
  induction steps generalizing step with
  | zero => rfl
  | succ steps ih =>
    rw [capacity, capacity, show step + 2 + 1 = step + 1 + 2 by omega, ih, extendRoom, extendRoom,
      jump, jump, fastPad_drop (by simp [row, depth]), fastPad_drop
        (values := row length (step + 2)) (by simp [row, depth])]
    simp only [row_drop]

def startCheck (length free rank : ℕ) :=
  let width := free + 2 * rank - 1
  let peak := fastPad (depth length 0 0) width (2 + rank)
  let gap := jump (depth length 0 0) width (2 + rank)
  decide (peak + gap + 2 * (free + 1) ≤
    capacity length (2 + rank) free (2 * (length + (free - 2))) 0 (2 * rank))

def fiveCheck := startCheck 5

theorem five_start_checked : [8, 9].all (fun free => (List.range 7).all (fiveCheck free)) = true := by
  decide +kernel

theorem nine_start_checked : (List.range' 16 3).all
    (fun free => (List.range 4).all (startCheck 9 free)) = true := by
  decide +kernel

theorem twelve_start_checked : (List.range' 22 3).all
    (fun free => (List.range 3).all (startCheck 12 free)) = true := by
  decide +kernel

theorem checked_start (checked : startCheck length free rank = true)
    (atRank : above + 2 + rank = order) :
    let width := free + 2 * rank - 1
    fastPad (depth length above 0) width order + jump (depth length above 0) width order +
      2 * (free + 1) ≤ capacity length order free (2 * (length + (free - 2))) (2 * above) (2 * rank) := by
  dsimp only
  induction above generalizing order with
  | zero =>
    rw [startCheck, decide_eq_true_eq] at checked
    rw [← atRank, zero_add, mul_zero]
    exact checked
  | succ above ih =>
    obtain ⟨prev, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : order ≠ 0)
    have drop : ∀ degree, depth length (above + 1) 0 (degree + 1) = depth length above 0 degree := by
      intro degree
      rw [depth, depth, show degree + 1 - (above + 1) = degree - above by omega]
      split_ifs <;> omega
    rw [show 2 * (above + 1) = 2 * above + 2 by omega, capacity_drop,
      fastPad_drop (by simp [depth]), jump, fastPad_drop (by simp [depth])]
    simp only [drop]
    exact ih (by omega)

theorem five_start (range : free = 8 ∨ free = 9) (short : rank ≤ 6)
    (atRank : above + 2 + rank = order) :
    let width := free + 2 * rank - 1
    fastPad (depth 5 above 0) width order + jump (depth 5 above 0) width order +
      2 * (free + 1) ≤ capacity 5 order free (2 * (5 + (free - 2))) (2 * above) (2 * rank) := by
  have check := List.all_eq_true.mp five_start_checked free (by simpa using range)
  exact checked_start (List.all_eq_true.mp check rank (List.mem_range.mpr (by omega))) atRank

theorem wide_capacity (long : 5 ≤ length) (enough : 2 ≤ free)
    (near : free + 3 ≤ 2 * length ∨ length = 5 ∧ free ≤ 9 ∨ length = 9 ∧ free ≤ 18 ∨
      length = 12 ∧ free ≤ 24)
    (atRank : above + 2 + rank = order) :
    let first := depth length above 0
    let width := free + 2 * rank - 1
    fastPad first width order + jump first width order + 2 * (free + 1) ≤
      capacity length order free (2 * (length + (free - 2))) (2 * above) (2 * rank) := by
  dsimp only
  induction rank generalizing above with
  | zero =>
    have early : ∀ degree < order, depth length above 0 degree = 0 := by
      intro degree within
      rw [depth, ite_eq_right (by omega)]
    rw [mul_zero, capacity, fastPad_last early, jump,
      fastPad_last (fun degree within => by rw [early degree within, zero_min]),
      depth, ite_eq_left (by omega), show order - above - 1 - 0 = 1 by omega,
      show order - above = 2 by omega, one_mul]
    omega
  | succ rank ih =>
    by_cases early : length = 5 ∧ 8 ≤ free ∧ rank < 6
    · obtain ⟨rfl, _, _⟩ := early
      exact five_start (by omega) (by omega) atRank
    by_cases nine : length = 9 ∧ 16 ≤ free ∧ rank < 3
    · obtain ⟨rfl, _, _⟩ := nine
      have check := List.all_eq_true.mp nine_start_checked free (List.mem_range'_1.mpr (by omega))
      exact checked_start (List.all_eq_true.mp check (rank + 1) (List.mem_range.mpr (by omega))) atRank
    by_cases twelve : length = 12 ∧ 22 ≤ free ∧ rank < 2
    · obtain ⟨rfl, _, _⟩ := twelve
      have check := List.all_eq_true.mp twelve_start_checked free (List.mem_range'_1.mpr (by omega))
      exact checked_start (List.all_eq_true.mp check (rank + 1) (List.mem_range.mpr (by omega))) atRank
    have later := ih (above := above + 1) (by omega)
    have second := wide_jump long enough (by omega) (above := above) (order := order)
      (rank := rank) (width := free + 2 * rank - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at second
    have first := jump_after_A length above (free + 2 * rank) order
    have secondRow : row length (2 * above + 1) = depth length above 1 := by
      rw [row, show (2 * above + 1) / 2 = above by omega, show (2 * above + 1) % 2 = 1 by omega]
    have firstRow : row length (2 * above) = depth length above 0 := by
      rw [row, show 2 * above / 2 = above by omega, show 2 * above % 2 = 0 by omega]
    rw [show free + 2 * (rank + 1) - 1 = free + 2 * rank + 1 by omega,
      show 2 * (rank + 1) = 2 * rank + 2 by omega, capacity, capacity,
      show 2 * above + 1 + 1 = 2 * (above + 1) by omega, ← Nat.add_assoc free (2 * rank) 1,
      secondRow, firstRow]
    unfold extendRoom
    rw [ite_eq_left (And.intro (by omega) (second.trans later)), ite_eq_left ⟨by omega, by omega⟩]
    omega

theorem wide_start_band (long : 5 ≤ length) (large : 3 ≤ order)
    (half : 2 * order ≤ length + (remaining + 1))
    (near : length + (remaining + 1) ≤ 2 * order + max 10 (3 * length - 7) ∨
      length = 9 ∧ length + (remaining + 1) ≤ 2 * order + 23 ∨
      length = 12 ∧ length + (remaining + 1) ≤ 2 * order + 32)
    (above : blockCap order remaining (length + 1) < goal)
    (below : goal ≤ blockCap order (remaining + 1) length) :
    ∃ points : Points, points.card = length + (remaining + 1) ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  by_cases short : length + (remaining + 1) + 5 ≤ 2 * order + 2 * length
  · exact long_band (by omega) half short above below
  let pairs := order - 2
  let free := remaining + 1 - 2 * pairs
  have atRank : 0 + 2 + pairs = order := by unfold pairs; omega
  have count : 2 * pairs + free = remaining + 1 := by unfold free; omega
  have space := wide_capacity long (free := free) (by omega) (by omega) atRank
  rw [show free + 2 * pairs - 1 = remaining by omega, mul_zero] at space
  have gap := first_peak (length := length) (by omega) remaining order
  change blockCap order remaining (length + 1) + fastPad (depth length 0 0) remaining order =
      blockCap order (remaining + 1) length at gap
  have finish := paired_tail (length := length) (pairs := pairs) (order := order)
    (by omega) (by omega) (by omega) (free - 2)
  rw [Nat.sub_add_cancel (by omega)] at finish
  obtain ⟨points, size, kept, result⟩ := block_tail_interval
    (amount := blockCap order (remaining + 1) length - goal) (by omega) finish (by omega)
  rw [count] at result
  exact ⟨points, by omega, kept, by omega⟩

theorem wide_band_or_nine (long : 5 ≤ length) (large : 3 ≤ order)
    (half : 2 * order ≤ length + (remaining + 1))
    (near : length + (remaining + 1) ≤ 2 * order + max 10 (3 * length - 7) ∨
      length = 9 ∧ length + (remaining + 1) ≤ 2 * order + 23)
    (above : blockCap order remaining (length + 1) < goal)
    (below : goal ≤ blockCap order (remaining + 1) length) :
    ∃ points : Points, points.card = length + (remaining + 1) ∧ block length ⊆ points ∧
      (sums order points).card = goal :=
  wide_start_band long large half (near.imp_right Or.inl) above below

theorem wide_band (long : 5 ≤ length) (large : 3 ≤ order)
    (half : 2 * order ≤ length + (remaining + 1))
    (near : length + (remaining + 1) ≤ 2 * order + max 10 (3 * length - 7))
    (above : blockCap order remaining (length + 1) < goal)
    (below : goal ≤ blockCap order (remaining + 1) length) :
    ∃ points : Points, points.card = length + (remaining + 1) ∧ block length ⊆ points ∧
      (sums order points).card = goal :=
  wide_band_or_nine long large half (.inl near) above below

theorem wide_spectrum (long : 5 ≤ length) (within : length ≤ size)
    (half : 2 * order ≤ size) (near : size ≤ 2 * order + max 10 (3 * length - 7))
    (start : ℤ) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums order points).card = goal ∧ (sums (size - order) points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ blockCap order (size - length) length := by
  apply spectrum_of_interval (by omega) within
  intro low high
  by_cases small : order ≤ 3
  · have result := block_spectrum_of_le_three small length (size - length) goal (by omega)
    rw [Nat.add_sub_of_le within] at result
    exact result.mpr ⟨low, high⟩
  refine interval_from_bands (Nat.add_sub_of_le within) (by omega) ?_ low high
  intro index rest large count above below
  rw [← count]
  exact wide_band (by omega) (by omega) (by omega) (by omega) above below

end RestrictedSums.Chain
