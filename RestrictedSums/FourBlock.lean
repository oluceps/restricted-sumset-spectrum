module

public import RestrictedSums.CompactInterval
public import RestrictedSums.Central
public import RestrictedSums.UnitTail

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {order above rank goal excess free room steps : ℕ}

theorem last_unit {used : ℕ} (large : 2 ≤ order) (enough : order ≤ used) :
    Finish order used 2 2 := by
  intro base size amount fits
  obtain ⟨prev, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : order ≠ 0)
  have far : mass base < |mass base + 1| :=
    lt_of_lt_of_le (by omega : mass base < mass base + 1) (le_abs_self _)
  obtain ⟨fresh, equal⟩ := free_insertion far
  let middle := insert (mass base + 1) base
  have count : middle.card = used + 1 := by
    unfold middle
    rw [card_insert_of_notMem fresh, size]
  obtain ⟨point, outside, loss⟩ := exists_insert_adjacent middle
    (order := prev) (by omega) (by omega) amount (by omega)
  refine ⟨insert point middle, (subset_insert _ _).trans (subset_insert _ _),
    by rw [card_insert_of_notMem outside, count], ?_⟩
  rw [paddedCard, pow_two, ← mul_assoc, ← equal, mul_add, mul_one, coeff_add, coeff_mul_X,
    coeff_series, coeff_series]
  exact loss

theorem four_ratio (rank : ℕ) :
    centralWeight 4 (rank + 2) + centralWeight 4 rank ≤ 5 * centralWeight 4 (rank + 1) := by
  have first : 3 * centralWeight 4 rank ≤ centralWeight 4 (rank + 1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos rank) (Nat.succ_pos (rank + 4)))
    rw [central_ratio_eq, Nat.mul_right_comm 3]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have next : 3 * centralWeight 4 (rank + 2) ≤ 14 * centralWeight 4 (rank + 1) := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (Nat.succ_pos (rank + 1)) (Nat.succ_pos (rank + 1 + 4)))
    rw [Nat.mul_assoc, central_ratio_eq, ← Nat.mul_assoc, Nat.mul_right_comm 14]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  omega

theorem four_rows (above : ℕ) :
    let first := row 4 (2 * above)
    let second := row 4 (2 * above + 1)
    let base := pascal (spike (above + 2) 1)
    (fun degree => min (first degree) 1) = base ∧
    first = (fun degree => base degree + base degree) ∧
    second = pascal base ∧
    (fun degree => min (second degree) 1 + spike (above + 3) 1 degree) = second := by
  dsimp only [row]
  rw [show 2 * above / 2 = above by omega, show 2 * above % 2 = 0 by omega,
    show (2 * above + 1) / 2 = above by omega, show (2 * above + 1) % 2 = 1 by omega]
  suffices pointwise : ∀ degree,
      let first := depth 4 above 0 degree
      let second := depth 4 above 1 degree
      let base := pascal (spike (above + 2) 1)
      min first 1 = base degree ∧ first = base degree + base degree ∧
        second = pascal base degree ∧ min second 1 + spike (above + 3) 1 degree = second from
    ⟨funext fun degree => (pointwise degree).1, funext fun degree => (pointwise degree).2.1,
      funext fun degree => (pointwise degree).2.2.1, funext fun degree => (pointwise degree).2.2.2⟩
  intro degree
  have twice (degree : ℕ) :
      pascal (spike (above + 2) 1) degree = spike (above + 2) 1 degree + spike (above + 3) 1 degree := by
    cases degree <;> simp [pascal, spike]
  have second (degree : ℕ) :
      pascal (pascal (spike (above + 2) 1)) degree =
        spike (above + 2) 1 degree + spike (above + 3) 2 degree + spike (above + 4) 1 degree := by
    cases degree with
    | zero => simp [pascal, spike]
    | succ degree =>
      rw [pascal, twice, twice]
      unfold spike
      split_ifs <;> omega
  dsimp only
  rw [second, twice]
  unfold spike depth
  by_cases inside : above + 2 ≤ degree ∧ degree ≤ above + 4
  · rw [ite_eq_left inside, ite_eq_left inside]
    rcases (show degree = above + 2 ∨ degree = above + 3 ∨ degree = above + 4 by omega) with
      rfl | rfl | rfl <;> simp
  · rw [ite_eq_right inside, ite_eq_right inside]
    split_ifs <;> omega

theorem four_extend (atRank : above + 2 + rank = order)
    (count : free + steps + 2 = 2 * rank + excess)
    (tail : jump (row 4 (2 * above + 1)) (free + steps) order ≤
      capacity 4 order free room (2 * (above + 1)) steps)
    (positive : 0 < capacity 4 order free room (2 * (above + 1)) steps) :
    capacity 4 order free room (2 * above) (steps + 2) =
      3 * centralWeight excess rank + capacity 4 order free room (2 * (above + 1)) steps := by
  obtain ⟨flagEq, first, second, _⟩ := four_rows above
  have weight : fastPad (spike (above + 2) 1) (free + steps + 2) order =
      centralWeight excess rank := by
    rw [count, fastPad_spike, ite_eq_left (by omega), one_mul,
      show order - (above + 2) = rank by omega]
    rfl
  have firstJump : jump (row 4 (2 * above)) (free + steps + 1) order =
      centralWeight excess rank := by
    rw [jump, flagEq, ← fastPad_shift]
    exact weight
  rw [capacity, capacity, show 2 * above + 1 + 1 = 2 * (above + 1) by omega,
    ← Nat.add_assoc free steps 1]
  unfold extendRoom
  rw [ite_eq_left (And.intro positive tail), second, ← fastPad_shift, ← fastPad_shift, weight,
    firstJump, ite_eq_left ⟨by omega, by omega⟩, first, fastPad_add, ← fastPad_shift, weight]
  omega

theorem four_round (atRank : above + 2 + rank = order)
    (tail : jump (row 4 (2 * above + 1)) (2 * rank + 2) order ≤
      capacity 4 order 2 2 (2 * (above + 1)) (2 * rank))
    (positive : 0 < capacity 4 order 2 2 (2 * (above + 1)) (2 * rank)) :
    capacity 4 order 2 2 (2 * above) (2 * (rank + 1)) =
      3 * centralWeight 4 rank + capacity 4 order 2 2 (2 * (above + 1)) (2 * rank) := by
  rw [Nat.add_comm _ 2] at tail
  rw [show 2 * (rank + 1) = 2 * rank + 2 by omega]
  exact four_extend atRank (by omega) tail positive

theorem four_jump (atRank : above + 2 + (rank + 1) = order)
    (count : free = 2 * rank + excess) :
    jump (row 4 (2 * above + 1)) free order + centralWeight excess rank =
      centralWeight excess (rank + 1) := by
  have sum := congrArg (fun values => fastPad values free order) (four_rows above).2.2.2
  rw [fastPad_add, (four_rows above).2.2.1, ← fastPad_shift, ← fastPad_shift,
    fastPad_spike, fastPad_spike, ite_eq_left (by omega), ite_eq_left (by omega),
    one_mul, one_mul, show order - (above + 3) = rank by omega,
    show order - (above + 2) = rank + 1 by omega] at sum
  rw [jump, (four_rows above).2.2.1, centralWeight, centralWeight, ← count,
    show 2 * (rank + 1) + excess = free + 1 + 1 by omega]
  exact sum

theorem four_capacity (atRank : above + 2 + rank = order) :
    let room := capacity 4 order 2 2 (2 * above) (2 * (rank + 1))
    centralWeight 4 (rank + 1) ≤ centralWeight 4 rank + room ∧
      3 * centralWeight 4 rank < room := by
  dsimp only
  induction rank generalizing above with
  | zero =>
    have tail : jump (row 4 (2 * above + 1)) 2 order ≤ 2 := by
      have flag := (four_rows above).2.2.2
      have sum := congrArg (fun values => fastPad values 2 order) flag
      rw [fastPad_add, (four_rows above).2.2.1, ← fastPad_shift, ← fastPad_shift,
        fastPad_spike, ite_eq_right (by omega), fastPad_spike, ite_eq_left (by omega),
        show order - (above + 2) = 0 by omega,
        Nat.choose_zero_right, one_mul] at sum
      rw [jump, (four_rows above).2.2.1]
      omega
    rw [four_round atRank (by rw [capacity]; exact tail) (by rw [capacity]; decide), capacity]
    decide
  | succ rank ih =>
    obtain ⟨lower, positive⟩ := ih (above := above + 1) (by omega)
    have jumpEq := four_jump (excess := 4) (free := 2 * (rank + 1) + 2) atRank (by omega)
    rw [four_round atRank (by omega) (by omega), show rank + 1 + 1 = rank + 2 by omega]
    have := four_ratio rank
    omega

theorem four_band (large : 2 ≤ order)
    (above : blockCap order (2 * order - 1) 5 < goal)
    (below : goal ≤ blockCap order (2 * order) 4) :
    ∃ points : Points, points.card = 2 * order + 4 ∧ block 4 ⊆ points ∧
      (sums order points).card = goal := by
  let rank := order - 2
  have atRank : 0 + 2 + rank = order := by unfold rank; omega
  have peak := first_peak (length := 4) (by decide) (2 * order - 1) order
  rw [show 2 * order - 1 + 1 = 2 * order by omega, (four_rows 0).2.1, fastPad_add,
    ← fastPad_shift, fastPad_spike, ite_eq_left (by omega), one_mul,
    show 2 * order - 1 + 1 = 2 * rank + 4 by omega] at peak
  have room := (four_capacity atRank).2
  have fits : blockCap order (2 * order) 4 - goal < capacity 4 order 2 2 0 (2 * (rank + 1)) := by
    change blockCap order (2 * order - 1) 5 + (centralWeight 4 rank + centralWeight 4 rank) =
      blockCap order (2 * order) 4 at peak
    simpa only [mul_zero] using (show blockCap order (2 * order) 4 - goal <
      capacity 4 order 2 2 (2 * 0) (2 * (rank + 1)) by omega)
  obtain ⟨points, count, kept, result⟩ := block_interval (by decide : 3 ≤ 4)
    (last_unit large (by omega)) fits
  rw [show 2 * (rank + 1) + 2 = 2 * order by omega] at result
  exact ⟨points, by omega, kept, by omega⟩

theorem four_late (small : excess ≤ 6) (rank : ℕ) :
    centralWeight excess (rank + 4) + centralWeight excess (rank + 2) ≤
      5 * centralWeight excess (rank + 3) := by
  have first : 3 * centralWeight excess (rank + 2) ≤ centralWeight excess (rank + 3) := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (Nat.succ_pos (rank + 2)) (Nat.succ_pos (rank + 2 + excess)))
    rw [central_ratio_eq, Nat.mul_right_comm 3]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have next : 3 * centralWeight excess (rank + 4) ≤ 14 * centralWeight excess (rank + 3) := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (Nat.succ_pos (rank + 3)) (Nat.succ_pos (rank + 3 + excess)))
    rw [Nat.mul_assoc, central_ratio_eq, ← Nat.mul_assoc, Nat.mul_right_comm 14]
    exact Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left excess small])
  omega

theorem paired_four_capacity (low : 4 ≤ excess) (small : excess ≤ 6)
    (atRank : above + 2 + rank = order) :
    let available := capacity 4 order excess (2 * (excess + 2)) (2 * above) (2 * rank)
    centralWeight excess (rank + 1) ≤ centralWeight excess rank + available ∧
      2 * (excess + 2) + (if rank = 0 then 0 else 3 * centralWeight excess rank) ≤ available := by
  dsimp only
  induction rank generalizing above with
  | zero =>
    simp only [zero_add, mul_zero, capacity, centralWeight, Nat.choose_zero_right, Nat.choose_one_right,
      ite_true]
    omega
  | succ rank ih =>
    obtain ⟨lower, space⟩ := ih (above := above + 1) (by omega)
    have jumpEq := four_jump (excess := excess) (free := excess + 2 * rank) atRank (by omega)
    rw [show 2 * (rank + 1) = 2 * rank + 2 by omega,
      four_extend (excess := excess) atRank (by omega) (by omega) (by omega),
      ite_eq_right (Nat.succ_ne_zero rank)]
    refine ⟨?_, by omega⟩
    rcases rank with _ | _ | rank <;>
      simp only [Nat.add_assoc, Nat.reduceAdd, zero_add] at space lower ⊢
    · have check : centralWeight excess 2 ≤
          4 * centralWeight excess 1 + 2 * (excess + 2) := by
        rcases (show excess = 4 ∨ excess = 5 ∨ excess = 6 by omega) with rfl | rfl | rfl <;> decide
      omega
    · have check : centralWeight excess 3 ≤
          4 * centralWeight excess 2 + 2 * (excess + 2) + 3 * centralWeight excess 1 := by
        rcases (show excess = 4 ∨ excess = 5 ∨ excess = 6 by omega) with rfl | rfl | rfl <;> decide
      rw [ite_eq_right (by decide)] at space
      omega
    · have := four_late small rank
      omega

theorem paired_four_band {remaining : ℕ} (large : 3 ≤ order)
    (low : 4 ≤ excess) (small : excess ≤ 6) (total : 4 + (remaining + 1) = 2 * order + excess)
    (above : blockCap order remaining 5 < goal)
    (below : goal ≤ blockCap order (remaining + 1) 4) :
    ∃ points : Points, points.card = 4 + (remaining + 1) ∧ block 4 ⊆ points ∧
      (sums order points).card = goal := by
  let rank := order - 2
  have atRank : 0 + 2 + rank = order := by unfold rank; omega
  have peak := first_peak (length := 4) (by decide) remaining order
  rw [(four_rows 0).2.1, fastPad_add, ← fastPad_shift, fastPad_spike, ite_eq_left (by omega),
    one_mul, show remaining + 1 = 2 * rank + excess by omega] at peak
  have space := (paired_four_capacity low small atRank).2
  rw [ite_eq_right (by omega), mul_zero] at space
  change blockCap order remaining 5 + (centralWeight excess rank + centralWeight excess rank) =
    blockCap order (2 * rank + excess) 4 at peak
  rw [show remaining + 1 = 2 * rank + excess by omega] at below ⊢
  have finish := paired_tail (length := 4) (pairs := rank) (order := order)
    (by decide) (by omega) (by omega) (excess - 2)
  rw [Nat.sub_add_cancel (by omega), show 4 + (excess - 2) = excess + 2 by omega] at finish
  obtain ⟨points, count, kept, result⟩ := block_tail_interval
    (amount := blockCap order (2 * rank + excess) 4 - goal) (by decide) finish (by omega)
  exact ⟨points, by omega, kept, by omega⟩

end RestrictedSums.Chain
