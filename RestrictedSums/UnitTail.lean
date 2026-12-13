module

public import RestrictedSums.BlockJumps

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {points : Points} {order degree used free : ℕ} {point upper lower : ℤ}

theorem increase_difference (many : 2 * degree + 3 ≤ points.card)
    (high : upper ∈ sums (degree + 1) points) (low : lower ∈ sums degree points) :
    ∃ top ∈ sums (degree + 2) points, ∃ bottom ∈ sums (degree + 1) points,
      upper - lower < top - bottom := by
  obtain ⟨left, first, rfl⟩ := mem_image.mp high
  obtain ⟨right, second, rfl⟩ := mem_image.mp low
  obtain ⟨leftSub, leftSize⟩ := mem_powersetCard.mp first
  obtain ⟨rightSub, rightSize⟩ := mem_powersetCard.mp second
  have room : 1 < (points \ (left ∪ right)).card := by
    have := card_union_le left right
    exact lt_of_lt_of_le (by omega) (le_card_sdiff _ _)
  obtain ⟨one, oneMem, two, twoMem, different⟩ := one_lt_card.mp room
  obtain ⟨large, largeMem, small, smallMem, smaller⟩ :
      ∃ large ∈ points \ (left ∪ right), ∃ small ∈ points \ (left ∪ right), small < large := by
    rcases different.lt_or_gt with less | greater
    · exact ⟨two, twoMem, one, oneMem, less⟩
    · exact ⟨one, oneMem, two, twoMem, greater⟩
  simp only [mem_sdiff, mem_union, not_or] at largeMem smallMem
  refine ⟨large + total left, mem_image.mpr ⟨insert large left, mem_powersetCard.mpr
    ⟨insert_subset largeMem.1 leftSub, by rw [card_insert_of_notMem largeMem.2.1, leftSize]⟩,
      sum_insert largeMem.2.1⟩, small + total right, mem_image.mpr ⟨insert small right,
      mem_powersetCard.mpr ⟨insert_subset smallMem.1 rightSub,
        by rw [card_insert_of_notMem smallMem.2.2, rightSize]⟩, sum_insert smallMem.2.2⟩, ?_⟩
  unfold total
  omega

theorem maximal_difference (many : 2 * order + 1 ≤ points.card)
    (bound : ∀ top ∈ sums (order + 1) points, ∀ bottom ∈ sums order points, top - bottom ≤ point)
    (small : degree < order) (high : upper ∈ sums (degree + 1) points)
    (low : lower ∈ sums degree points) : upper - lower < point := by
  have weak {index : ℕ} (within : index ≤ order) :
      ∀ top ∈ sums (index + 1) points, ∀ bottom ∈ sums index points, top - bottom ≤ point := by
    induction within using Nat.decreasingInduction with
    | self => exact bound
    | of_succ index smaller ih =>
      intro top first bottom second
      obtain ⟨next, highMem, prev, lowMem, bigger⟩ := increase_difference (by omega) first second
      exact bigger.le.trans (ih next highMem prev lowMem)
  obtain ⟨top, first, bottom, second, bigger⟩ := increase_difference (by omega) high low
  exact lt_of_lt_of_le bigger (weak small _ first _ second)

theorem unit_point (positive : 0 < order) (many : 2 * order + 1 ≤ points.card) :
    ∃ point ∉ points, (intersection points point order).card = 1 ∧
      ∀ degree < order, (intersection points point degree).card = 0 := by
  have high : (sums (order + 1) points).Nonempty := (powersetCard_nonempty.mpr (by omega)).image _
  have low : (sums order points).Nonempty := (powersetCard_nonempty.mpr (by omega)).image _
  let top := (sums (order + 1) points).max' high
  let bottom := (sums order points).min' low
  let point := top - bottom
  have upper : ∀ value ∈ sums (order + 1) points, value ≤ top := fun _ mem => le_max' _ _ mem
  have lower : ∀ value ∈ sums order points, bottom ≤ value := fun _ mem => min'_le _ _ mem
  have bound : ∀ high ∈ sums (order + 1) points, ∀ low ∈ sums order points,
      high - low ≤ point := fun _ first _ second => sub_le_sub (upper _ first) (lower _ second)
  refine ⟨point, ?_, ?_, ?_⟩
  · intro member
    have := maximal_difference many bound positive
      (upper := point) (lower := 0) (by rwa [sums_one]) (by simp [sums])
    omega
  · rw [card_eq_one]
    refine ⟨top, ?_⟩
    ext value
    rw [mem_singleton]
    constructor
    · intro member
      obtain ⟨first, next⟩ := mem_inter.mp member
      obtain ⟨other, second, rfl⟩ := mem_image.mp next
      have := upper _ first
      have := lower _ second
      unfold point at *
      omega
    · rintro rfl
      exact mem_inter.mpr ⟨max'_mem _ _, mem_image.mpr
        ⟨bottom, min'_mem _ _, by unfold point; omega⟩⟩
  · intro degree small
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro value member
    obtain ⟨first, next⟩ := mem_inter.mp member
    obtain ⟨other, second, rfl⟩ := mem_image.mp next
    have := maximal_difference many bound small first second
    omega

theorem overlap_padded (fresh : point ∉ points) (values : ℕ → ℕ)
    (zero : values 0 = 0)
    (overlap : ∀ degree < order, (intersection points point degree).card = values (degree + 1))
    (free : ℕ) :
    paddedCard (insert point points) free order + fastPad values free order =
      paddedCard points (free + 1) order := by
  refine insertion_padded values zero ?_ free
  intro degree within
  rw [← overlap degree within]
  exact insertion_count fresh degree

theorem unit_finish (large : 2 ≤ order) (many : 2 * order ≤ used + 1) (free : ℕ) :
    Finish order used free (free + 1) := by
  induction free generalizing used with
  | zero => exact free_finish order used 0
  | succ free ih =>
    intro base size amount fits
    by_cases zero : amount = 0
    · exact free_finish order used (free + 1) base size amount (by omega)
    obtain ⟨prev, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : order ≠ 0)
    obtain ⟨point, fresh, last, earlier⟩ := unit_point (points := base) (order := prev)
      (by omega) (by omega)
    have paid := overlap_padded (order := prev + 1) fresh (spike (prev + 1) 1)
      (by simp [spike]) (by
        intro degree within
        by_cases edge : degree = prev
        · subst degree; simpa [spike] using last
        · rw [earlier degree (by omega), spike, ite_eq_right (by omega)]) free
    rw [fastPad_spike, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right, one_mul] at paid
    obtain ⟨points, kept, count, result⟩ := ih (used := used + 1) (by omega)
      (insert point base) (by rw [card_insert_of_notMem fresh, size]) (amount - 1) (by omega)
    refine ⟨points, (subset_insert _ _).trans kept, by omega, ?_⟩
    rw [← paid, ← result, add_assoc, Nat.sub_add_cancel (by omega)]

theorem right_tail {length pairs : ℕ} (long : 3 ≤ length) (atEnd : pairs + 2 = order)
    (free : ℕ) :
    BlockTail length order (2 * pairs + 1) (free + 1) (length + free) := by
  intro base state amount fits
  rw [BlockState, show (2 * pairs + 1) / 2 = pairs by omega,
    show (2 * pairs + 1) % 2 = 1 by omega] at state
  obtain ⟨lower, upper, edges⟩ := state
  let old := mirror length base
  have flipped : Edges length (pairs + 1) pairs upper lower old := by
    refine ⟨?_, ?_, edges.right, ?_⟩
    · conv_lhs => rw [← mirror_block length]
      exact image_subset_image edges.kept
    · rw [show old = mirror length base from rfl, mirror,
        card_image_of_injective _ sub_right_injective, edges.count]
      omega
    · unfold old
      rw [mirror_twice]
      exact edges.left
  let digit := min amount (length - 1)
  let point : ℤ := order * ((length : ℤ) - 1) - upper - lower + 1 - digit
  have small : (digit : ℤ) ≤ (length : ℤ) - 1 := by unfold digit; omega
  have far : (length : ℤ) - 1 - upper < point := by
    have := flipped.left.nonpos
    have bound := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ order by omega)
      (show 0 ≤ (length : ℤ) - 1 by omega)
    unfold point
    linarith
  have fresh := flipped.fresh far
  have overlap : ∀ degree < order, (intersection old point degree).card =
      spike order digit (degree + 1) := by
    intro degree within
    by_cases last : degree + 1 = order
    · have width : rightEnd length (degree + 1) 1 upper - leftEnd 1 lower point =
          (digit : ℤ) - 1 := by
        rw [last, rightEnd, leftEnd]
        simp [point]
        ring
      rw [flipped.overlap (highIndex := 1) (lowIndex := 1) (by omega) (by omega) (by omega)
        (by omega) (by rw [width]; simp; omega) (by rw [width]; simp; omega),
        Int.card_Icc, spike, ite_eq_left last]
      omega
    rw [spike, ite_eq_right last, card_eq_zero, eq_empty_iff_forall_notMem]
    intro value member
    obtain ⟨first, next⟩ := mem_inter.mp member
    obtain ⟨other, second, rfl⟩ := mem_image.mp next
    have high := flipped.right.coarse (mem_sums_mirror.mpr first)
    have low := flipped.left.coarse second
    have bound := mul_le_mul_of_nonneg_right (show ((degree + 1 : ℕ) : ℤ) ≤ order - 1 by omega)
      (show 0 ≤ (length : ℤ) - 1 by omega)
    unfold point at high
    linarith
  have paid := overlap_padded fresh (spike order digit)
    (by rw [spike, ite_eq_right (by omega)]) overlap free
  rw [fastPad_spike, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right, mul_one] at paid
  have samePad : paddedCard old (free + 1) order = paddedCard base (free + 1) order := by
    rw [paddedCard, paddedCard, show series old = series base from series_mirror ..]
  rw [samePad] at paid
  obtain ⟨points, kept, size, result⟩ := unit_finish (order := order)
    (used := length + (2 * pairs + 1) + 1) (by omega) (by omega) free (insert point old)
    (by rw [card_insert_of_notMem fresh, flipped.count]; omega) (amount - digit)
    (by unfold digit; omega)
  refine ⟨points, by omega, flipped.kept.trans ((subset_insert _ _).trans kept), ?_⟩
  rw [← paid, ← result, add_assoc, Nat.sub_add_cancel (min_le_left ..)]

theorem paired_tail {length pairs : ℕ} (long : 3 ≤ length) (positive : 0 < pairs)
    (atEnd : pairs + 2 = order) (free : ℕ) :
    BlockTail length order (2 * pairs) (free + 2) (2 * (length + free)) := by
  intro base state amount fits
  have finish := right_tail long atEnd free
  by_cases small : amount < length + free
  · obtain ⟨shift, zero⟩ := zero_debit (row length (2 * pairs)) (free + 1) order
    obtain ⟨next, ready, cost⟩ := state.advance long shift (free + 1) order
    obtain ⟨points, count, kept, result⟩ := finish next ready amount small
    rw [zero, add_zero] at cost
    exact ⟨points, by omega, kept, result.trans cost⟩
  rw [BlockState, show 2 * pairs / 2 = pairs by omega, show 2 * pairs % 2 = 0 by omega,
    add_zero] at state
  obtain ⟨upper, lower, edges⟩ := state
  let point : ℤ := (pairs + 1 : ℕ) * ((length : ℤ) - 1) - upper - lower
  have far : (length : ℤ) - 1 - upper < point := by
    have := edges.left.nonpos
    have bound := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ (pairs + 1 : ℕ) by omega)
      (show 0 ≤ (length : ℤ) - 1 by omega)
    unfold point
    linarith
  let values := fun degree => spike (pairs + 1) 1 degree + spike order (length - 1) degree
  have overlap : ∀ degree < order, (intersection base point degree).card =
      values (degree + 1) := by
    intro degree within
    unfold values spike
    by_cases last : degree + 1 = order
    · have width : rightEnd length (degree + 1) 2 upper - leftEnd 1 lower point =
          (length : ℤ) - 2 := by
        rw [last, ← atEnd, rightEnd, leftEnd, show (2 : ℕ).choose 2 = 1 by decide]
        simp [point]
        ring
      rw [edges.overlap (highIndex := 2) (lowIndex := 1) (by omega) (by omega) (by omega)
        (by omega) (by rw [width]; push_cast; omega) (by rw [width]; simp; omega),
        Int.card_Icc, ite_eq_right (by omega), ite_eq_left last]
      omega
    rw [ite_eq_right last]
    by_cases previous : degree = pairs
    · subst degree
      have width : rightEnd length (pairs + 1) 1 upper - leftEnd 0 lower point = 0 := by
        simp [point, rightEnd, leftEnd]
      rw [edges.overlap (highIndex := 1) (lowIndex := 0) (by omega) (by omega)
        (by omega) (by omega) (by rw [width]; simp; omega) (by rw [width]; simp),
        Int.card_Icc, ite_eq_left rfl]
      omega
    rw [ite_eq_right (by omega), add_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro value member
    obtain ⟨first, next⟩ := mem_inter.mp member
    obtain ⟨other, second, rfl⟩ := mem_image.mp next
    have high := edges.right.coarse (mem_sums_mirror.mpr first)
    have low := edges.left.coarse second
    have bound := mul_le_mul_of_nonneg_right (show ((degree + 1 : ℕ) : ℤ) ≤ pairs by omega)
      (show 0 ≤ (length : ℤ) - 1 by omega)
    unfold point at high
    rw [Nat.cast_add pairs, Nat.cast_one] at high
    linarith
  have paid := overlap_padded (edges.fresh far) values
    (by simp [values, spike, show 0 ≠ order by omega]) overlap (free + 1)
  unfold values at paid
  rw [fastPad_add, fastPad_spike, fastPad_spike,
    ite_eq_left (by omega), ite_eq_left le_rfl, show order - (pairs + 1) = 1 by omega,
    Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right, one_mul, mul_one] at paid
  have ready : BlockState length (2 * pairs + 1) (mirror length (insert point base)) := by
    rw [BlockState, show (2 * pairs + 1) / 2 = pairs by omega,
      show (2 * pairs + 1) % 2 = 1 by omega]
    exact ⟨_, _, edges.advance far⟩
  obtain ⟨points, count, kept, result⟩ :=
    finish _ ready (amount - (length + free)) (by omega)
  rw [paddedCard, series_mirror, ← paddedCard] at result
  refine ⟨points, by omega, kept, ?_⟩
  rw [← paid, ← result, add_assoc]
  congr 1
  omega

end RestrictedSums.Chain
