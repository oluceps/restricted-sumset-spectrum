module

public import RestrictedSums.InitialJump
import RestrictedSums.SeparatedUnion
import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {base larger : Points} {length free order goal : ℕ}

theorem four_series : (1 + X : ℕ[X]) ^ 4 = series (block (4 : ℕ)) + X ^ 2 := by
  ext degree
  rw [coeff_one_add_X_pow, Nat.cast_id, coeff_add, coeff_series, ← blockValue_eq 4, coeff_X_pow]
  by_cases high : 4 < degree
  · simp [Nat.choose_eq_zero_of_lt high, blockValue, not_le.mpr high, show degree ≠ 2 by omega]
  rcases (show degree = 0 ∨ degree = 1 ∨ degree = 2 ∨ degree = 3 ∨ degree = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> decide

theorem reserve_four (nonneg : ∀ point ∈ base, 0 ≤ point) :
    ∃ larger : Points, base ⊆ larger ∧ (∀ point ∈ larger, 0 ≤ point) ∧
      larger.card = base.card + 4 ∧ series larger = series base * series (block (4 : ℕ)) := by
  obtain ⟨scale, shift, positive, inside, number, counts⟩ :=
    exists_separatedUnion base (block (4 : ℕ)) 0
  rw [card_block] at number
  refine ⟨_, inside, ?_, number, ?_⟩
  · intro point member
    rcases mem_union.mp member with old | added
    · exact nonneg point old
    obtain ⟨item, mem, rfl⟩ := mem_image.mp added
    exact (positive item mem).le
  ext degree
  rw [coeff_series, counts, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_series]

theorem reserve_loss (product : series larger = series base * series (block (4 : ℕ)))
    (enough : 4 ≤ free) (large : 2 ≤ order) :
    paddedCard larger (free - 4) order + paddedCard base (free - 4) (order - 2) =
      paddedCard base free order := by
  have equation : series base * (1 + X) ^ free =
      series larger * (1 + X) ^ (free - 4) + series base * (1 + X) ^ (free - 4) * X ^ 2 := by
    conv_lhs => rw [show free = 4 + (free - 4) by omega, pow_add, four_series]
    rw [product]
    ring
  unfold paddedCard
  rw [equation, coeff_add, coeff_mul_X_pow', ite_eq_left large]

theorem reserve_bound (product : series larger = series base * series (block (4 : ℕ)))
    (enough : 4 ≤ free) (large : 2 ≤ order) :
    paddedCard base free order ≤ 2 * paddedCard larger (free - 4) order := by
  have split := reserve_loss product enough large
  have bound : paddedCard base (free - 4) (order - 2) ≤ paddedCard larger (free - 4) order := by
    unfold paddedCard
    conv_rhs =>
      rw [product, mul_comm (series base), mul_assoc, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine le_trans ?_ (single_le_sum (fun index _ => Nat.zero_le _)
      (mem_range.mpr (show 2 < order + 1 by omega)))
    rw [coeff_series, ← blockValue_eq 4, show blockValue 4 2 = 5 by decide]
    dsimp only
    omega
  omega

def Prepared (size length order goal : ℕ) (base : Points) :=
  let slots := size - base.card
  block length ⊆ base ∧ (∀ point ∈ base, 0 ≤ point) ∧
    base.card ≤ max 11 (length + 1) ∧ goal ≤ paddedCard base slots order ∧
    paddedCard base slots order - goal < paddedCard base (slots - 4) (order - 2)

theorem move_first (long : 3 ≤ length) (large : 2 ≤ order) (space : order ≤ free)
    (above : blockCap order free (length + 1) < goal)
    (below : goal ≤ blockCap order (free + 1) length) :
    ∃ (base : Points) (rest : ℕ), block length ⊆ base ∧ (∀ point ∈ base, 0 ≤ point) ∧
      base.card = length + 1 ∧ goal + rest = paddedCard base free order ∧
      rest < startRoom length free order := by
  let top := blockCap order (free + 1) length
  have peak := first_peak long free order
  have positive := start_positive long space
  obtain ⟨shift, rest, fits, equal⟩ := split_debit (row length 0) free order
    (room := startRoom length free order) (amount := top - goal) (jump_start large _ _)
    positive (by unfold top; omega)
  let point : ℤ := ↑(length + shift)
  let base := insert point (block length)
  have number : base.card = length + 1 := by
    unfold base
    rw [card_insert_of_notMem (notMem_block (by unfold point; omega)), card_block]
  have nonneg : ∀ item ∈ base, 0 ≤ item := by
    intro item member
    rcases mem_insert.mp member with rfl | inside
    · unfold point
      omega
    exact (mem_Icc.mp inside).1
  have paid := Edges.padded_step (side := 0) (Edges.block length) long (by decide) shift free order
  rw [show inserted length 0 0 shift 0 0 = point by simp [inserted, point], block_padded] at paid
  change paddedCard base free order + debit (row length 0) free order shift = top at paid
  exact ⟨base, rest, subset_insert _ _, nonneg, number, by unfold top at *; omega, fits⟩

theorem prepare_band (long : 3 ≤ length) (large : 4 ≤ order)
    (enough : 8 ≤ free) (space : order ≤ free)
    (above : blockCap order free (length + 1) < goal)
    (below : goal ≤ blockCap order (free + 1) length) :
    ∃ base, Prepared (length + (free + 1)) length order goal base := by
  obtain ⟨base, rest, kept, nonneg, number, difference, fits⟩ :=
    move_first long (by omega) space above below
  obtain ⟨wide, bound⟩ := start_bound long (by omega : 4 ≤ free) number order
  by_cases done : rest < paddedCard base (free - 4) (order - 2)
  · refine ⟨base, ?_⟩
    simp only [Prepared, show length + (free + 1) - base.card = free by omega]
    exact ⟨kept, nonneg, by omega, by omega, by omega⟩
  have short : length ≤ 6 := by
    by_contra! far
    exact done (fits.trans_le (wide far))
  obtain ⟨larger, inside, nonnegative, count, product⟩ := reserve_four nonneg
  have loss := reserve_loss product (by omega : 4 ≤ free) (by omega : 2 ≤ order)
  have room := reserve_bound product (by omega : 4 ≤ free - 4) (by omega : 2 ≤ order - 2)
  refine ⟨larger, ?_⟩
  simp only [Prepared, show length + (free + 1) - larger.card = free - 4 by omega]
  exact ⟨kept.trans inside, nonnegative, by omega, by omega, by omega⟩

theorem prepare_short {excess : ℕ} (large : 5 ≤ order) (far : 33 ≤ excess)
    (long : 3 ≤ length) (short : 7 * length ≤ excess + 18)
    (count : length + (free + 1) = 2 * order + excess)
    (above : blockCap order free (length + 1) < goal)
    (below : goal ≤ blockCap order (free + 1) length) :
    ∃ base : Points, Prepared (2 * order + excess) length order goal base ∧
      2 * order + (excess - max 11 ((excess + 25) / 7)) ≤ 2 * order + excess - base.card := by
  obtain ⟨base, ready⟩ := prepare_band long (by omega) (by omega) (by omega) above below
  rw [count] at ready
  exact ⟨base, ready, by have := ready.2.2.1; omega⟩

def GapFilling (order excess limit : ℕ) : Prop :=
  ∀ base : Points, (∀ point ∈ base, 0 ≤ point) → base.card ≤ limit →
    let slots := 2 * order + excess - base.card
    ∀ amount < paddedCard base (slots - 4) (order - 2),
      ∃ points : Points, base ⊆ points ∧ points.card = 2 * order + excess ∧
        (sums order points).card + amount = paddedCard base slots order

theorem band_of_gap {excess limit : ℕ} (large : 5 ≤ order) (far : 33 ≤ excess) (long : 3 ≤ length)
    (used : max 11 (length + 1) ≤ limit) (fits : limit ≤ excess)
    (count : length + (free + 1) = 2 * order + excess) (fill : GapFilling order excess limit)
    (above : blockCap order free (length + 1) < goal)
    (below : goal ≤ blockCap order (free + 1) length) :
    ∃ points : Points, points.card = 2 * order + excess ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  obtain ⟨base, ready⟩ := prepare_band long (by omega) (by omega) (by omega) above below
  rw [count] at ready
  obtain ⟨kept, nonneg, few, upper, rest⟩ := ready
  obtain ⟨points, inside, number, result⟩ := fill base nonneg (few.trans used) _ rest
  exact ⟨points, number, kept.trans inside, by omega⟩

end RestrictedSums.Chain
