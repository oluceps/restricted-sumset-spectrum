module

public import RestrictedSums.OctetWindow

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length order excess remaining goal : ℕ}

theorem moving_lower {point : ℕ} (right : length + 1 ≤ point) (free order : ℕ) :
    fastPad (movingValue length (length + 1)) free order ≤
      paddedCard (insert (point : ℤ) (block length)) free order := by
  rw [← fastPad_eq (movingValue_eq (show length ≤ point by omega))]
  apply fastPad_mono
  intro degree
  cases degree with
  | zero => exact le_rfl
  | succ degree => rw [movingValue, movingValue]; omega

theorem octet_band (long : 3 ≤ length) (short : length ≤ 8)
    (low : 11 ≤ excess) (high : excess ≤ 23) (large : octetStart excess ≤ order)
    (space : length + 5 ≤ excess) (count : length + (remaining + 1) = 2 * order + excess)
    (above : blockCap order remaining (length + 1) < goal)
    (below : goal ≤ blockCap order (remaining + 1) length) :
    ∃ points : Points, points.card = length + (remaining + 1) ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  let top := blockCap order (remaining + 1) length
  have lower : 5 ≤ order := by unfold octetStart at large; split_ifs at large <;> omega
  have peak := first_peak long remaining order
  have bound := octet_jump long short low high large (free := remaining) (by omega)
  dsimp only at bound
  obtain ⟨shift, rest, fits, equal⟩ := split_debit (row length 0) remaining order
    (room := jump (row length 0) remaining order + 1)
    (amount := top - goal) (by omega) (by omega) (by unfold top; omega)
  have positive : 0 < shift := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, debit] at equal
    simp only [Nat.sub_zero] at equal
    change blockCap order (remaining + 1) length - goal =
      fastPad (row length 0) remaining order + rest at equal
    omega
  let point := length + shift
  let base := insert (point : ℤ) (block length)
  let extra := excess - (length + 1)
  have right : length + 1 ≤ point := by unfold point; omega
  have number : base.card = length + 1 := by
    unfold base
    rw [card_insert_of_notMem (notMem_block (by omega)), card_block]
  have nonneg : ∀ item ∈ base, 0 ≤ item := by
    intro item mem
    rcases mem_insert.mp mem with rfl | other
    · omega
    · exact (mem_Icc.mp other).1
  have paid := Edges.padded_step (side := 0) (Edges.block length) long (by decide)
    shift remaining order
  rw [show inserted length 0 0 shift 0 0 = (point : ℤ) by simp [inserted, point],
    block_padded] at paid
  change paddedCard base remaining order + debit (row length 0) remaining order shift = top at paid
  have estimate (degree : ℕ) (within : degree ≤ order) :
      fastPad (movingValue length (length + 1)) (remaining - 2 * degree) (order - degree) ≤
        compactWeight base extra (order - degree) := by
    rw [compactWeight, show 2 * (order - degree) + extra = remaining - 2 * degree by
      unfold extra; omega]
    exact moving_lower right _ _
  have first := estimate 3 (by omega)
  have next := estimate 4 (by omega)
  have last := estimate 5 lower
  norm_num at first next last
  obtain ⟨points, kept, size, result⟩ := octet_interval (extra := extra) (amount := rest)
    nonneg (by omega) (by unfold extra; omega) (by unfold extra; omega) lower (by omega)
  rw [show 2 * order + extra = remaining by unfold extra; omega] at result size
  exact ⟨points, by omega, (subset_insert _ _).trans kept, by unfold top at *; omega⟩

end RestrictedSums.Chain
