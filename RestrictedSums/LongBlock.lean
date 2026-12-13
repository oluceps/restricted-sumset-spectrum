module

public import RestrictedSums.BlockJumps

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length size order goal step remaining : ℕ}

theorem long_capacity (long : 4 ≤ length)
    (half : 2 * order ≤ length + step + (remaining + 1))
    (near : length + step + (remaining + 1) + 5 ≤ 2 * order + 2 * length) :
    let peak := fastPad (row length step) remaining order
    let room := capacity length order 0 1 step (remaining + 1)
    peak + 1 ≤ room ∧
      (step % 2 = 0 → 0 < remaining → peak + jump (row length step) remaining order + 1 ≤ room) := by
  dsimp only
  induction remaining generalizing step with
  | zero =>
    have bound : jump (row length step) 0 order ≤ 1 := by
      rw [jump, fastPad_zero]
      exact min_le_right ..
    rw [capacity, capacity, extendRoom, zero_add, ite_eq_left ⟨by decide, bound⟩]
    exact ⟨le_rfl, by omega⟩
  | succ remaining ih =>
    obtain ⟨later, extra⟩ := ih (step := step + 1) (by omega) (by omega)
    rw [capacity, extendRoom, zero_add]
    by_cases even : step % 2 = 0
    · have bound : jump (row length step) (remaining + 1) order ≤
          fastPad (row length (step + 1)) remaining order := by
        unfold row
        rw [even, show (step + 1) % 2 = 1 by omega, show (step + 1) / 2 = step / 2 by omega]
        exact jump_after_A ..
      rw [ite_eq_left ⟨by omega, by omega⟩]
      exact ⟨by omega, by omega⟩
    · have bound : jump (row length step) (remaining + 1) order ≤
          capacity length order 0 1 (step + 1) (remaining + 1) := by
        have current : row length step = depth length (step / 2) 1 := by
          rw [row, show step % 2 = 1 by omega]
        have next : row length (step + 1) = depth length (step / 2 + 1) 0 := by
          rw [row, show (step + 1) % 2 = 0 by omega, show (step + 1) / 2 = step / 2 + 1 by omega]
        rw [current]
        rw [next] at later extra
        cases remaining with
        | zero => exact (jump_penultimate long _ _).trans later
        | succ remaining =>
          exact (jump_after_B long (by omega) (by omega)).trans
            (extra (by omega) (by omega))
      rw [ite_eq_left ⟨by omega, bound⟩]
      exact ⟨by omega, by omega⟩

theorem block_padded (length remaining order : ℕ) :
    paddedCard (block length) remaining order = blockCap order remaining length := by
  apply Int.ofNat_inj.mp
  rw [paddedCard, padded_coeff]
  exact profile_block ..

theorem first_peak (long : 3 ≤ length) (remaining order : ℕ) :
    blockCap order remaining (length + 1) + fastPad (row length 0) remaining order =
      blockCap order (remaining + 1) length := by
  have first := Edges.padded_step (side := 0) (Edges.block length) long (by decide)
    0 remaining order
  rw [show inserted length 0 0 0 0 0 = (length : ℤ) by simp [inserted],
    ← block_succ, block_padded, block_padded] at first
  exact first

theorem long_band (long : 4 ≤ length)
    (half : 2 * order ≤ length + (remaining + 1))
    (near : length + (remaining + 1) + 5 ≤ 2 * order + 2 * length)
    (above : blockCap order remaining (length + 1) < goal)
    (below : goal ≤ blockCap order (remaining + 1) length) :
    ∃ points : Points, points.card = length + (remaining + 1) ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  have gap := first_peak (length := length) (by omega) remaining order
  have room := (long_capacity (step := 0) (remaining := remaining) (order := order)
    long (by omega) (by omega)).1
  obtain ⟨points, count, kept, result⟩ := block_interval (length := length)
    (steps := remaining + 1) (amount := blockCap order (remaining + 1) length - goal)
    (by omega) (free_finish order _ 0) (by omega)
  rw [add_zero] at result
  exact ⟨points, count, kept, by omega⟩

theorem interval_from_bands (total : length + remaining = size) (enough : order ≤ size)
    (band : ∀ index rest, length ≤ index → index + (rest + 1) = size →
      blockCap order rest (index + 1) < goal → goal ≤ blockCap order (rest + 1) index →
      ∃ points : Points, points.card = size ∧ block index ⊆ points ∧
        (sums order points).card = goal)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ blockCap order remaining length) :
    ∃ points : Points, points.card = size ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  induction remaining generalizing length with
  | zero =>
    rw [Nat.add_zero] at total
    subst size
    rw [blockCap_zero_points enough] at high
    exact ⟨block length, card_block length, Subset.rfl,
      by rw [card_sums_block enough]; omega⟩
  | succ remaining ih =>
    by_cases earlier : goal ≤ blockCap order remaining (length + 1)
    · obtain ⟨points, count, kept, result⟩ := ih (length := length + 1)
        (by omega) (fun index rest large => band index rest (by omega)) earlier
      exact ⟨points, count, (block_subset_succ length).trans kept, result⟩
    exact band length remaining le_rfl total (lt_of_not_ge earlier) high

theorem long_interval (long : 4 ≤ length) (total : length + remaining = size)
    (half : 2 * order ≤ size) (near : size + 5 ≤ 2 * order + 2 * length)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ blockCap order remaining length) :
    ∃ points : Points, points.card = size ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  refine interval_from_bands total (by omega) ?_ low high
  intro index rest large count above below
  rw [← count]
  exact long_band (by omega) (by omega) (by omega) above below

theorem spectrum_of_interval (enough : order ≤ size) (within : length ≤ size) (start : ℤ)
    (attain : order * (size - order) + 1 ≤ goal → goal ≤ blockCap order (size - length) length →
      ∃ points : Points, points.card = size ∧ block length ⊆ points ∧
        (sums order points).card = goal) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums order points).card = goal ∧ (sums (size - order) points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ blockCap order (size - length) length := by
  have translate (points : Points) (offset : ℤ) :
      (points.image (offset + ·)).card = points.card ∧
      (sums order (points.image (offset + ·))).card = (sums order points).card := by
    rw [sums_image_add_left, card_image_of_injective _ (add_right_injective _),
      card_image_of_injective _ (add_right_injective _)]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨points, count, kept, rfl, _⟩
    have inside : block length ⊆ points.image (-start + ·) := by
      intro value member
      simp only [block, mem_Icc] at member
      exact mem_image.mpr ⟨start + value, kept (mem_Icc.mpr (by omega)), by omega⟩
    have sizeEq := (translate points (-start)).1.trans count
    have cap := card_sums_le_blockCap order (r := size - length) (by omega) inside
    rw [(translate points (-start)).2] at cap
    exact ⟨by rw [← count]; exact lower_bound order points (by omega), cap⟩
  · rintro ⟨low, high⟩
    obtain ⟨points, count, kept, result⟩ := attain low high
    have sizeEq := (translate points start).1.trans count
    have sumEq := (translate points start).2.trans result
    have complement := card_sums_compl (points.image (start + ·)) (h := order) (by omega)
    rw [sizeEq, sumEq] at complement
    refine ⟨_, sizeEq, ?_, sumEq, complement⟩
    intro value member
    rw [mem_Icc] at member
    exact mem_image.mpr ⟨value - start, kept (mem_Icc.mpr (by omega)), by omega⟩

theorem long_spectrum (long : 4 ≤ length) (within : length ≤ size)
    (half : 2 * order ≤ size) (near : size + 5 ≤ 2 * order + 2 * length)
    (start : ℤ) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums order points).card = goal ∧ (sums (size - order) points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ blockCap order (size - length) length :=
  spectrum_of_interval (by omega) within start
    (long_interval long (Nat.add_sub_of_le within) half near)

end RestrictedSums.Chain
