module

public import RestrictedSums.Moving
import Mathlib.Tactic.Ring

public section

namespace RestrictedSums

open Finset

theorem exists_insert_adjacent (points : Finset ℤ) {order : ℕ}
    (positive : 0 < order) (room : order + 2 ≤ points.card)
    (loss : ℕ) (small : loss ≤ 1) :
    ∃ value : ℤ, value ∉ points ∧
      (sums (order + 1) (insert value points)).card + loss =
        (sums (order + 1) points).card + (sums order points).card := by
  have upperExists : (sums (order + 1) points).Nonempty :=
    (powersetCard_nonempty.mpr (by omega)).image _
  have lowerExists : (sums order points).Nonempty :=
    (powersetCard_nonempty.mpr (by omega)).image _
  let top := (sums (order + 1) points).max' upperExists
  let bottom := (sums order points).min' lowerExists
  let value := top - bottom + 1 - loss
  have fresh : value ∉ points := by
    intro member
    have count := card_erase_of_mem member
    have many : 1 < (sums order (points.erase value)).card := by
      have bound := lower_bound order (points.erase value) (by omega)
      have := Nat.mul_pos positive (show 0 < (points.erase value).card - order by omega)
      omega
    obtain ⟨first, firstMem, second, secondMem, distinct⟩ := one_lt_card.mp many
    have fixed (sumValue : ℤ) (inSums : sumValue ∈ sums order (points.erase value)) :
        sumValue = bottom := by
      have low : bottom ≤ sumValue := by
        apply min'_le
        obtain ⟨part, partMem, rfl⟩ := mem_image.mp inSums
        obtain ⟨sub, size⟩ := mem_powersetCard.mp partMem
        exact mem_image.mpr ⟨part, mem_powersetCard.mpr ⟨sub.trans (erase_subset _ _), size⟩, rfl⟩
      have high : value + sumValue ≤ top := by
        apply le_max'
        have split := sums_insert (j := order) (notMem_erase value points)
        rw [insert_erase member] at split
        rw [split]
        exact mem_union_right _ (mem_image_of_mem _ inSums)
      unfold value at high
      omega
    exact distinct ((fixed _ firstMem).trans (fixed _ secondMem).symm)
  let shifted := (sums order points).image (value + ·)
  have overlap : ((sums (order + 1) points) ∩ shifted).card = loss := by
    have bounds (sumValue : ℤ) (member : sumValue ∈ sums (order + 1) points ∩ shifted) :
        top + 1 - loss ≤ sumValue ∧ sumValue ≤ top := by
      obtain ⟨left, right⟩ := mem_inter.mp member
      refine ⟨?_, le_max' _ _ left⟩
      obtain ⟨part, partMem, rfl⟩ := mem_image.mp right
      have low : bottom ≤ part := min'_le _ _ partMem
      unfold value
      omega
    rcases Nat.eq_zero_or_pos loss with zero | pos
    · rw [zero, card_eq_zero, eq_empty_iff_forall_notMem]
      intro sumValue member
      have := bounds _ member
      omega
    · have one : loss = 1 := by omega
      rw [one, card_eq_one]
      refine ⟨top, ?_⟩
      ext sumValue
      rw [mem_singleton]
      constructor
      · intro member
        have := bounds _ member
        omega
      · rintro rfl
        exact mem_inter.mpr ⟨max'_mem _ _, mem_image.mpr
          ⟨bottom, min'_mem _ _, by unfold value; omega⟩⟩
  refine ⟨value, fresh, ?_⟩
  rw [sums_insert fresh, ← overlap, card_union_add_card_inter,
    card_image_of_injective _ (add_right_injective value)]

theorem central_of_previous {order length count target : ℕ} (positive : 0 < order)
    (total : length + count = 2 * order + 1)
    (previous : ∀ size : ℕ, order * (order + 1) + 1 ≤ size → size ≤ blockCap order count length →
      ∃ points : Finset ℤ, points.card = 2 * order + 1 ∧ block length ⊆ points ∧
        (sums order points).card = size)
    (lower : (order + 1) * (order + 1) + 1 ≤ target)
    (upper : target ≤ blockCap (order + 1) (count + 1) length) :
    ∃ points : Finset ℤ, points.card = 2 * order + 2 ∧ block length ⊆ points ∧
      (sums (order + 1) points).card = target := by
  let base := order * (order + 1) + 1
  by_cases low : target ≤ 2 * base
  · let width := 2 * order + 1
    have targetBound : base + order + 1 ≤ target := by
      unfold base
      rw [Nat.add_mul, Nat.one_mul] at lower
      omega
    let value : ℤ := width + (target : ℤ) - base - order - 1
    have right : (width : ℤ) ≤ value := by unfold value; omega
    have fits : order + 1 ≤ width := by unfold width; omega
    refine ⟨insert value (block width), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (notMem_block right), card_block]
    · intro point member
      apply mem_insert_of_mem
      rw [block, mem_Icc] at member ⊢
      unfold width
      omega
    · have first : (sums (order + 1) (block width)).card = base := by
        rw [card_sums_block fits, show width - (order + 1) = order by unfold width; omega,
          Nat.mul_comm]
      have second : (sums order (block width)).card = base := by
        rw [card_sums_block (show order ≤ width by omega),
          show width - order = order + 1 by unfold width; omega]
      have step := sizes_insert_block fits right
      unfold sizes at step
      rw [first, second] at step
      unfold value at step ⊢
      omega
  · have cap : blockCap (order + 1) (count + 1) length = 2 * blockCap order count length := by
      have equal := blockCap_compl (show order ≤ length + count by omega)
      rw [show length + count - order = order + 1 by omega] at equal
      have step := profile_succ_succ count (sizes (block length)) order
      unfold sizes at step
      rw [profile_block, profile_block, profile_block, equal] at step
      omega
    obtain ⟨points, size, contains, hits⟩ :=
      previous ((target + 1) / 2) (by change base ≤ _; omega) (by omega)
    have other := card_sums_compl points (show order ≤ points.card by omega)
    rw [show points.card - order = order + 1 by omega, hits] at other
    obtain ⟨value, fresh, exactSize⟩ :=
      exists_insert_adjacent points positive (by omega) (target % 2) (by omega)
    refine ⟨insert value points, ?_, contains.trans (subset_insert _ _), by omega⟩
    rw [card_insert_of_notMem fresh, size]

end RestrictedSums
