module

public import RestrictedSums.UnitTail

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length above below rank : ℕ} {base middle : Points} {top point upper lower : ℤ}

structure TopSlice (length above rank : ℕ) (base : Points) (top : ℤ) (middle : Points) : Prop where
  attained : top ∈ sums rank base
  bound : ∀ value ∈ sums rank base, value ≤ top
  kept : block length ⊆ middle
  inside : middle ⊆ base
  sign : ∀ value ∈ middle, 0 ≤ value
  count : middle.card + rank = length + above
  exact_slice : ∀ value : ℤ, 0 ≤ value → (top + value ∈ sums (rank + 1) base ↔ value ∈ middle)

def TopSlices (length above : ℕ) (base : Points) : Prop :=
  ∀ rank ≤ above, ∃ top middle, TopSlice length above rank base top middle

theorem TopSlices.block (length : ℕ) : TopSlices length 0 (RestrictedSums.block length) := by
  intro rank small
  obtain rfl : rank = 0 := by omega
  exact ⟨0, _, by simp [sums], by simp [sums], Subset.rfl, Subset.rfl,
    fun _ member => (mem_Icc.mp member).1, by simp [card_block], by simp [sums_one]⟩

theorem TopSlice.zero (slice : TopSlice length above rank base top middle)
    (long : 1 ≤ length) : top ∈ sums (rank + 1) base := by
  simpa using (slice.exact_slice 0 le_rfl).mpr (slice.kept (mem_Icc.mpr (by omega)))

theorem TopSlices.left (slices : TopSlices length above base) (long : 1 ≤ length)
    (negative : point < 0) (fresh : point ∉ base) :
    TopSlices length above (insert point base) := by
  intro rank within
  obtain ⟨top, middle, slice⟩ := slices rank within
  refine ⟨top, middle, ?_, ?_, slice.kept, slice.inside.trans (subset_insert _ _),
    slice.sign, slice.count, ?_⟩
  · cases rank with
    | zero => simpa [sums] using slice.attained
    | succ rank => rw [sums_insert fresh]; exact mem_union_left _ slice.attained
  · intro value member
    cases rank with
    | zero => exact slice.bound _ (by simpa [sums] using member)
    | succ rank =>
      rw [sums_insert fresh] at member
      rcases mem_union.mp member with old | added
      · exact slice.bound _ old
      obtain ⟨other, old, rfl⟩ := mem_image.mp added
      obtain ⟨prev, _, earlier⟩ := slices rank (by omega)
      have := earlier.bound _ old
      have := slice.bound _ (earlier.zero long)
      omega
  · intro value nonneg
    rw [sums_insert fresh, mem_union, slice.exact_slice value nonneg]
    refine or_iff_left_of_imp ?_
    rintro added
    obtain ⟨other, old, equal⟩ := mem_image.mp added
    have := slice.bound _ old
    omega

theorem split_pair {value : ℤ} (member : value ∈ sums (rank + 2) base) :
    ∃ pair ∈ sums 2 base, ∃ rest ∈ sums rank base, value = pair + rest := by
  obtain ⟨chosen, selected, rfl⟩ := mem_image.mp member
  obtain ⟨inside, count⟩ := mem_powersetCard.mp selected
  obtain ⟨pair, sub, two⟩ := exists_subset_card_eq (show 2 ≤ chosen.card by omega)
  exact ⟨_, mem_image.mpr ⟨pair, mem_powersetCard.mpr ⟨sub.trans inside, two⟩, rfl⟩, _,
    mem_image.mpr ⟨chosen \ pair, mem_powersetCard.mpr ⟨sdiff_subset.trans inside,
      by rw [card_sdiff_of_subset sub]; omega⟩, rfl⟩,
    by rw [add_comm, sum_sdiff sub]⟩

theorem TopSlices.right (slices : TopSlices length above base) (long : 1 ≤ length)
    (high : ∀ value ∈ base, value < point)
    (large : ∀ pair ∈ sums 2 base, pair ≤ point ∨ above = 0 ∧ pair < point + length) :
    TopSlices length (above + 1) (insert point base) := by
  have fresh : point ∉ base := fun member => (high point member).false
  intro rank within
  cases rank with
  | zero =>
    obtain ⟨top, middle, slice⟩ := slices 0 (Nat.zero_le _)
    obtain rfl : top = 0 := by simpa [sums] using slice.attained
    have positive := high 0 (slice.inside (slice.kept (mem_Icc.mpr (by omega))))
    refine ⟨0, insert point middle, by simp [sums], by simp [sums],
      slice.kept.trans (subset_insert _ _), insert_subset_insert _ slice.inside, ?_, ?_, ?_⟩
    · intro value member
      rcases mem_insert.mp member with rfl | old
      · omega
      exact slice.sign _ old
    · rw [card_insert_of_notMem (fun member => fresh (slice.inside member))]
      have := slice.count
      omega
    · intro value nonneg
      simpa only [zero_add, sums_one, mem_insert] using
        or_congr (Iff.rfl (a := value = point)) (slice.exact_slice value nonneg)
  | succ rank =>
    obtain ⟨top, middle, slice⟩ := slices rank (by omega)
    refine ⟨point + top, middle, ?_, ?_, slice.kept, slice.inside.trans (subset_insert _ _),
      slice.sign, by have := slice.count; omega, ?_⟩
    · rw [sums_insert fresh]
      exact mem_union_right _ (mem_image.mpr ⟨top, slice.attained, rfl⟩)
    · intro value member
      rw [sums_insert fresh] at member
      rcases mem_union.mp member with old | added
      · by_cases small : value ≤ top
        · have := high 0 (slice.inside (slice.kept (mem_Icc.mpr (by omega))))
          omega
        have mid := (slice.exact_slice (value - top) (by omega)).mp (by simpa using old)
        have := high _ (slice.inside mid)
        omega
      obtain ⟨other, old, rfl⟩ := mem_image.mp added
      exact add_le_add_right (slice.bound _ old) _
    · intro value nonneg
      rw [sums_insert fresh, mem_union]
      constructor
      · rintro (old | added)
        · obtain ⟨pair, two, rest, mem, equal⟩ := split_pair old
          have := slice.bound _ mem
          apply slice.kept
          rw [RestrictedSums.block, mem_Icc]
          rcases large _ two with small | ⟨_, small⟩ <;> omega
        obtain ⟨other, old, equal⟩ := mem_image.mp added
        exact (slice.exact_slice value nonneg).mp (by rwa [show top + value = other by omega])
      · intro mid
        exact .inr (mem_image.mpr ⟨_, (slice.exact_slice value nonneg).mpr mid, by omega⟩)

theorem Edges.single_bound (edges : Edges length above below upper lower base)
    (far : (length : ℤ) - 1 - upper < point) : ∀ value ∈ base, value < point := by
  intro value member
  have bound := edges.right.coarse (degree := 1)
    ((mem_sums_mirror (value := value)).mpr (by rwa [sums_one]))
  simp only [Nat.cast_one, one_mul] at bound
  omega

theorem Edges.flip (edges : Edges length above below upper lower base) :
    Edges length below above lower upper (mirror length base) := by
  refine ⟨?_, ?_, edges.right, by rw [mirror_twice]; exact edges.left⟩
  · conv_lhs => rw [← mirror_block length]
    exact image_subset_image edges.kept
  · rw [mirror, card_image_of_injective _ sub_right_injective, edges.count]
    omega

def SlicedState (length step : ℕ) (base : Points) : Prop :=
  BlockState length step base ∧
    TopSlices length (step / 2 + step % 2) (if step % 2 = 0 then base else mirror length base)

theorem SlicedState.advance {step : ℕ} (state : SlicedState length step base) (long : 3 ≤ length)
    (shift free order : ℕ) :
    ∃ next, SlicedState length (step + 1) next ∧
      paddedCard next free order + debit (row length step) free order shift =
        paddedCard base (free + 1) order := by
  obtain ⟨⟨upper, lower, edges⟩, slices⟩ := state
  let point := inserted length (step / 2) (step % 2) shift upper lower
  have far : (length : ℤ) - 1 - upper < point := edges.high long shift
  refine ⟨mirror length (insert point base), ⟨?_, ?_⟩, ?_⟩
  · rw [BlockState, show (step + 1) / 2 = step / 2 + step % 2 by omega,
      show step / 2 + step % 2 + (step + 1) % 2 = step / 2 + 1 by omega]
    exact ⟨_, _, edges.advance far⟩
  · rw [show (step + 1) / 2 + (step + 1) % 2 = step / 2 + 1 by omega]
    by_cases even : step % 2 = 0
    · rw [even, add_zero, ite_eq_left rfl] at slices
      rw [ite_eq_right (by omega), mirror_twice]
      refine slices.right (by omega) (edges.single_bound far) ?_
      intro pair two
      have bound := edges.right.coarse (mem_sums_mirror.mpr two)
      have := edges.left.nonpos
      unfold point
      rw [inserted, even, Nat.cast_zero, zero_mul]
      norm_num at bound
      by_cases first : step / 2 = 0
      · right
        rw [first, Nat.cast_zero, zero_mul]
        omega
      have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (step / 2 : ℕ) by omega)
        (show (0 : ℤ) ≤ length - 1 by omega)
      left
      linarith
    · rw [ite_eq_right even, show step % 2 = 1 by omega] at slices
      rw [ite_eq_left (by omega), mirror, image_insert, ← mirror]
      have := edges.right.nonpos
      exact slices.left (by omega) (by omega) (by simpa [mirror, mem_image] using edges.fresh far)
  · rw [paddedCard, series_mirror]
    exact edges.padded_step long (by omega) shift free order

end RestrictedSums.Chain
