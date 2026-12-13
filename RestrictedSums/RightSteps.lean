module

public import RestrictedSums.BlockSlice

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length pairs extra : ℕ} {base middle : Points} {top lower point : ℤ}

theorem Edge.bottom (edge : Edge length pairs lower base) : lower ∈ sums pairs base := by
  simpa using edge.attain (index := 0) (value := lower) (Nat.zero_le _) (by simp) (by simp)

theorem Edge.replace (edge : Edge length pairs lower base) (long : 1 ≤ length)
    (member : point ∈ base) (nonneg : 0 ≤ point) : lower + point ∈ sums (pairs + 1) base := by
  by_cases zero : point = 0
  · exact edge.attain (index := 1) long (by simp [zero]) (by simp [zero]; omega)
  obtain ⟨chosen, selected, equal⟩ := mem_image.mp edge.bottom
  obtain ⟨inside, count⟩ := mem_powersetCard.mp selected
  have fresh : point ∉ chosen := by
    intro used
    have bound := edge.coarse (degree := (chosen.erase point).card)
      (mem_image.mpr ⟨chosen.erase point, mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans inside, rfl⟩, rfl⟩)
    have := sum_erase_add (s := chosen) (fun item => item) used
    omega
  exact mem_image.mpr ⟨insert point chosen, mem_powersetCard.mpr
    ⟨insert_subset member inside, by rw [card_insert_of_notMem fresh, count]⟩,
    by rw [sum_insert fresh, equal, add_comm]⟩

def RightState (length pairs extra : ℕ) (base : Points) : Prop :=
  base.card = length + 2 * pairs + 1 + extra ∧ TopSlices length (pairs + 1 + extra) base ∧
    ∃ lower, Edge length pairs lower base

def eligible (base middle : Points) (pairs : ℕ) (lower : ℤ) (offset : ℕ) :=
  middle.filter fun value => lower + value - offset ∈ sums (pairs + 1) base

theorem TopSlice.overlap (slice : TopSlice length (pairs + 1 + extra) (pairs + 1) base top middle)
    (edge : Edge length pairs lower base) (offset : ℕ) :
    intersection base (top - lower + offset) (pairs + 1) =
      (eligible base middle pairs lower offset).image (top + ·) := by
  ext value
  simp only [intersection, mem_inter, eligible, mem_image, mem_filter]
  constructor
  · rintro ⟨first, other, second, rfl⟩
    have := edge.coarse second
    refine ⟨(offset : ℤ) + other - lower, ⟨?_, by
      rwa [show lower + (offset + other - lower) - offset = other by omega]⟩, by omega⟩
    apply (slice.exact_slice _ (by omega)).mp
    rwa [show top + (offset + other - lower) = top - lower + offset + other by omega]
  · rintro ⟨item, ⟨mem, valid⟩, rfl⟩
    exact ⟨(slice.exact_slice _ (slice.sign _ mem)).mpr mem, _, valid, by omega⟩

theorem TopSlice.eligible_card
    (slice : TopSlice length (pairs + 1 + extra) (pairs + 1) base top middle)
    (long : 1 ≤ length) (edge : Edge length pairs lower base) (offset : ℕ) :
    let digit := (eligible base middle pairs lower offset).card
    length - offset ≤ digit ∧ digit ≤ length - offset + extra ∧
      (offset = 0 → digit = length + extra) ∧
      ((∀ value ∈ base, value < (offset : ℤ)) → digit = 0) := by
  have count : middle.card = length + extra := by have := slice.count; omega
  have bound {value : ℤ} (member : value ∈ eligible base middle pairs lower offset) :
      (offset : ℤ) ≤ value := by
    have := edge.coarse (mem_filter.mp member).2
    omega
  have part : Icc (offset : ℤ) (length - 1 : ℤ) ⊆ eligible base middle pairs lower offset := by
    intro value member
    rw [mem_Icc] at member
    refine mem_filter.mpr ⟨slice.kept (mem_Icc.mpr (by omega)), ?_⟩
    exact edge.attain (index := 1) long (by simp; omega) (by simp; omega)
  have small : eligible base middle pairs lower offset ⊆
      middle \ block (min length offset : ℕ) := by
    intro value member
    have := bound member
    refine mem_sdiff.mpr ⟨(mem_filter.mp member).1, ?_⟩
    simp only [block, mem_Icc]
    omega
  have initial : block (min length offset : ℕ) ⊆ middle := by
    intro value member
    apply slice.kept
    simp only [block, mem_Icc] at *
    omega
  have first := card_le_card part
  have last := card_le_card small
  rw [Int.card_Icc] at first
  rw [card_sdiff_of_subset initial, count, card_block] at last
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rintro rfl
    rw [eligible, filter_eq_self.mpr, count]
    intro value member
    rw [Nat.cast_zero, sub_zero]
    exact edge.replace long (slice.inside member) (slice.sign _ member)
  · intro high
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro value member
    exact (high value (slice.inside (mem_filter.mp member).1)).not_ge (bound member)

theorem RightState.advance (state : RightState length pairs extra base)
    (long : 3 ≤ length) (many : 2 ≤ pairs) (offset free : ℕ) :
    ∃ next digit, RightState length pairs (extra + 1) next ∧
      length - offset ≤ digit ∧ digit ≤ length - offset + extra ∧
      (offset = 0 → digit = length + extra) ∧
      ((∀ value ∈ base, value < (offset : ℤ)) → digit = 0) ∧
      paddedCard next free (pairs + 2) + (digit + if offset = 0 then free else 0) =
        paddedCard base (free + 1) (pairs + 2) := by
  obtain ⟨count, slices, lower, edge⟩ := state
  obtain ⟨top, middle, slice⟩ := slices (pairs + 1) (by omega)
  let point := top - lower + offset
  have strict {degree : ℕ} (small : degree < pairs) {high low : ℤ}
      (first : high ∈ sums (degree + 1) base) (second : low ∈ sums degree base) :
      high - low < point := by
    have := maximal_difference (order := pairs) (point := top - lower) (by omega)
      (fun _ big _ little => sub_le_sub (slice.bound _ big) (edge.coarse little)) small first second
    unfold point
    omega
  have high : ∀ value ∈ base, value < point := by
    intro value member
    simpa using strict (degree := 0) (high := value) (low := 0) (by omega)
      (by rwa [sums_one]) (by simp [sums])
  have fresh : point ∉ base := fun member => (high _ member).false
  let digit := (eligible base middle pairs lower offset).card
  obtain ⟨first, last, full, empty⟩ := slice.eligible_card (by omega) edge offset
  refine ⟨insert point base, digit, ⟨?_, ?_, lower, ?_⟩, first, last, full, empty, ?_⟩
  · rw [card_insert_of_notMem fresh, count]; omega
  · rw [← Nat.add_assoc]
    apply slices.right (by omega) high
    intro pair two
    left
    have := strict (degree := 1) (low := 0) (by omega) two
      (by rw [sums_one]; exact slice.inside (slice.kept (mem_Icc.mpr (by omega))))
    omega
  · apply edge.right _ fresh
    have := high ((length : ℤ) - 1) (slice.inside (slice.kept (mem_Icc.mpr (by omega))))
    omega
  let values := fun degree => spike (pairs + 1) (if offset = 0 then 1 else 0) degree +
    spike (pairs + 2) digit degree
  have overlap : ∀ degree < pairs + 2, (intersection base point degree).card =
      values (degree + 1) := by
    intro degree small
    by_cases final : degree = pairs + 1
    · subst degree
      unfold point
      rw [slice.overlap edge, card_image_of_injective _ (add_right_injective _)]
      simp [values, spike, digit]
    rw [show values (degree + 1) = (if degree = pairs ∧ offset = 0 then 1 else 0) by
      unfold values spike; split_ifs <;> omega]
    split
    · next hit =>
      obtain ⟨rfl, rfl⟩ := hit
      rw [card_eq_one]
      refine ⟨top, ?_⟩
      ext value
      rw [mem_singleton]
      constructor
      · intro member
        obtain ⟨one, two⟩ := mem_inter.mp member
        obtain ⟨other, old, rfl⟩ := mem_image.mp two
        have := slice.bound _ one
        have := edge.coarse old
        unfold point at *
        omega
      · rintro rfl
        exact mem_inter.mpr ⟨slice.attained, mem_image.mpr
          ⟨lower, edge.bottom, by unfold point; omega⟩⟩
    · next miss =>
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro value member
      obtain ⟨one, two⟩ := mem_inter.mp member
      obtain ⟨other, old, rfl⟩ := mem_image.mp two
      by_cases same : degree = pairs
      · subst degree
        have := slice.bound _ one
        have := edge.coarse old
        unfold point at *
        omega
      have := strict (by omega) one old
      omega
  have paid := overlap_padded fresh values (by simp [values, spike]) overlap free
  unfold values at paid
  rw [fastPad_add, fastPad_spike, fastPad_spike, ite_eq_left (by omega), ite_eq_left le_rfl,
    show pairs + 2 - (pairs + 1) = 1 by omega, Nat.sub_self, Nat.choose_zero_right,
    Nat.choose_one_right] at paid
  split_ifs at * <;> simp only [one_mul, zero_mul, mul_one] at * <;> omega

end RestrictedSums.Chain
