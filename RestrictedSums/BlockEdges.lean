module

public import RestrictedSums.ChainBands

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length below above degree index : ℕ} {points : Points} {offset point value : ℤ}

def mirror (length : ℕ) (points : Points) :=
  points.image (fun item => (length : ℤ) - 1 - item)

theorem mirror_twice (length : ℕ) (points : Points) :
    mirror length (mirror length points) = points := by
  simp [mirror, image_image]

theorem mirror_block (length : ℕ) : mirror length (block length) = block length := by
  ext value
  simp only [mirror, mem_image, block, mem_Icc]
  constructor
  · rintro ⟨item, bounds, rfl⟩
    omega
  · exact fun bounds => ⟨length - 1 - value, by omega, by omega⟩

theorem sums_mirror (length degree : ℕ) (points : Points) :
    sums degree (mirror length points) =
      (sums degree points).image (fun item => degree * ((length : ℤ) - 1) - item) := by
  let embedding : ℤ ↪ ℤ := ⟨fun item => (length : ℤ) - 1 - item, sub_right_injective⟩
  change sums degree (points.image embedding) = _
  rw [← map_eq_image, sums, powersetCard_map, map_eq_image, image_image, sums, image_image]
  apply image_congr
  intro chosen member
  change ∑ item ∈ chosen.map embedding, item = degree * ((length : ℤ) - 1) - ∑ item ∈ chosen, item
  rw [sum_map]
  change ∑ item ∈ chosen, ((length : ℤ) - 1 - item) = _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp member).2]

theorem mem_sums_mirror :
    (degree * ((length : ℤ) - 1) - value) ∈ sums degree (mirror length points) ↔
      value ∈ sums degree points := by
  rw [sums_mirror]
  simp [mem_image]

structure Edge (length below : ℕ) (offset : ℤ) (points : Points) : Prop where
  coarse : ∀ {degree value}, value ∈ sums degree points → offset ≤ value
  lower : ∀ {degree index value}, index ≤ length → below + index ≤ degree →
    value ∈ sums degree points → offset + (index.choose 2 : ℕ) ≤ value
  attain : ∀ {index value}, index ≤ length → offset + (index.choose 2 : ℕ) ≤ value →
    value ≤ offset + (index.choose 2 : ℕ) + (index : ℤ) * (length - index) →
    value ∈ sums (below + index) points

theorem Edge.block (length : ℕ) : Edge length 0 0 (RestrictedSums.block length) := by
  have bound {degree : ℕ} {value : ℤ} (member : value ∈ sums degree (RestrictedSums.block length)) :
      (degree.choose 2 : ℤ) ≤ value := by
    have within : degree ≤ length := by
      by_contra outside
      have empty := card_sums_of_lt (h := degree) (A := RestrictedSums.block length)
        (by rw [card_block]; omega)
      rw [card_eq_zero.mp empty] at member
      exact notMem_empty _ member
    rw [sums_block within] at member
    exact (mem_Icc.mp member).1
  constructor
  · intro degree value member
    exact (Int.natCast_nonneg _).trans (bound member)
  · intro degree index value _ enough member
    rw [zero_add]
    exact le_trans (by exact_mod_cast Nat.choose_le_choose 2 (show index ≤ degree by omega))
      (bound member)
  · intro index value within first last
    rw [zero_add, sums_block within]
    simp only [zero_add] at first last
    exact mem_Icc.mpr ⟨first, last⟩

theorem Edge.nonpos (edge : Edge length below offset points) : offset ≤ 0 :=
  edge.coarse (degree := 0) (by simp [sums])

theorem Edge.right (edge : Edge length below offset points) (far : (length : ℤ) ≤ point)
    (fresh : point ∉ points) : Edge length below offset (insert point points) := by
  constructor
  · intro degree value member
    cases degree with
    | zero => exact edge.coarse (degree := 0) (by simpa [sums] using member)
    | succ degree =>
      rw [sums_insert fresh] at member
      rcases mem_union.mp member with old | added
      · exact edge.coarse old
      obtain ⟨other, old, rfl⟩ := mem_image.mp added
      have := edge.coarse old
      omega
  · intro degree index value within enough member
    cases degree with
    | zero => exact edge.lower within enough (by simpa [sums] using member)
    | succ degree =>
      rw [sums_insert fresh] at member
      rcases mem_union.mp member with old | added
      · exact edge.lower within enough old
      obtain ⟨other, old, rfl⟩ := mem_image.mp added
      cases index with
      | zero =>
        have := edge.coarse old
        simp only [Nat.choose_zero_succ, Nat.cast_zero]
        omega
      | succ index =>
        have := edge.lower (index := index) (by omega) (by omega) old
        rw [choose_two_succ]
        omega
  · intro index value within first last
    obtain ⟨chosen, subset, rfl⟩ := mem_image.mp (edge.attain within first last)
    obtain ⟨inside, count⟩ := mem_powersetCard.mp subset
    exact mem_image.mpr ⟨chosen, mem_powersetCard.mpr
      ⟨inside.trans (subset_insert _ _), count⟩, rfl⟩

theorem Edge.left (edge : Edge length below offset points) (far : point ≤ 0)
    (fresh : point ∉ points) : Edge length (below + 1) (offset + point) (insert point points) := by
  constructor
  · intro degree value member
    cases degree with
    | zero =>
      have := edge.coarse (degree := 0) (value := value) (by simpa [sums] using member)
      omega
    | succ degree =>
      rw [sums_insert fresh] at member
      rcases mem_union.mp member with old | added
      · have := edge.coarse old
        omega
      obtain ⟨other, old, rfl⟩ := mem_image.mp added
      have := edge.coarse old
      omega
  · intro degree index value within enough member
    cases degree with
    | zero => omega
    | succ degree =>
      rw [sums_insert fresh] at member
      rcases mem_union.mp member with old | added
      · have := edge.lower within (by omega) old
        omega
      obtain ⟨other, old, rfl⟩ := mem_image.mp added
      have := edge.lower within (by omega) old
      omega
  · intro index value within first last
    rw [show below + 1 + index = below + index + 1 by omega, sums_insert fresh]
    exact mem_union_right _ (mem_image.mpr
      ⟨value - point, edge.attain within (by omega) (by omega), by omega⟩)

structure Edges (length above below : ℕ) (upper lower : ℤ) (points : Points) : Prop where
  kept : block length ⊆ points
  count : points.card = length + above + below
  left : Edge length below lower points
  right : Edge length above upper (mirror length points)

variable {upper lower : ℤ}

theorem Edges.block (length : ℕ) : Edges length 0 0 0 0 (RestrictedSums.block length) :=
  ⟨Subset.rfl, by simp [card_block], Edge.block _, by rw [mirror_block]; exact Edge.block _⟩

theorem Edges.fresh (state : Edges length above below upper lower points)
    (high : (length : ℤ) - 1 - upper < point) : point ∉ points := by
  intro member
  have bound := state.right.coarse (degree := 1)
    ((mem_sums_mirror (value := point)).mpr (by rwa [sums_one]))
  simp only [Nat.cast_one, one_mul] at bound
  omega

theorem Edges.advance (state : Edges length above below upper lower points)
    (high : (length : ℤ) - 1 - upper < point) :
    Edges length below (above + 1) lower (upper + ((length : ℤ) - 1 - point))
      (mirror length (insert point points)) := by
  have fresh := state.fresh high
  have := state.right.nonpos
  constructor
  · conv_lhs => rw [← mirror_block length]
    exact image_subset_image (state.kept.trans (subset_insert _ _))
  · rw [mirror, card_image_of_injective _ sub_right_injective, card_insert_of_notMem fresh,
      state.count]
    omega
  · rw [mirror, image_insert]
    exact state.right.left (by omega) (by simpa [mirror, mem_image] using fresh)
  · rw [mirror_twice]
    exact state.left.right (by omega) fresh

end RestrictedSums.Chain
