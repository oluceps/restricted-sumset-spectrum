module

public import RestrictedSums.BlockEdges

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {length above below degree highIndex lowIndex side shift : ℕ}
  {points : Points} {upper lower point : ℤ}

def rightEnd (length degree index : ℕ) (upper : ℤ) : ℤ :=
  degree * ((length : ℤ) - 1) - upper - (index.choose 2 : ℕ)

def leftEnd (index : ℕ) (lower point : ℤ) : ℤ :=
  point + lower + (index.choose 2 : ℕ)

theorem Edges.overlap (state : Edges length above below upper lower points)
    (rightSize : above + highIndex = degree + 1) (leftSize : below + lowIndex = degree)
    (rightIn : highIndex ≤ length) (leftIn : lowIndex ≤ length)
    (rightWidth : rightEnd length (degree + 1) highIndex upper - leftEnd lowIndex lower point ≤
      (highIndex : ℤ) * (length - highIndex))
    (leftWidth : rightEnd length (degree + 1) highIndex upper - leftEnd lowIndex lower point ≤
      (lowIndex : ℤ) * (length - lowIndex)) :
    intersection points point degree =
      Icc (leftEnd lowIndex lower point) (rightEnd length (degree + 1) highIndex upper) := by
  ext value
  simp only [intersection, mem_inter, mem_image, mem_Icc, rightEnd, leftEnd]
  unfold rightEnd leftEnd at rightWidth leftWidth
  constructor
  · rintro ⟨right, other, left, rfl⟩
    have last := state.right.lower rightIn rightSize.le (mem_sums_mirror.mpr right)
    have first := state.left.lower leftIn leftSize.le left
    constructor <;> omega
  · rintro ⟨first, last⟩
    constructor
    · apply mem_sums_mirror (length := length) |>.mp
      have member := state.right.attain (value := (degree + 1 : ℕ) * ((length : ℤ) - 1) - value)
        rightIn (by omega) (by omega)
      rwa [rightSize] at member
    · have member := state.left.attain (value := value - point) leftIn (by omega) (by omega)
      rw [leftSize] at member
      exact ⟨value - point, member, by omega⟩

def inserted (length above side shift : ℕ) (upper lower : ℤ) : ℤ :=
  above * ((length : ℤ) - 1) - upper - lower + length + side * ((length : ℤ) - 3) + shift

def depth (length above side degree : ℕ) : ℕ :=
  if above + 2 ≤ degree ∧ degree ≤ above + length then
    (degree - above - 1 - side) * (length - (degree - above)) + side
  else 0

variable (state : Edges length above (above + side) upper lower points)
  (long : 3 ≤ length) (binary : side ≤ 1)

include state long in
theorem Edges.high (shift : ℕ) :
    (length : ℤ) - 1 - upper < inserted length above side shift upper lower := by
  have := state.left.nonpos
  have first : 0 ≤ (above : ℤ) * (length - 1 : ℤ) :=
    mul_nonneg (by omega) (by omega)
  have second : 0 ≤ (side : ℤ) * (length - 3 : ℤ) :=
    mul_nonneg (by omega) (by omega)
  unfold inserted
  omega

include state long in
theorem Edges.early (shift : ℕ) (small : degree ≤ above) :
    intersection points (inserted length above side shift upper lower) degree = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro value member
  obtain ⟨right, added⟩ := mem_inter.mp member
  obtain ⟨other, left, rfl⟩ := mem_image.mp added
  have first := state.left.coarse left
  have last := state.right.coarse (mem_sums_mirror.mpr right)
  have bound : (degree : ℤ) * (length - 1 : ℤ) ≤ (above : ℤ) * (length - 1 : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have extra : 0 ≤ (side : ℤ) * (length - 3 : ℤ) :=
    mul_nonneg (by omega) (by omega)
  unfold inserted at last
  push_cast at last
  linarith

include binary in
theorem depth_identity {index : ℕ} (within : index + 2 ≤ length) (upper lower : ℤ) :
    let peak := depth length above side (above + (index + 2))
    let diff := rightEnd length (above + (index + 2)) (index + 2) upper -
      leftEnd (index + 1 - side) lower (inserted length above side shift upper lower)
    diff + 1 = (peak : ℤ) - shift ∧
    diff ≤ ((index + 2 : ℕ) : ℤ) * (length - (index + 2 : ℕ)) ∧
    diff ≤ ((index + 1 - side : ℕ) : ℤ) * (length - (index + 1 - side : ℕ)) := by
  dsimp only [depth, rightEnd, leftEnd, inserted]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub within,
    show index + 2 - 1 = index + 1 by omega]
  have twice : ∀ size : ℕ, 2 * (size.choose 2 : ℤ) = size * ((size : ℤ) - 1) := by
    intro size
    induction size with
    | zero => decide
    | succ size ih => rw [choose_two_succ, Nat.cast_succ]; linarith
  have triangle := twice index
  have distance : (index : ℤ) + 2 ≤ length := by omega
  have nonnegative := Int.natCast_nonneg shift
  have positive := Int.natCast_nonneg index
  rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl
  · simp only [Nat.sub_zero, choose_two_succ]
    push_cast
    constructor
    · linarith
    · constructor <;> linarith
  · simp only [Nat.add_sub_cancel, choose_two_succ]
    push_cast
    constructor
    · linarith
    · constructor <;> linarith

include state binary in
theorem Edges.middle (shift : ℕ) (first : above + 2 ≤ degree + 1)
    (last : degree + 1 ≤ above + length) :
    (intersection points (inserted length above side shift upper lower) degree).card =
      depth length above side (degree + 1) - shift := by
  let index := degree - above - 1
  have high : above + (index + 2) = degree + 1 := by unfold index; omega
  have low : above + side + (index + 1 - side) = degree := by unfold index; omega
  have formula := depth_identity (above := above) (shift := shift) (index := index)
    binary (show index + 2 ≤ length by omega) upper lower
  dsimp only at formula
  rw [high] at formula
  rw [state.overlap high low (by omega) (by omega) formula.2.1 formula.2.2, Int.card_Icc]
  omega

theorem insertion_count (fresh : point ∉ points) (degree : ℕ) :
    (sums (degree + 1) (insert point points)).card + (intersection points point degree).card =
      (sums (degree + 1) points).card + (sums degree points).card := by
  rw [sums_insert fresh, intersection, card_union_add_card_inter,
    card_image_of_injective _ (add_right_injective point)]

include state long binary in
theorem Edges.insertion (shift degree : ℕ) :
    let point := inserted length above side shift upper lower
    (sums (degree + 1) (insert point points)).card + (depth length above side (degree + 1) - shift) =
      (sums (degree + 1) points).card + (sums degree points).card := by
  have fresh := state.fresh (state.high long shift)
  have count := insertion_count fresh degree
  dsimp only
  by_cases first : above + 2 ≤ degree + 1
  · by_cases last : degree + 1 ≤ above + length
    · rwa [state.middle binary shift first last] at count
    rw [depth, ite_eq_right (by omega), Nat.zero_sub, add_zero]
    have size := state.count
    by_cases large : points.card < degree
    · rw [card_sums_of_lt (by rw [card_insert_of_notMem fresh]; omega),
        card_sums_of_lt (by omega), card_sums_of_lt large]
    by_cases edge : points.card = degree
    · rw [card_sums_of_lt (A := points) (h := degree + 1) (by omega), zero_add,
        ← card_sums_compl (insert _ _) (h := degree + 1)
          (by rw [card_insert_of_notMem fresh]; omega),
        ← card_sums_compl points (h := degree) edge.ge,
        card_insert_of_notMem fresh, edge, Nat.sub_self, Nat.sub_self, card_sums_zero, card_sums_zero]
    have rev := insertion_count fresh (points.card - (degree + 1))
    rw [state.early long shift (by omega), card_empty, add_zero,
      show points.card - (degree + 1) + 1 = points.card - degree by omega,
      card_sums_compl points (by omega), card_sums_compl points (by omega)] at rev
    rw [← card_sums_compl (insert _ _) (h := degree + 1)
      (by rw [card_insert_of_notMem fresh]; omega), card_insert_of_notMem fresh,
      Nat.succ_sub_succ_eq_sub, rev, add_comm]
  · rw [state.early long shift (by omega), card_empty] at count
    rwa [depth, ite_eq_right (by omega), Nat.zero_sub]

end RestrictedSums.Chain
