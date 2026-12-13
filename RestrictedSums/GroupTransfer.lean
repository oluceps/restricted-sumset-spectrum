module

public import RestrictedSums.ProblemFive
public import Mathlib.Algebra.Group.Torsion
import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

noncomputable section

namespace RestrictedSums

open Finset
open scoped Classical

def UnboundedExponent (group : Type*) [AddCommGroup group] : Prop :=
  ∀ multiple : ℕ, 0 < multiple → ∃ value : group, multiple • value ≠ 0

variable {group : Type*} [AddCommGroup group]

def groupSums (order : ℕ) (points : Finset group) : Finset group :=
  (points.powersetCard order).image fun chosen => ∑ value ∈ chosen, value

theorem groupSums_eq [DecidableEq group] (order : ℕ) (points : Finset group) :
    groupSums order points =
      (points.powersetCard order).image fun chosen => ∑ value ∈ chosen, value := by
  unfold groupSums
  congr 1
  exact Subsingleton.elim ..

theorem UnboundedExponent.injective_on (unbounded : UnboundedExponent group) (domain : Finset ℤ) :
    ∃ embed : ℤ →+ group, Set.InjOn embed (domain : Set ℤ) := by
  let distance := fun first second : ℤ => (first - second).natAbs
  let bound := domain.sup fun first => domain.sup (distance first)
  obtain ⟨value, nonzero⟩ := unbounded bound.factorial (Nat.factorial_pos _)
  let embed : ℤ →+ group := AddMonoidHom.mk' (fun index : ℤ => index • value) (add_zsmul value)
  refine ⟨embed, ?_⟩
  intro first left second right same
  by_contra different
  have small : (first - second).natAbs ≤ bound :=
    le_trans (le_sup (f := distance first) (show second ∈ domain from right))
      (le_sup (f := fun item => domain.sup (distance item)) (show first ∈ domain from left))
  have zero : (first - second).natAbs • value = 0 := by
    rw [natAbs_nsmul_eq_zero]
    change embed (first - second) = 0
    rw [map_sub, same, sub_self]
  obtain ⟨factor, eq⟩ := Nat.dvd_factorial
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr different)) small
  exact nonzero (by rw [eq, mul_nsmul, zero, smul_zero])

theorem groupSums_image (order : ℕ) (points : Finset ℤ) (embed : ℤ →+ group)
    (injective : Set.InjOn embed (points : Set ℤ)) :
    groupSums order (points.image embed) = (sums order points).image embed := by
  have localInj {chosen : Finset ℤ} (sub : chosen ⊆ points) :
      Set.InjOn embed (chosen : Set ℤ) := injective.mono (by exact_mod_cast sub)
  rw [groupSums, sums, image_image]
  ext value
  simp only [mem_image, mem_powersetCard, Function.comp_apply]
  constructor
  · rintro ⟨chosen, ⟨sub, count⟩, rfl⟩
    obtain ⟨preimage, inside, rfl⟩ := subset_image_iff.mp sub
    rw [card_image_of_injOn (localInj inside)] at count
    exact ⟨preimage, ⟨inside, count⟩, by rw [map_sum, sum_image (localInj inside)]⟩
  rintro ⟨chosen, ⟨sub, count⟩, rfl⟩
  exact ⟨chosen.image embed, ⟨image_mono embed sub, (card_image_of_injOn (localInj sub)).trans count⟩,
    by rw [map_sum, sum_image (localInj sub)]⟩

theorem transfer (unbounded : UnboundedExponent group) (order : ℕ) (points : Finset ℤ) :
    ∃ copy : Finset group, copy.card = points.card ∧
      (groupSums order copy).card = (sums order points).card := by
  obtain ⟨embed, injective⟩ := unbounded.injective_on (points ∪ sums order points)
  have onPoints : Set.InjOn embed (points : Set ℤ) :=
    injective.mono fun _ member => mem_union_left _ member
  have onSums : Set.InjOn embed (sums order points : Set ℤ) :=
    injective.mono fun _ member => mem_union_right _ member
  exact ⟨_, card_image_of_injOn onPoints,
    by rw [groupSums_image order points embed onPoints, card_image_of_injOn onSums]⟩

theorem problem_five (unbounded : UnboundedExponent group) (order size goal : ℕ)
    (enough : order ≤ size) (low : order * (size - order) + 1 ≤ goal)
    (high : goal ≤ size.choose order) :
    ∃ points : Finset group, points.card = size ∧ (groupSums order points).card = goal := by
  obtain ⟨points, count, result⟩ := integer_problem size order goal enough low high
  obtain ⟨copy, number, sumsEq⟩ := transfer unbounded order points
  exact ⟨copy, number.trans count, sumsEq.trans result⟩

theorem unbounded_of_torsionFree (group : Type*) [AddCommGroup group]
    [Nontrivial group] [IsAddTorsionFree group] : UnboundedExponent group := by
  intro multiple positive
  obtain ⟨value, nonzero⟩ := exists_ne (0 : group)
  exact ⟨value, fun zero => nonzero ((nsmul_eq_zero_iff_right positive.ne').mp zero)⟩

theorem ordered_problem_five (group : Type*) [AddCommGroup group] [LinearOrder group]
    [IsOrderedAddMonoid group] [Nontrivial group] (order size goal : ℕ)
    (enough : order ≤ size) (low : order * (size - order) + 1 ≤ goal)
    (high : goal ≤ size.choose order) :
    ∃ points : Finset group, points.card = size ∧ (groupSums order points).card = goal :=
  problem_five (unbounded_of_torsionFree group) order size goal enough low high

theorem ordered_problem_five_iff (group : Type*) [AddCommGroup group] [LinearOrder group]
    [IsOrderedAddMonoid group] (order size goal : ℕ) (start : 3 ≤ order) (enough : order ≤ size)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ size.choose order) :
    (∃ points : Finset group, points.card = size ∧ (groupSums order points).card = goal) ↔
      Nontrivial group := by
  constructor
  · rintro ⟨points, count, _⟩
    obtain ⟨first, _, second, _, different⟩ := one_lt_card.mp (show 1 < points.card by omega)
    exact nontrivial_of_ne first second different
  intro nontrivial
  exact ordered_problem_five group order size goal enough low high

/-- Counting subsets bounds the number of their sums in any abelian group. -/
theorem card_groupSums_le_choose (order : ℕ) (points : Finset group) :
    (groupSums order points).card ≤ points.card.choose order :=
  card_image_le.trans_eq (card_powersetCard order points)

/-- In a nontrivial linearly ordered abelian group, the sizes of restricted sumsets are exactly
the integer spectrum: for `h ≤ k`, every `k`-element set has between `h * (k - h) + 1` and `k.choose h`
restricted `h`-fold sums, and every size in between occurs. -/
theorem ordered_spectrum (group : Type*) [AddCommGroup group] [LinearOrder group]
    [IsOrderedAddMonoid group] [Nontrivial group] (order size goal : ℕ) (enough : order ≤ size) :
    (∃ points : Finset group, points.card = size ∧ (groupSums order points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order := by
  constructor
  · rintro ⟨points, rfl, rfl⟩
    refine ⟨?_, card_groupSums_le_choose order points⟩
    rw [groupSums_eq]
    exact lower_bound_ordered order points enough
  rintro ⟨low, high⟩
  exact ordered_problem_five group order size goal enough low high

end RestrictedSums
