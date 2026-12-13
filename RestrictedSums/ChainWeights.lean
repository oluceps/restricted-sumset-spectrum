module

public import RestrictedSums.Padding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

namespace RestrictedSums.Chain

open Finset

theorem deletion_bound (points : Finset ℤ) (degree : ℕ) :
    (degree + 1) * (sums (degree + 1) points).card ≤
      points.card * (sums degree points).card := by
  let high := sums (degree + 1) points
  let low := sums degree points
  let edge (total point : ℤ) : ℕ := if total - point ∈ low then 1 else 0
  have count (values : Finset ℤ) (test : ℤ → Prop) [DecidablePred test] :
      (∑ value ∈ values, if test value then 1 else 0) = (values.filter test).card := by
    rw [← sum_filter, sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one]
  have row (total : ℤ) (member : total ∈ high) :
      degree + 1 ≤ ∑ point ∈ points, edge total point := by
    unfold edge
    rw [count]
    obtain ⟨chosen, selected, rfl⟩ := mem_image.mp member
    obtain ⟨sub, size⟩ := mem_powersetCard.mp selected
    rw [← size]
    apply card_le_card
    intro point used
    refine mem_filter.mpr ⟨sub used, mem_image.mpr ⟨chosen.erase point, ?_, ?_⟩⟩
    · exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans sub,
        by rw [card_erase_of_mem used, size, Nat.add_sub_cancel]⟩
    · exact sum_erase_eq_sub used
  have column (point : ℤ) : ∑ total ∈ high, edge total point ≤ low.card := by
    unfold edge
    rw [count]
    exact card_le_card_of_injOn (fun total => total - point)
      (fun _ member => (mem_filter.mp member).2)
      (fun _ _ _ _ same => sub_left_inj.mp same)
  calc
    _ = ∑ _total ∈ high, (degree + 1) := by
      rw [sum_const_nat (m := degree + 1) (fun _ _ => rfl), Nat.mul_comm]
    _ ≤ ∑ total ∈ high, ∑ point ∈ points, edge total point := sum_le_sum row
    _ = ∑ point ∈ points, ∑ total ∈ high, edge total point := sum_comm
    _ ≤ ∑ _point ∈ points, low.card := sum_le_sum fun point _ => column point
    _ = _ := sum_const_nat (fun _ _ => rfl)

def padded (points : Finset ℤ) (free degree : ℕ) : ℤ :=
  profile free (fun index => (sums index points).card) degree

theorem padded_deletion (points : Finset ℤ) (nonneg : ∀ point ∈ points, 0 ≤ point)
    (free degree : ℕ) :
    ((degree : ℤ) + 1) * padded points free (degree + 1) ≤
      ((points.card : ℤ) + free) * padded points free degree := by
  obtain ⟨expanded, _, size, _, counts⟩ := exists_padded_profile points nonneg free
  unfold padded
  rw [← counts, ← counts, ← Nat.cast_add, ← size]
  exact_mod_cast deletion_bound expanded degree

theorem free_selection (points : Finset ℤ) (free degree : ℕ) :
    ((free : ℤ) + 1) * padded points free degree ≤
      ((degree : ℤ) + 1) * padded points (free + 1) (degree + 1) := by
  unfold padded profile
  rw [sum_range_succ' _ (degree + 1), mul_add]
  apply le_add_of_le_of_nonneg
  · rw [mul_sum, mul_sum]
    refine sum_le_sum fun index member => ?_
    rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    have bound : index + 1 ≤ degree + 1 := mem_range.mp member
    have counted := (Nat.add_one_mul_choose_eq free index).le.trans
      (Nat.mul_le_mul_left _ bound)
    rw [Nat.mul_comm ((free + 1).choose (index + 1))] at counted
    exact_mod_cast counted
  · exact mul_nonneg (by omega) (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

theorem padded_step (points : Finset ℤ) (free degree : ℕ) :
    padded points (free + 1) (degree + 1) =
      padded points free (degree + 1) + padded points free degree :=
  profile_succ_succ ..

theorem padded_mono (points : Finset ℤ) (free degree : ℕ) :
    padded points free degree ≤ padded points (free + 1) degree := by
  cases degree with
  | zero => simp [padded]
  | succ degree =>
    rw [padded_step]
    apply le_add_of_nonneg_right
    unfold padded profile
    exact sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem next_weight (points : Finset ℤ) (free degree : ℕ) :
    ((free : ℤ) + 2) * padded points free degree ≤
      ((degree : ℤ) + 1) * padded points (free + 2) (degree + 1) := by
  have bound := free_selection points (free + 1) degree
  rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℤ) + 1 = 2 by decide] at bound
  exact (mul_le_mul_of_nonneg_left (padded_mono points free degree) (by omega)).trans bound

theorem marked_pair (free degree index : ℕ) (enough : 2 * degree ≤ free)
    (bound : index ≤ degree) :
    (free + 2) * (free + 1) * free.choose index ≤
      (degree + 1) * (free + 1 - degree) * (free + 2).choose (index + 1) := by
  have increasing : (index + 1) * (free + 1 - index) ≤
      (degree + 1) * (free + 1 - degree) := by
    have left := Nat.sub_add_cancel (show index ≤ free + 1 by omega)
    have right := Nat.sub_add_cancel (show degree ≤ free + 1 by omega)
    have diff := Nat.mul_le_mul_left (degree - index)
      (show index + 1 ≤ free + 1 - degree by omega)
    have gap := Nat.sub_add_cancel bound
    nlinarith
  calc
    _ = (free + 2) * (free.choose index * (free + 1)) := by ac_rfl
    _ = (free + 2) * ((free + 1).choose index * (free + 1 - index)) := by
      rw [Nat.choose_mul_succ_eq]
    _ = (index + 1) * (free + 1 - index) * (free + 2).choose (index + 1) := by
      rw [← Nat.mul_assoc, Nat.add_one_mul_choose_eq (free + 1)]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ increasing

theorem next_weight_sharp (points : Finset ℤ) (free degree : ℕ) (enough : 2 * degree ≤ free) :
    ((free : ℤ) + 2) * (free + 1 : ℤ) * padded points free degree ≤
      ((degree : ℤ) + 1) * ((free : ℤ) + 1 - degree) *
        padded points (free + 2) (degree + 1) := by
  unfold padded profile
  rw [sum_range_succ' _ (degree + 1), mul_add (_ * _) (∑ _ ∈ _, _) _]
  apply le_add_of_le_of_nonneg
  · rw [mul_sum, mul_sum]
    refine sum_le_sum fun index member => ?_
    rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    have counted := marked_pair free degree index enough (Nat.le_of_lt_succ (mem_range.mp member))
    have cast := Int.ofNat_le.mpr counted
    push_cast [Nat.cast_sub (show degree ≤ free + 1 by omega)] at cast
    exact cast
  · exact mul_nonneg (mul_nonneg (by omega) (by omega))
      (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

theorem padded_growth (points : Finset ℤ) (free degree : ℕ) :
    ((free : ℤ) + 1 - degree) * padded points (free + 1) degree ≤
      ((free : ℤ) + 1) * padded points free degree := by
  cases degree with
  | zero => simp [padded]
  | succ degree =>
    have counted := free_selection points free degree
    rw [Nat.cast_succ, padded_step]
    rw [padded_step] at counted
    linarith

theorem previous_weight (points : Finset ℤ) (nonneg : ∀ point ∈ points, 0 ≤ point)
    (free degree : ℕ) (enough : degree ≤ free) :
    ((degree : ℤ) + 1) * (free + 1 - (degree : ℤ)) * padded points (free + 2) (degree + 1) ≤
      (((points.card : ℤ) + free + 2 * (degree + 1 : ℤ)) * (free + 1 - (degree : ℤ)) +
        ((degree : ℤ) + 1) * degree) * padded points free degree := by
  have high := mul_le_mul_of_nonneg_left (padded_deletion points nonneg free degree)
    (show (0 : ℤ) ≤ free + 1 - (degree : ℤ) by omega)
  have low := mul_le_mul_of_nonneg_left (padded_growth points free degree)
    (show (0 : ℤ) ≤ (degree : ℤ) + 1 by omega)
  rw [padded_step, padded_step]
  linarith

end RestrictedSums.Chain
