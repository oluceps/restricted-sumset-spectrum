/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

/-!
# The lower bound in linearly ordered abelian groups

A `k`-element subset of a linearly ordered abelian group has at least `h * (k - h) + 1`
distinct sums of `h` distinct elements. Inserting a new maximum `t` into a set whose largest
`h`-fold sum is `s = ∑ u ∈ U, u` creates the `h` new sums `s - x + t` for `x ∈ U`, all larger
than `s`. The argument uses only the order and cancellation, not discreteness.
-/

public section

namespace RestrictedSums

open Finset

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [DecidableEq G]

/-- A new maximum `t` gives `h` new sums: replace each member of a maximizing subset by `t`. -/
private theorem card_subsetSums_insert_max (h : ℕ) (A : Finset G) {t : G} (hA : h ≤ A.card)
    (ht : ∀ x ∈ A, x < t) :
    ((A.powersetCard h).image fun U => ∑ u ∈ U, u).card + h ≤
      (((insert t A).powersetCard h).image fun U => ∑ u ∈ U, u).card := by
  cases h with
  | zero => simp
  | succ j =>
    set S := (A.powersetCard (j + 1)).image fun U => ∑ u ∈ U, u with hS
    have hne : S.Nonempty := (powersetCard_nonempty.mpr hA).image _
    set s := S.max' hne with hs
    obtain ⟨U, hU, hsum⟩ := mem_image.mp (max'_mem S hne)
    change ∑ u ∈ U, u = s at hsum
    obtain ⟨hUA, hcard⟩ := mem_powersetCard.mp hU
    have htA : t ∉ A := fun hmem => lt_irrefl t (ht t hmem)
    have hfresh {x : G} (hx : x ∈ U) : t ∉ U.erase x :=
      fun hmem => htA (hUA (mem_of_mem_erase hmem))
    let T := U.image fun x => t + s - x
    have hcardT : T.card = j + 1 :=
      (card_image_of_injective U (sub_right_injective (b := t + s))).trans hcard
    have habove {y : G} (hy : y ∈ T) : s < y := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hshift : t + s - x = s + (t - x) := by abel
      rw [hshift]
      exact lt_add_of_pos_right s (sub_pos.mpr (ht x (hUA hx)))
    have hdisjoint : Disjoint S T := disjoint_left.mpr fun y hy hyT =>
      not_lt_of_ge (le_max' S y hy) (habove hyT)
    have hsub : S ∪ T ⊆ ((insert t A).powersetCard (j + 1)).image fun U => ∑ u ∈ U, u := by
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · exact image_subset_image (powersetCard_mono (subset_insert t A)) hy
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        refine mem_image.mpr ⟨insert t (U.erase x), mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · exact insert_subset_insert t ((erase_subset x U).trans hUA)
        · rw [card_insert_of_notMem (hfresh hx), card_erase_of_mem hx, hcard]
          omega
        · have herase : ∑ u ∈ U.erase x, u + x = ∑ u ∈ U, u := sum_erase_add U _ hx
          rw [hsum] at herase
          change ∑ u ∈ insert t (U.erase x), u = t + s - x
          rw [sum_insert (hfresh hx), ← herase]
          abel
    calc S.card + (j + 1) = (S ∪ T).card := by rw [card_union_of_disjoint hdisjoint, hcardT]
      _ ≤ _ := card_le_card hsub

/-- A `k`-element subset of a linearly ordered abelian group has at least `h * (k - h) + 1`
sums of `h` distinct elements. The proof inserts the elements in increasing order. -/
theorem lower_bound_ordered (h : ℕ) (A : Finset G) (hA : h ≤ A.card) :
    h * (A.card - h) + 1 ≤ ((A.powersetCard h).image fun U => ∑ u ∈ U, u).card := by
  induction A using Finset.induction_on_max with
  | empty =>
    obtain rfl : h = 0 := by simpa using hA
    simp
  | insert t A ht ih =>
    have htA : t ∉ A := fun hmem => lt_irrefl t (ht t hmem)
    have hpos : 0 < (((insert t A).powersetCard h).image fun U => ∑ u ∈ U, u).card :=
      card_pos.mpr ((powersetCard_nonempty.mpr hA).image _)
    rw [card_insert_of_notMem htA] at hA ⊢
    by_cases hle : h ≤ A.card
    · have hstep := card_subsetSums_insert_max h A hle ht
      have hprev := ih hle
      rw [show A.card + 1 - h = A.card - h + 1 by omega, Nat.mul_succ]
      omega
    · rw [show A.card + 1 - h = 0 by omega]
      omega

end RestrictedSums
