/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval

/-!
# Restricted sumsets

`sums j A` is the set of sums of `j` distinct elements of a finite set of integers, and
`block m` is the set of the first `m` nonnegative integers.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedSums

/-- Distinct sums of `j` distinct elements of `A`. -/
def sums (j : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powersetCard j).image (fun U => ∑ u ∈ U, u)

theorem sums_insert {j : ℕ} {A : Finset ℤ} {t : ℤ} (ht : t ∉ A) :
    sums (j + 1) (insert t A) = sums (j + 1) A ∪ (sums j A).image (t + ·) := by
  rw [sums, Finset.powersetCard_succ_insert ht, Finset.image_union]
  congr 1
  rw [Finset.image_image, sums, Finset.image_image]
  apply Finset.image_congr
  intro U hU
  change ∑ u ∈ insert t U, u = t + ∑ u ∈ U, u
  exact Finset.sum_insert (fun h => ht ((Finset.mem_powersetCard.mp hU).1 h))

theorem sums_one (A : Finset ℤ) : sums 1 A = A := by
  ext x
  simp only [sums, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨U, ⟨hU, hc⟩, hsum⟩
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.sum_singleton] at hsum
    exact hsum ▸ hU (Finset.mem_singleton_self u)
  · intro hx
    exact ⟨{x}, ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩,
      Finset.sum_singleton _ _⟩

open Finset

/-- Translating all points by `v` translates the restricted `j`-sums by `j * v`. -/
theorem sums_image_add_left (v : ℤ) (A : Finset ℤ) (j : ℕ) :
    sums j (A.image (v + ·)) = (sums j A).image ((j : ℤ) * v + ·) := by
  let e : ℤ ↪ ℤ := ⟨(v + ·), add_right_injective v⟩
  change sums j (A.image e) = _
  rw [← map_eq_image, sums, powersetCard_map, map_eq_image, image_image, sums, image_image]
  apply image_congr
  intro U hU
  change ∑ x ∈ U.map e, x = j * v + ∑ x ∈ U, x
  rw [sum_map]
  change ∑ x ∈ U, (v + x) = _
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hU).2]

theorem image_add_icc (t a b : ℤ) :
    (Icc a b).image (t + ·) = Icc (t + a) (t + b) := by
  ext x
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨y, hy, rfl⟩
    omega
  · intro hx
    exact ⟨x - t, by omega, by omega⟩

/-- The consecutive integers from zero through `m - 1`. -/
def block (m : ℤ) : Finset ℤ := Icc 0 (m-1)

/-- The size of a union of two intervals, the second of which ends no earlier and starts no earlier. -/
theorem card_interval_union {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d)
    (hac : a ≤ c) (hbd : b ≤ d) :
    ((Icc a b ∪ Icc c d).card : ℤ) = b - a + 1 + min (d - c + 1) (d - b) := by
  have htail : Icc c d \ Icc a b = Icc (max c (b + 1)) d := by
    ext x
    simp only [mem_sdiff, mem_Icc, max_le_iff]
    omega
  rw [union_comm, ← card_sdiff_add_card, htail, Nat.cast_add, Int.card_Icc, Int.card_Icc]
  omega

/-- For an integer sequence with upward steps at most `D`, the first value at or
above the target overshoots it by at most `D - 1`. -/
theorem discrete_intermediate_value (f : ℤ → ℤ) {a b t D : ℤ} (hab : a ≤ b) (hD : 0 < D)
    (hstep : ∀ v, a ≤ v → v < b → f (v + 1) ≤ f v + D) (hlo : f a ≤ t) (hhi : t ≤ f b) :
    ∃ v d : ℤ, a ≤ v ∧ v ≤ b ∧ 0 ≤ d ∧ d ≤ D - 1 ∧ f v - d = t := by
  induction b, hab using Int.leInduction with
  | base => exact ⟨a, 0, le_rfl, le_rfl, le_rfl, by omega, by omega⟩
  | succ b hab ih =>
    by_cases hprev : t ≤ f b
    · obtain ⟨v, d, hv, hvb, hd, hdD, he⟩ := ih (fun v hv hvb => hstep v hv (by omega)) hprev
      exact ⟨v, d, hv, by omega, hd, hdD, he⟩
    · have := hstep b hab (by omega)
      exact ⟨b + 1, f (b + 1) - t, by omega, le_rfl, by omega, by omega, by omega⟩

end RestrictedSums
