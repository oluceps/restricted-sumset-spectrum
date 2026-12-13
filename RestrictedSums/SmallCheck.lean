/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import RestrictedSums.BitSums
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A checker for small sets

`row_card` counts sums of any order in a list of distinct natural numbers.
-/

public section

namespace RestrictedSums

open Finset BitSums

/-! ### Bit masks -/

/-- Bit `s` of `mask xs j` records whether `s` is a sum of `j` entries of `xs`. -/
private def mask : List ℕ → ℕ → ℕ
  | _, 0 => 1
  | [], _ + 1 => 0
  | x :: xs, j + 1 => mask xs (j + 1) ||| (mask xs j <<< x)

private theorem sums_nonneg {xs : List ℕ} {j : ℕ} {y : ℤ}
    (hy : y ∈ sums j (xs.toFinset.image Int.ofNat)) : 0 ≤ y := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hy
  refine sum_nonneg fun u hu => ?_
  obtain ⟨n, _, rfl⟩ := mem_image.mp ((mem_powersetCard.mp hU).1 hu)
  exact Int.natCast_nonneg n

private theorem testBit_mask {xs : List ℕ} (hxs : xs.Nodup) (j s : ℕ) :
    (mask xs j).testBit s = true ↔ (s : ℤ) ∈ sums j (xs.toFinset.image Int.ofNat) := by
  induction xs generalizing j s with
  | nil => cases j <;> simp [mask, sums, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | cons x xs ih =>
    cases j with
    | zero => simp [mask, sums, Nat.testBit_one_eq_true_iff_self_eq_zero]
    | succ j =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hxs
      have hfresh : Int.ofNat x ∉ xs.toFinset.image Int.ofNat := by simpa using hx
      rw [mask, Nat.testBit_or, Bool.or_eq_true, ih hxs, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, ih hxs, List.toFinset_cons, image_insert, sums_insert hfresh, mem_union,
        mem_image]
      refine or_congr_right ⟨fun ⟨hle, hs⟩ => ⟨_, hs, ?_⟩, fun ⟨y, hy, hs⟩ => ?_⟩
      · change (x : ℤ) + ((s - x : ℕ) : ℤ) = s
        omega
      · change (x : ℤ) + y = s at hs
        have hy₀ := sums_nonneg hy
        exact ⟨by omega, by rwa [show ((s - x : ℕ) : ℤ) = y by omega]⟩

private theorem card_sums_list {xs : List ℕ} (hxs : xs.Nodup) (j : ℕ) :
    (sums j (xs.toFinset.image Int.ofNat)).card = popcount (mask xs j) :=
  card_eq_popcount (fun _ hy => sums_nonneg hy) (testBit_mask hxs j)

/-- Insert the point `x` into a list of masks of consecutive orders. The mask `prev` belongs to
the order before the first one. -/
@[expose] def insertRow (x : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, a :: l => (a ||| (prev <<< x)) :: insertRow x a l

/-- The masks of the orders `0, ..., h`. -/
@[expose] def row (h : ℕ) : List ℕ → List ℕ
  | [] => 1 :: List.replicate h 0
  | x :: xs => insertRow x 0 (row h xs)

private theorem insertRow_mask (x : ℕ) (xs : List ℕ) (j n : ℕ) :
    insertRow x (mask xs j) ((List.range' (j + 1) n).map (mask xs)) =
      (List.range' (j + 1) n).map (mask (x :: xs)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, insertRow, ih]
    rfl

private theorem row_eq (h : ℕ) (xs : List ℕ) :
    row h xs = (List.range' 0 (h + 1)).map (mask xs) := by
  induction xs with
  | nil =>
    rw [List.range'_succ, List.map_cons, row]
    congr 1
    symm
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (List.mem_range'_1.mp hj).1; omega⟩
    rfl
  | cons x xs ih =>
    rw [row, ih, List.range'_succ, List.map_cons, List.map_cons, insertRow, insertRow_mask]
    simp [mask]

theorem row_card_of_le {points : List ℕ} (distinct : points.Nodup) {degree limit : ℕ}
    (inside : degree ≤ limit) :
    popcount ((row limit points).getD degree 0) =
      (sums degree (points.toFinset.image Int.ofNat)).card := by
  rw [card_sums_list distinct]
  rw [row_eq]
  simp [List.getD, Nat.lt_succ_of_le inside]

theorem row_card {points : List ℕ} (distinct : points.Nodup) (degree : ℕ) :
    popcount ((row degree points).getD degree 0) =
      (sums degree (points.toFinset.image Int.ofNat)).card :=
  row_card_of_le distinct le_rfl

theorem all_range_step {test : ℕ → Bool} {limit : ℕ} (last : test limit = true)
    (prev : (List.range limit).all test = true) : (List.range (limit + 1)).all test = true := by
  rw [List.range_succ, List.all_append, prev]
  simp [last]

end RestrictedSums
