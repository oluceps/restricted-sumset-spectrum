/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import RestrictedSums.Bounds
import Mathlib.Tactic.Ring

/-!
# A block and one moving point

For a point `v` to the right of a block, the sums that use `v` form a translate of an interval.
As `v` moves one step to the right, each restricted sumset gains at most one element.
-/

public section

namespace RestrictedSums

open Finset

/-- The sizes of all restricted sumsets of `A`. -/
abbrev sizes (A : Finset ℤ) : ℕ → ℤ := fun j => (sums j A).card

theorem sizes_zero (A : Finset ℤ) : sizes A 0 = 1 := by
  simp [sizes, card_sums_zero]

theorem sizes_one (A : Finset ℤ) : sizes A 1 = A.card := by
  simp [sizes, sums_one]

theorem sizes_block {j m : ℕ} (hj : j ≤ m) : sizes (block m) j = j * (m - j) + 1 := by
  rw [sizes, card_sums_block hj, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj, Nat.cast_one]

/-- The sums of `i + 1` elements of a block and a point `v` to its right. -/
theorem sizes_insert_block {i m : ℕ} {v : ℤ} (hi : i + 1 ≤ m) (hv : (m : ℤ) ≤ v) :
    sizes (insert v (block m)) (i + 1) =
      sizes (block m) (i + 1) + min (sizes (block m) i) (v - m + i + 1) := by
  have hP : 0 ≤ (i : ℤ) * (m - i) := Int.mul_nonneg (by omega) (by omega)
  have hQ : 0 ≤ ((i + 1 : ℕ) : ℤ) * (m - (i + 1 : ℕ)) := Int.mul_nonneg (by omega) (by omega)
  have hPQ : ((i + 1 : ℕ) : ℤ) * (m - (i + 1 : ℕ)) = i * (m - i) + m - 2 * i - 1 := by
    push_cast
    ring
  have hC := choose_two_succ i
  rw [sizes_block hi, sizes_block (show i ≤ m by omega), sizes, sums_insert (notMem_block hv),
    sums_block hi, sums_block (show i ≤ m by omega), image_add_icc,
    card_interval_union (by omega) (by omega) (by omega) (by omega)]
  omega

/-- Moving the point one step to the right adds at most one sum of each order. -/
theorem sizes_insert_block_step {j m : ℕ} {v : ℤ} (hj : j ≤ m) (hv : (m : ℤ) ≤ v) :
    sizes (insert (v + 1) (block m)) j ≤ sizes (insert v (block m)) j + 1 := by
  cases j with
  | zero => rw [sizes_zero, sizes_zero]; decide
  | succ i =>
    rw [sizes_insert_block hj hv, sizes_insert_block hj (by omega)]
    omega

/-- Once `v` is far enough to the right, it behaves like a point in general position. -/
theorem profile_insert_block {n m : ℕ} {v : ℤ} (hn : n ≤ m) (hv : (m : ℤ) ≤ v)
    (hfar : ∀ i < n, (i : ℤ) * (m - i) ≤ v - m + i) (q : ℕ) :
    profile q (sizes (insert v (block m))) n = blockCap n (q + 1) m := by
  rw [← profile_block]
  refine profile_shift (n := n) (by rw [sizes_zero]; exact (sizes_zero _).symm) (fun i hi => ?_) q le_rfl
  have hmin : sizes (block m) i ≤ v - m + i + 1 := by
    rw [sizes_block (show i ≤ m by omega)]
    have := hfar i hi
    omega
  rw [sizes_insert_block (by omega) hv, min_eq_left hmin]

/-- At its first position, the moving point lengthens the block. -/
theorem profile_insert_block_start (n q m : ℕ) :
    profile q (sizes (insert (m : ℤ) (block m))) n = blockCap n q (m + 1) := by
  rw [← profile_block, block_succ]

end RestrictedSums
