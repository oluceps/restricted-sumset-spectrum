/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The cap for sets containing a block
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedSums

open Finset

/-- The number of restricted `h`-fold sums of a block of length `m` and `r` points in general
position. A subset that uses `h - j` of the `r` points uses `j` points of the block, and the
block has `j * (m - j) + 1` restricted `j`-fold sums for `j ≤ m`. -/
def blockCap (h r m : ℕ) : ℕ :=
  ∑ j ∈ range (min h m + 1), r.choose (h - j) * (j * (m - j) + 1)

end RestrictedSums
