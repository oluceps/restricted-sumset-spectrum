/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import RestrictedSums.Decision
public import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Bit lengths in the decision procedure

`Nat.size n` is the number of binary digits of `n`, so `Nat.size n ≤ b ↔ n < 2 ^ b`, and it is the
length of the binary encoding `Nat.bits n`. Write `N = inputBits order size goal` for the total
binary length of an input triple. Every product that `accepts` forms has `O(N ^ 2)` bits: the
admissibility test uses numbers of at most `2 * N + 1` bits. The falling-factorial comparison in
`belowUpper` runs only when the smaller complementary order `degree` is at most `N`. Its
partial products `i !` and `size.descFactorial i` for `i ≤ degree` then have at most
`N * N + 1` bits, and the final product `degree ! * goal` has at most `N * N + N + 1` bits.
Each of the two products has `degree` factors.
-/

@[expose] public section

namespace RestrictedSums.Decision

/-- The total length of the binary representations of the three inputs. -/
def inputBits (order size goal : ℕ) : ℕ := order.size + size.size + goal.size

/-- A product has at most as many bits as its two factors together. -/
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- Adding one adds at most one bit. -/
theorem size_succ_le (a : ℕ) : (a + 1).size ≤ a.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self a
  omega

/-- A `j`-th power of `a` has at most `j * a.size + 1` bits. -/
theorem size_pow_le (a j : ℕ) : (a ^ j).size ≤ j * a.size + 1 := by
  rw [Nat.size_le]
  calc a ^ j ≤ (2 ^ a.size) ^ j := Nat.pow_le_pow_left (Nat.lt_size_self a).le j
    _ = 2 ^ (j * a.size) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (j * a.size + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- A falling factorial with `j` factors at most `n` has at most `j * n.size + 1` bits. -/
theorem size_descFactorial_le (n j : ℕ) : (n.descFactorial j).size ≤ j * n.size + 1 :=
  (Nat.size_le_size (Nat.descFactorial_le_pow n j)).trans (size_pow_le n j)

/-- The factorial `j !` has at most `j * j.size + 1` bits. -/
theorem size_factorial_le (j : ℕ) : j.factorial.size ≤ j * j.size + 1 := by
  rw [← Nat.descFactorial_self]
  exact size_descFactorial_le j j

/-- A number has at most as many bits as its value. -/
theorem size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-- The base-two logarithm is below the bit length. -/
theorem log2_le_size (n : ℕ) : n.log2 ≤ n.size := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · simp
  exact ((Nat.log2_lt pos.ne').mpr (Nat.lt_size_self n)).le

/-- The falling-factorial comparison in `belowUpper` runs only when the smaller complementary
order is at most the bit length of the target. -/
theorem degree_le_of_branch {order size goal : ℕ}
    (branch : ¬ goal.log2 < min order (size - order)) : min order (size - order) ≤ goal.size :=
  (Nat.le_of_not_lt branch).trans (log2_le_size goal)

/-- Bit lengths of the numbers formed by `accepts`, for an input of total binary length at most
`N`. -/
theorem accepts_bits {order size goal N : ℕ} (hN : inputBits order size goal ≤ N) :
    (size - order).size ≤ N ∧ (order * (size - order)).size ≤ 2 * N ∧
      (order * (size - order) + 1).size ≤ 2 * N + 1 ∧
      (min order (size - order)).size ≤ N ∧ goal.log2.size ≤ N ∧
      (¬ goal.log2 < min order (size - order) → min order (size - order) ≤ N ∧
        (∀ i ≤ min order (size - order),
          i.factorial.size ≤ N * N + 1 ∧ (size.descFactorial i).size ≤ N * N + 1) ∧
        ((min order (size - order)).factorial * goal).size ≤ N * N + N + 1) := by
  unfold inputBits at hN
  have ho : order.size ≤ N := by omega
  have hs : size.size ≤ N := by omega
  have hg : goal.size ≤ N := by omega
  have hso : (size - order).size ≤ N := (Nat.size_le_size (Nat.sub_le size order)).trans hs
  have hd : (min order (size - order)).size ≤ N := (Nat.size_le_size (min_le_left _ _)).trans ho
  have hprod : (order * (size - order)).size ≤ 2 * N := by
    have := size_mul_le order (size - order)
    omega
  have hlow : (order * (size - order) + 1).size ≤ 2 * N + 1 := by
    have := size_succ_le (order * (size - order))
    omega
  have hlog : goal.log2.size ≤ N :=
    (Nat.size_le_size ((log2_le_size goal).trans (size_le_self goal))).trans hg
  refine ⟨hso, hprod, hlow, hd, hlog, fun branch => ?_⟩
  have hdeg : min order (size - order) ≤ N := (degree_le_of_branch branch).trans hg
  have parts : ∀ i ≤ min order (size - order),
      i.factorial.size ≤ N * N + 1 ∧ (size.descFactorial i).size ≤ N * N + 1 := by
    intro i hi
    have hiN : i ≤ N := hi.trans hdeg
    have hisize : i.size ≤ N := (size_le_self i).trans hiN
    constructor
    · have := Nat.mul_le_mul hiN hisize
      have := size_factorial_le i
      omega
    · have := Nat.mul_le_mul hiN hs
      have := size_descFactorial_le size i
      omega
  refine ⟨hdeg, parts, ?_⟩
  have := (parts _ le_rfl).1
  have := size_mul_le (min order (size - order)).factorial goal
  omega

end RestrictedSums.Decision
