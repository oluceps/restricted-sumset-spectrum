/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import RestrictedSums.DecisionBits
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A bit-cost model for the decision procedure

`acceptsCosted` evaluates `accepts` step by step and adds up the schoolbook bit cost of every
arithmetic operation on binary numbers:

* a product `a * b` costs `(a.size + 1) * (b.size + 1)`;
* an addition, subtraction, comparison or minimum of `a` and `b` costs `a.size + b.size + 1`;
* `goal.log2` costs `goal.size + 1`.

The factorial and the falling factorial are computed by the recurrences `(i + 1)! = (i + 1) * i!`
and `n.descFactorial (i + 1) = (n - i) * n.descFactorial i`, and each step also pays for
incrementing its counter. Control flow is free. The total cost is at most `20 * (N + 1) ^ 4` for
an input of total binary length `N`.

This is a cost model of the algorithm, not a machine model: the charges are definitions.
-/

@[expose] public section

namespace RestrictedSums.Decision

/-- The schoolbook bit cost of multiplying `a` and `b`. -/
def mulCost (a b : ℕ) : ℕ := (a.size + 1) * (b.size + 1)

/-- The bit cost of adding, subtracting, comparing or taking the minimum of `a` and `b`. -/
def linCost (a b : ℕ) : ℕ := a.size + b.size + 1

/-- The value of `i !` and the cost of computing it by repeated multiplication. -/
def factorialCosted : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | i + 1 => ((i + 1) * (factorialCosted i).1,
      (factorialCosted i).2 + linCost i 1 + mulCost (i + 1) (factorialCosted i).1)

/-- The value of `n.descFactorial i` and the cost of computing it by repeated multiplication. -/
def descFactorialCosted (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | i + 1 => ((n - i) * (descFactorialCosted n i).1,
      (descFactorialCosted n i).2 + linCost i 1 + linCost n i +
        mulCost (n - i) (descFactorialCosted n i).1)

/-- `belowUpper` with the cost of each arithmetic operation. -/
def belowUpperCosted (order size goal : ℕ) : Bool × ℕ :=
  let degree := min order (size - order)
  let setup := linCost size order + linCost order (size - order) + (goal.size + 1) +
    linCost goal.log2 degree
  if goal.log2 < degree then (true, setup)
  else
    let falling := descFactorialCosted size degree
    let factorial := factorialCosted degree
    (decide (factorial.1 * goal ≤ falling.1), setup + factorial.2 + falling.2 +
      mulCost factorial.1 goal + linCost (factorial.1 * goal) falling.1)

/-- `accepts` with the cost of each arithmetic operation. -/
def acceptsCosted (order size goal : ℕ) : Bool × ℕ :=
  let low := order * (size - order) + 1
  let checks := linCost 3 order + linCost order size + linCost size order +
    mulCost order (size - order) + linCost (order * (size - order)) 1 + linCost low goal
  let upper := belowUpperCosted order size goal
  (decide (3 ≤ order ∧ order ≤ size ∧ low ≤ goal) && upper.1, checks + upper.2)

/-- The costed factorial computes the factorial. -/
theorem factorialCosted_fst (i : ℕ) : (factorialCosted i).1 = i.factorial := by
  induction i with
  | zero => rfl
  | succ i ih => simp [factorialCosted, ih, Nat.factorial_succ]

/-- The costed falling factorial computes the falling factorial. -/
theorem descFactorialCosted_fst (n i : ℕ) : (descFactorialCosted n i).1 = n.descFactorial i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [descFactorialCosted, ih, Nat.descFactorial_succ]

/-- The costed upper bound test computes `belowUpper`. -/
theorem belowUpperCosted_fst (order size goal : ℕ) :
    (belowUpperCosted order size goal).1 = belowUpper order size goal := by
  simp only [belowUpperCosted, belowUpper]
  split <;> simp [factorialCosted_fst, descFactorialCosted_fst]

/-- The cost model evaluates the decision procedure. -/
theorem acceptsCosted_fst (order size goal : ℕ) :
    (acceptsCosted order size goal).1 = accepts order size goal := by
  simp [acceptsCosted, accepts, belowUpperCosted_fst]

/-- Each of the `i` steps of the factorial costs at most a fixed amount depending on `D ≥ i`. -/
theorem factorialCosted_snd_le {D i : ℕ} (hi : i ≤ D) :
    (factorialCosted i).2 ≤ i * (D.size + 2 + (D.size + 1) * (D * D.size + 2)) := by
  induction i with
  | zero => simp [factorialCosted]
  | succ i ih =>
    have previous := ih (by omega)
    have counter : linCost i 1 ≤ D.size + 2 := by
      have := Nat.size_le_size (show i ≤ D by omega)
      have : (1 : ℕ).size = 1 := by decide
      simp only [linCost]
      omega
    have product : mulCost (i + 1) (factorialCosted i).1 ≤ (D.size + 1) * (D * D.size + 2) := by
      rw [factorialCosted_fst, mulCost]
      apply Nat.mul_le_mul
      · have := Nat.size_le_size hi
        omega
      · have := size_factorial_le i
        have : i * i.size ≤ D * D.size := Nat.mul_le_mul (by omega) (Nat.size_le_size (by omega))
        omega
    simp only [factorialCosted]
    rw [Nat.succ_mul]
    omega

/-- Each of the `i` steps of the falling factorial costs at most a fixed amount depending on
`n` and `D ≥ i`. -/
theorem descFactorialCosted_snd_le {n D i : ℕ} (hi : i ≤ D) :
    (descFactorialCosted n i).2 ≤
      i * (D.size + 2 + (n.size + D.size + 1) + (n.size + 1) * (D * n.size + 2)) := by
  induction i with
  | zero => simp [descFactorialCosted]
  | succ i ih =>
    have previous := ih (by omega)
    have small : i.size ≤ D.size := Nat.size_le_size (by omega)
    have one : (1 : ℕ).size = 1 := by decide
    have counter : linCost i 1 ≤ D.size + 2 := by simp only [linCost]; omega
    have difference : linCost n i ≤ n.size + D.size + 1 := by simp only [linCost]; omega
    have product : mulCost (n - i) (descFactorialCosted n i).1 ≤
        (n.size + 1) * (D * n.size + 2) := by
      rw [descFactorialCosted_fst, mulCost]
      apply Nat.mul_le_mul
      · have := Nat.size_le_size (Nat.sub_le n i)
        omega
      · have := size_descFactorial_le n i
        have : i * n.size ≤ D * n.size := Nat.mul_le_mul_right _ (by omega)
        omega
    simp only [descFactorialCosted]
    rw [Nat.succ_mul]
    omega

/-- The bound on the cost of `belowUpperCosted` for inputs of total binary length `N`. -/
def belowUpperBound (N : ℕ) : ℕ :=
  7 * N + 4 + N * (N + 2 + (N + 1) * (N * N + 2)) +
    N * (N + 2 + (2 * N + 1) + (N + 1) * (N * N + 2)) + (N * N + 2) * (N + 1) +
    (2 * N * N + N + 3)

/-- The cost of the upper bound test for inputs of total binary length at most `N`. -/
theorem belowUpperCosted_snd_le {order size goal N : ℕ} (hN : inputBits order size goal ≤ N) :
    (belowUpperCosted order size goal).2 ≤ belowUpperBound N := by
  obtain ⟨hso, -, -, hd, hlog, branch⟩ := accepts_bits hN
  unfold inputBits at hN
  have ho : order.size ≤ N := by omega
  have hs : size.size ≤ N := by omega
  have hg : goal.size ≤ N := by omega
  simp only [belowUpperCosted, belowUpperBound]
  set D := min order (size - order) with hD
  have setup : linCost size order + linCost order (size - order) + (goal.size + 1) +
      linCost goal.log2 D ≤ 7 * N + 4 := by
    simp only [linCost]
    omega
  split
  · omega
  rename_i taken
  obtain ⟨hdeg, parts, hfinal⟩ := branch taken
  have factorial : (factorialCosted D).2 ≤ N * (N + 2 + (N + 1) * (N * N + 2)) :=
    (factorialCosted_snd_le le_rfl).trans (by gcongr)
  have falling : (descFactorialCosted size D).2 ≤
      N * (N + 2 + (2 * N + 1) + (N + 1) * (N * N + 2)) :=
    (descFactorialCosted_snd_le le_rfl).trans (by gcongr; omega)
  have product : mulCost (factorialCosted D).1 goal ≤ (N * N + 2) * (N + 1) := by
    rw [factorialCosted_fst, mulCost]
    have := (parts D le_rfl).1
    exact Nat.mul_le_mul (by omega) (by omega)
  have compare : linCost ((factorialCosted D).1 * goal) (descFactorialCosted size D).1 ≤
      2 * N * N + N + 3 := by
    rw [factorialCosted_fst, descFactorialCosted_fst, linCost]
    have := (parts D le_rfl).2
    have : 2 * N * N = N * N + N * N := by ring
    omega
  omega

/-- For an input of total binary length `N`, the cost model charges at most `20 * (N + 1) ^ 4`
bit operations. -/
theorem acceptsCosted_snd_le (order size goal : ℕ) :
    (acceptsCosted order size goal).2 ≤ 20 * (inputBits order size goal + 1) ^ 4 := by
  set N := inputBits order size goal with hN
  obtain ⟨hso, lowSize, hlow, -, -, -⟩ := accepts_bits (le_of_eq hN.symm)
  have upper := belowUpperCosted_snd_le (le_of_eq hN.symm)
  have ho : order.size ≤ N := by rw [hN, inputBits]; omega
  have hs : size.size ≤ N := by rw [hN, inputBits]; omega
  have hg : goal.size ≤ N := by rw [hN, inputBits]; omega
  have three : (3 : ℕ).size = 2 := by decide
  have one : (1 : ℕ).size = 1 := by decide
  have product : mulCost order (size - order) ≤ (N + 1) * (N + 1) := by
    rw [mulCost]
    exact Nat.mul_le_mul (by omega) (by omega)
  have checks : linCost 3 order + linCost order size + linCost size order +
      mulCost order (size - order) + linCost (order * (size - order)) 1 +
      linCost (order * (size - order) + 1) goal ≤ (N + 1) * (N + 1) + 11 * N + 10 := by
    simp only [linCost] at *
    omega
  simp only [acceptsCosted]
  calc _ ≤ (N + 1) * (N + 1) + 11 * N + 10 + belowUpperBound N := Nat.add_le_add checks upper
    _ ≤ 20 * (N + 1) ^ 4 := by
      simp only [belowUpperBound]
      ring_nf
      omega

end RestrictedSums.Decision
