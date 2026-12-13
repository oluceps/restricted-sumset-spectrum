module

meta import RestrictedSums.Decision
import RestrictedSums
import Solution

open Finset RestrictedSums

example (order size goal : ℕ) (le : order ≤ size) :
    (∃ points : Finset ℤ, points.card = size ∧
      ((points.powersetCard order).image fun chosen => ∑ value ∈ chosen, value).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order :=
  spectrum order size goal le

example (order size length goal : ℕ) (start : ℤ) (le : order ≤ size) (fits : length ≤ size) :
    (∃ points : Finset ℤ, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      ((points.powersetCard order).image fun chosen => ∑ value ∈ chosen, value).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧
      goal ≤ ∑ degree ∈ range (min order length + 1),
        (size - length).choose (order - degree) * (degree * (length - degree) + 1) := by
  have result := block_spectrum order length (size - length) goal start (by omega)
  rw [Nat.add_sub_of_le fits] at result
  exact result

example (group : Type*) [AddCommGroup group] [DecidableEq group]
    (unbounded : ∀ multiple : ℕ, 0 < multiple → ∃ value : group, multiple • value ≠ 0)
    (order size goal : ℕ) (_start : 3 ≤ order) (le : order ≤ size)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ size.choose order) :
    ∃ points : Finset group, points.card = size ∧
      ((points.powersetCard order).image fun chosen => ∑ value ∈ chosen, value).card = goal := by
  simpa only [groupSums_eq] using problem_five unbounded order size goal le low high

example (group : Type*) [AddCommGroup group] [LinearOrder group] [IsOrderedAddMonoid group]
    [Nontrivial group] (order size goal : ℕ) (_start : 3 ≤ order) (le : order ≤ size)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ size.choose order) :
    ∃ points : Finset group, points.card = size ∧
      ((points.powersetCard order).image fun chosen => ∑ value ∈ chosen, value).card = goal := by
  simpa only [groupSums_eq] using ordered_problem_five group order size goal le low high

example (group : Type*) [AddCommGroup group] [LinearOrder group] [IsOrderedAddMonoid group]
    [Nontrivial group] (order size goal : ℕ) (le : order ≤ size) :
    (∃ points : Finset group, points.card = size ∧
      ((points.powersetCard order).image fun chosen => ∑ value ∈ chosen, value).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order := by
  simpa only [groupSums_eq] using ordered_spectrum group order size goal le

#print axioms spectrum
#print axioms block_spectrum
#print axioms Chain.Fourth.ten_checked
#print axioms Chain.Fourth.band
#print axioms full_spectrum
#print axioms full_block_spectrum
#print axioms integer_problem
#print axioms problem_five
#print axioms ordered_problem_five
#print axioms ordered_problem_five_iff
#print axioms lower_bound_ordered
#print axioms ordered_spectrum
#print axioms Decision.promised
#print axioms Decision.no_promise_reduction
#print axioms Decision.belowUpper_iff
#print axioms Decision.accepts_iff
#print axioms Decision.accepts_bits
#print axioms Decision.acceptsCosted_fst
#print axioms Decision.acceptsCosted_snd_le
#print axioms Decision.promiseDecider
#print axioms Decision.promise_linear_time

#guard (List.range 101).all fun size => (List.range (size + 3)).all fun order =>
  let low := order * (size - order) + 1
  let high := size.choose order
  [0, low - 1, low, low + 1, high - 1, high, high + 1].all fun goal =>
    Decision.accepts order size goal == decide (3 ≤ order ∧ order ≤ size ∧ low ≤ goal ∧ goal ≤ high)

#guard Decision.accepts (10 ^ 100) (2 * 10 ^ 100) (10 ^ 200 + 1)
#guard Decision.accepts 7 269 ((269 : ℕ).choose 7)
#guard !Decision.accepts 7 269 ((269 : ℕ).choose 7 + 1)
