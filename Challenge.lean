module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The complete spectrum of restricted sumset sizes

For a finite set $A$ of integers, count the distinct sums of its $h$-element subsets.
For any $0\le h\le k$, the first theorem determines which counts occur for the sets of
$k=m+r$ integers that contain a specified block of $m$ consecutive integers. The second determines
which counts occur for arbitrary sets of $k$ integers. The remaining statements give
existence in abelian groups of unbounded exponent, determine the exact spectrum in
nontrivial linearly ordered abelian groups, characterize the ordered groups that admit
witnesses for Nathanson's Problem 5 and verify a decision procedure on triples of natural
numbers.
The theorem bodies here are deliberate placeholders.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedSums

/-- The set of distinct sums of $j$ distinct elements of $A$. -/
def sums (j : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powersetCard j).image (fun U => ∑ u ∈ U, u)

open Finset

/-- The number of $h$-fold sums of a block of $m$ consecutive integers and $r$ points in general
position. A subset that uses $h-j$ of the $r$ points uses $j$ points of the block, and the block
has $j(m-j)+1$ distinct sums of $j$ elements for $j\le m$. -/
def blockCap (h r m : ℕ) : ℕ :=
  ∑ j ∈ range (min h m + 1), r.choose (h - j) * (j * (m - j) + 1)

/-- Let $k=m+r\ge h$. The counts for sets of
$k$ integers containing $[a,a+m-1]$ are exactly the integers from $h(k-h)+1$ through the cap
$U_h(m,r)$, written `blockCap h r m`.
Containing the block allows a longer consecutive run, and for $m=0$ the block is empty. -/
theorem block_spectrum (h m r t : ℕ) (a : ℤ) (hk : h ≤ m + r) :
    (∃ A : Finset ℤ, A.card = m + r ∧ Icc a (a + (m : ℤ) - 1) ⊆ A ∧ (sums h A).card = t) ↔
      h * (m + r - h) + 1 ≤ t ∧ t ≤ blockCap h r m := by
  sorry

/-- Let $k\ge h$. The counts for sets of $k$
integers are exactly the integers from $h(k-h)+1$ through $\binom{k}{h}$. -/
theorem spectrum (h k t : ℕ) (hk : h ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ (sums h A).card = t) ↔
      h * (k - h) + 1 ≤ t ∧ t ≤ k.choose h := by
  sorry

/-- No positive integer annihilates every element of the group. -/
def UnboundedExponent (group : Type*) [AddCommGroup group] : Prop :=
  ∀ multiple : ℕ, 0 < multiple → ∃ value : group, multiple • value ≠ 0

section

variable {group : Type*} [AddCommGroup group]

/-- The distinct sums of subsets of the given size in an abelian group. -/
noncomputable def groupSums (order : ℕ) (points : Finset group) : Finset group :=
  open scoped Classical in
  (points.powersetCard order).image fun chosen => ∑ value ∈ chosen, value

/-- Every size in the integer spectrum occurs in any abelian group of unbounded
exponent. A group with torsion may admit additional sizes. -/
theorem problem_five (unbounded : UnboundedExponent group) (order size goal : ℕ)
    (enough : order ≤ size) (low : order * (size - order) + 1 ≤ goal)
    (high : goal ≤ size.choose order) :
    ∃ points : Finset group, points.card = size ∧ (groupSums order points).card = goal := by
  sorry

/-- For every admissible input to Problem 5, a linearly ordered abelian group
has a witness exactly when the group is nontrivial. -/
theorem ordered_problem_five_iff (group : Type*) [AddCommGroup group] [LinearOrder group]
    [IsOrderedAddMonoid group] (order size goal : ℕ) (start : 3 ≤ order) (enough : order ≤ size)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ size.choose order) :
    (∃ points : Finset group, points.card = size ∧ (groupSums order points).card = goal) ↔
      Nontrivial group := by
  sorry

/-- In a nontrivial linearly ordered abelian group the sizes are exactly those for integers:
for $h \le k$, the counts for sets of $k$ elements are the integers from $h(k-h)+1$ through
$\binom{k}{h}$. -/
theorem ordered_spectrum (group : Type*) [AddCommGroup group] [LinearOrder group]
    [IsOrderedAddMonoid group] [Nontrivial group] (order size goal : ℕ) (enough : order ≤ size) :
    (∃ points : Finset group, points.card = size ∧ (groupSums order points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order := by
  sorry

end

namespace Decision

/-- The numerical promise on the three inputs of Problem 5. -/
def Admissible (order size goal : ℕ) : Prop :=
  3 ≤ order ∧ order ≤ size ∧ order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order

/-- A set of the given size realizes the requested count of distinct sums. -/
def Attainable (group : Type*) [AddCommGroup group] (order size goal : ℕ) : Prop :=
  ∃ points : Finset group, points.card = size ∧ (groupSums order points).card = goal

/-- Test the binomial upper bound for `order ≤ size`. For the smaller
complementary order `degree`, the binomial coefficient is at least `2 ^ degree`.
When `goal.log2 ≥ degree`, compare with a falling factorial. -/
def belowUpper (order size goal : ℕ) : Bool :=
  let degree := min order (size - order)
  if goal.log2 < degree then true
  else decide (degree.factorial * goal ≤ size.descFactorial degree)

/-- Reject inadmissible triples and accept every admissible triple. -/
def accepts (order size goal : ℕ) : Bool :=
  decide (3 ≤ order ∧ order ≤ size ∧ order * (size - order) + 1 ≤ goal) &&
    belowUpper order size goal

variable {group : Type*} [AddCommGroup group] {order size goal : ℕ}

/-- In every abelian group of unbounded exponent, acceptance is equivalent to
admissibility together with existence of a witness. -/
theorem accepts_iff (unbounded : UnboundedExponent group) :
    accepts order size goal = true ↔ Admissible order size goal ∧ Attainable group order size goal := by
  sorry

end Decision

end RestrictedSums
