module

public import RestrictedSums.GroupTransfer

@[expose] public section

namespace RestrictedSums.Decision

def Admissible (order size goal : ℕ) : Prop :=
  3 ≤ order ∧ order ≤ size ∧ order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order

def Attainable (group : Type*) [AddCommGroup group] (order size goal : ℕ) : Prop :=
  ∃ points : Finset group, points.card = size ∧ (groupSums order points).card = goal

variable {group : Type*} [AddCommGroup group] {order size goal : ℕ}

theorem promised (unbounded : UnboundedExponent group) (valid : Admissible order size goal) :
    Attainable group order size goal :=
  problem_five unbounded order size goal valid.2.1 valid.2.2.1 valid.2.2.2

theorem no_promise_reduction (unbounded : UnboundedExponent group)
    {source : Type*} (yes : source → Prop) (negative : ∃ input, ¬ yes input) :
    ¬ ∃ encode : source → ℕ × ℕ × ℕ, ∀ input,
      Admissible (encode input).1 (encode input).2.1 (encode input).2.2 ∧
      (yes input ↔ Attainable group (encode input).1 (encode input).2.1 (encode input).2.2) := by
  rintro ⟨encode, specification⟩
  obtain ⟨input, no⟩ := negative
  obtain ⟨valid, equivalent⟩ := specification input
  exact no (equivalent.mpr (promised unbounded valid))

theorem power_le_choose (half : 2 * order ≤ size) : 2 ^ order ≤ size.choose order := by
  induction order generalizing size with
  | zero => simp
  | succ degree ih =>
    obtain ⟨previous, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : size ≠ 0)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos degree)
    rw [← Nat.add_one_mul_choose_eq, pow_succ, mul_assoc, mul_comm (2 ^ degree)]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

def belowUpper (order size goal : ℕ) : Bool :=
  let degree := min order (size - order)
  if goal.log2 < degree then true
  else decide (degree.factorial * goal ≤ size.descFactorial degree)

theorem belowUpper_iff (enough : order ≤ size) :
    belowUpper order size goal = true ↔ goal ≤ size.choose order := by
  let degree := min order (size - order)
  have same : size.choose degree = size.choose order := by
    unfold degree
    rcases min_choice order (size - order) with eq | eq
    · rw [eq]
    rw [eq, Nat.choose_symm enough]
  rw [← same]
  change (if goal.log2 < degree then true else
    decide (degree.factorial * goal ≤ size.descFactorial degree)) = true ↔ _
  split
  · have bound : goal < 2 ^ degree :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
    have half : 2 * degree ≤ size := by unfold degree; omega
    exact iff_of_true rfl (bound.le.trans (power_le_choose half))
  rw [decide_eq_true_eq, Nat.descFactorial_eq_factorial_mul_choose]
  exact ⟨fun le => Nat.le_of_mul_le_mul_left le (Nat.factorial_pos _), Nat.mul_le_mul_left _⟩

def accepts (order size goal : ℕ) : Bool :=
  decide (3 ≤ order ∧ order ≤ size ∧ order * (size - order) + 1 ≤ goal) &&
    belowUpper order size goal

theorem accepts_iff (unbounded : UnboundedExponent group) :
    accepts order size goal = true ↔ Admissible order size goal ∧ Attainable group order size goal := by
  rw [accepts, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨start, enough, low⟩, upper⟩
    have valid : Admissible order size goal := ⟨start, enough, low, (belowUpper_iff enough).mp upper⟩
    exact ⟨valid, promised unbounded valid⟩
  rintro ⟨⟨start, enough, low, upper⟩, _⟩
  exact ⟨⟨start, enough, low⟩, (belowUpper_iff enough).mpr upper⟩

end RestrictedSums.Decision
