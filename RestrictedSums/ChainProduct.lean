module

public import RestrictedSums.ChainSchedule
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Polynomial Finset

abbrev Factors := ℕ → ℕ[X]

structure Layout where
  order : ℕ
  core : ℕ[X]
  branches : Finset ℕ
  width : ℕ → ℕ

def Layout.free (layout : Layout) : Factors :=
  fun branch => (1 + X) ^ layout.width branch

def Layout.size (layout : Layout) : ℕ :=
  ∑ branch ∈ layout.branches, layout.width branch

def Layout.nominal (layout : Layout) (degree : ℕ) : ℕ :=
  (layout.core * X ^ degree * (1 + X) ^ (layout.size - 2 * degree)).coeff layout.order

def Layout.value (layout : Layout) (state : Factors) : ℕ :=
  (layout.core * ∏ branch ∈ layout.branches, state branch).coeff layout.order

structure Slot (layout : Layout) where
  branch : ℕ
  degree : ℕ
  digits : Finset ℕ
  rate : ℚ
  precise : Bool
  member : branch ∈ layout.branches
  fits : 2 * degree ≤ layout.width branch
  positive : 0 < layout.nominal degree
  nonneg : 0 ≤ rate

variable {layout : Layout}

def Slot.mark (slot : Slot layout) : ℕ[X] :=
  X ^ slot.degree * (1 + X) ^ (layout.width slot.branch - 2 * slot.degree)

def Slot.loss (slot : Slot layout) (digit : ℕ) : Factors :=
  fun branch => if branch = slot.branch then C digit * slot.mark else 0

def Slot.weight (slot : Slot layout) (state : Factors) : ℕ :=
  (layout.core * slot.mark * ∏ branch ∈ layout.branches.erase slot.branch,
    state branch).coeff layout.order

def Slot.cross (later earlier : Slot layout) (state : Factors) : ℕ :=
  if earlier.branch = later.branch then 0 else
    (layout.core * later.mark * earlier.mark *
      ∏ branch ∈ (layout.branches.erase later.branch).erase earlier.branch,
        state branch).coeff layout.order

theorem free_product (layout : Layout) (branches : Finset ℕ) :
    ∏ branch ∈ branches, layout.free branch =
      (1 + X) ^ ∑ branch ∈ branches, layout.width branch := by
  simp only [Layout.free, prod_pow_eq_pow_sum]

theorem free_value (layout : Layout) : layout.value layout.free = layout.nominal 0 := by
  simp [Layout.value, Layout.nominal, Layout.size, free_product]

theorem Slot.free_weight (slot : Slot layout) :
    slot.weight layout.free = layout.nominal slot.degree := by
  have size : layout.size = layout.width slot.branch +
      ∑ branch ∈ layout.branches.erase slot.branch, layout.width branch :=
    (add_sum_erase _ _ slot.member).symm
  have split : layout.size - 2 * slot.degree =
      layout.width slot.branch - 2 * slot.degree +
        ∑ branch ∈ layout.branches.erase slot.branch, layout.width branch := by
    have := slot.fits
    omega
  rw [weight, free_product, Layout.nominal, split, pow_add, mark]
  simp only [mul_assoc]

theorem Slot.free_cross (later earlier : Slot layout)
    (different : earlier.branch ≠ later.branch) :
    later.cross earlier layout.free = layout.nominal (later.degree + earlier.degree) := by
  have member := mem_erase.mpr ⟨different, earlier.member⟩
  have size : layout.size = layout.width later.branch + (layout.width earlier.branch +
      ∑ branch ∈ (layout.branches.erase later.branch).erase earlier.branch,
        layout.width branch) := by
    rw [add_sum_erase _ _ member, add_sum_erase _ _ later.member, Layout.size]
  have split : layout.size - 2 * (later.degree + earlier.degree) =
      layout.width later.branch - 2 * later.degree +
        (layout.width earlier.branch - 2 * earlier.degree +
          ∑ branch ∈ (layout.branches.erase later.branch).erase earlier.branch,
            layout.width branch) := by
    have first := earlier.fits
    have second := later.fits
    omega
  rw [cross, ite_eq_right different, free_product, Layout.nominal, split, pow_add, pow_add,
    pow_add, mark, mark]
  congr 1
  ac_rfl

theorem expand_product (branches : Finset ℕ) (state extra : Factors) :
    ∃ excess : ℕ[X], ∏ branch ∈ branches, (state + extra) branch =
      (∏ branch ∈ branches, state branch) + excess := by
  induction branches using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert branch rest fresh ih =>
    obtain ⟨excess, formula⟩ := ih
    refine ⟨state branch * excess +
      extra branch * ((∏ index ∈ rest, state index) + excess), ?_⟩
    rw [prod_insert fresh, prod_insert fresh, formula, Pi.add_apply, add_mul, mul_add, add_assoc]

theorem Slot.cross_le (later earlier : Slot layout) {state : Factors}
    (below : ∃ extra, layout.free = state + extra) :
    later.cross earlier state ≤ later.cross earlier layout.free := by
  unfold cross
  split
  · exact le_rfl
  · obtain ⟨extra, full⟩ := below
    obtain ⟨excess, formula⟩ := expand_product
      ((layout.branches.erase later.branch).erase earlier.branch) state extra
    rw [full, formula, mul_add, coeff_add]
    exact Nat.le_add_right _ _

theorem Slot.product_add (slot : Slot layout) (digit : ℕ) (state : Factors)
    (branches : Finset ℕ) (factor : ℕ[X]) (member : slot.branch ∈ branches) :
    (factor * ∏ branch ∈ branches, (state + slot.loss digit) branch).coeff layout.order =
      (factor * ∏ branch ∈ branches, state branch).coeff layout.order +
        digit * (factor * slot.mark *
          ∏ branch ∈ branches.erase slot.branch, state branch).coeff layout.order := by
  have rest : ∏ branch ∈ branches.erase slot.branch, (state + slot.loss digit) branch =
      ∏ branch ∈ branches.erase slot.branch, state branch := by
    exact prod_congr rfl fun branch inside => by
      simp [loss, (mem_erase.mp inside).1]
  rw [← mul_prod_erase _ _ member, rest, ← mul_prod_erase branches state member,
    Pi.add_apply, show slot.loss digit slot.branch = C digit * slot.mark by simp [loss],
    add_mul, mul_add, coeff_add, ← coeff_C_mul]
  congr 2
  ac_rfl

theorem Slot.value_add (slot : Slot layout) (digit : ℕ) (state : Factors) :
    layout.value (state + slot.loss digit) =
      layout.value state + digit * slot.weight state :=
  slot.product_add digit state layout.branches layout.core slot.member

theorem Slot.weight_add (later earlier : Slot layout) (digit : ℕ) (state : Factors) :
    later.weight (state + earlier.loss digit) =
      later.weight state + digit * later.cross earlier state := by
  unfold cross weight
  split
  · rename_i equal
    rw [Nat.mul_zero, Nat.add_zero]
    have same : ∏ branch ∈ layout.branches.erase later.branch, (state + earlier.loss digit) branch =
        ∏ branch ∈ layout.branches.erase later.branch, state branch := by
      exact prod_congr rfl fun branch inside => by
        simp [loss, equal, (mem_erase.mp inside).1]
    rw [same]
  · rename_i different
    exact earlier.product_add digit state (layout.branches.erase later.branch)
      (layout.core * later.mark) (mem_erase.mpr ⟨different, earlier.member⟩)

theorem Slot.own_weight (slot : Slot layout) (digit : ℕ) (state : Factors) :
    slot.weight (state + slot.loss digit) = slot.weight state := by
  simp [weight_add, cross]

abbrev History (layout : Layout) := List (Slot layout × ℕ)

def debits : History layout → Factors
  | [] => 0
  | (slot, digit) :: rest => slot.loss digit + debits rest

def damage : History layout → ℚ
  | [] => 0
  | (slot, digit) :: rest => damage rest + digit * slot.rate

def Slot.overlap (later : Slot layout) : History layout → ℕ
  | [] => 0
  | (earlier, digit) :: rest => digit * later.cross earlier layout.free + later.overlap rest

theorem Slot.weight_bounds (later : Slot layout) (history : History layout)
    {state : Factors} (full : layout.free = state + debits history) :
    later.weight state ≤ layout.nominal later.degree ∧
      layout.nominal later.degree ≤ later.weight state + later.overlap history := by
  induction history generalizing state with
  | nil =>
    rw [debits, add_zero] at full
    simp [← full, free_weight, overlap]
  | cons entry rest ih =>
    obtain ⟨earlier, digit⟩ := entry
    have below := later.cross_le earlier ⟨_, full⟩
    rw [debits, ← add_assoc] at full
    obtain ⟨upper, lower⟩ := ih full
    rw [weight_add] at upper lower
    rw [overlap]
    have := Nat.mul_le_mul_left digit below
    omega

def Slot.Safe (earlier later : Slot layout) : Prop :=
  (later.cross earlier layout.free : ℚ) ≤ earlier.rate * layout.nominal later.degree ∧
    (later.precise = true → later.cross earlier layout.free = 0)

theorem Slot.overlap_bounds (later : Slot layout) (history : History layout)
    (safe : ∀ entry ∈ history, entry.1.Safe later) :
    (later.overlap history : ℚ) ≤ damage history * layout.nominal later.degree ∧
      (later.precise = true → later.overlap history = 0) := by
  induction history with
  | nil => simp [overlap, damage]
  | cons entry rest ih =>
    obtain ⟨earlier, digit⟩ := entry
    obtain ⟨bound, precise⟩ : earlier.Safe later := safe _ List.mem_cons_self
    obtain ⟨remaining, zero⟩ := ih fun _ member => safe _ (List.mem_cons_of_mem _ member)
    rw [overlap, damage]
    constructor
    · rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, add_comm]
      exact add_le_add remaining (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
    · intro exactStep
      simp [precise exactStep, zero exactStep]

theorem Slot.weight_control (later : Slot layout) (history : History layout)
    {state : Factors} (full : layout.free = state + debits history)
    (safe : ∀ entry ∈ history, entry.1.Safe later) :
    (later.weight state : ℚ) ≤ layout.nominal later.degree ∧
      (1 - damage history) * layout.nominal later.degree ≤ (later.weight state : ℚ) ∧
      (later.precise = true → (later.weight state : ℚ) = layout.nominal later.degree) := by
  obtain ⟨upper, lower⟩ := later.weight_bounds history full
  obtain ⟨bound, zero⟩ := later.overlap_bounds history safe
  refine ⟨by exact_mod_cast upper, ?_, ?_⟩
  · have cast : (layout.nominal later.degree : ℚ) ≤
        (later.weight state : ℚ) + later.overlap history := by exact_mod_cast lower
    linarith
  · intro exactStep
    rw [zero exactStep, Nat.add_zero] at lower
    rw [Nat.le_antisymm upper lower]

theorem Layout.nominal_zero {degree : ℕ} (beyond : layout.order < degree) :
    layout.nominal degree = 0 := by
  rw [nominal, mul_right_comm, coeff_mul_X_pow', ite_eq_right (by omega)]

def Layout.Decay (layout : Layout) (start : ℕ) (ratio : ℚ) : Prop :=
  ∀ degree, start ≤ degree → degree < layout.order →
    (layout.nominal (degree + 1) : ℚ) ≤ ratio * layout.nominal degree

theorem Layout.Decay.iterate {start degree : ℕ} {ratio : ℚ}
    (decay : layout.Decay start ratio) (sign : 0 ≤ ratio)
    (first : start ≤ degree) (shift : ℕ) :
    (layout.nominal (degree + shift) : ℚ) ≤ ratio ^ shift * layout.nominal degree := by
  induction shift with
  | zero => simp
  | succ shift ih =>
    rw [pow_succ', mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih sign)
    by_cases within : degree + shift < layout.order
    · exact decay (degree + shift) (by omega) within
    · rw [Layout.nominal_zero (by omega), Nat.cast_zero]
      exact mul_nonneg sign (Nat.cast_nonneg _)

theorem Slot.safe_same (earlier later : Slot layout) (equal : earlier.branch = later.branch) :
    earlier.Safe later := by
  simp only [Safe, cross, ite_eq_left equal, Nat.cast_zero]
  exact ⟨mul_nonneg earlier.nonneg (Nat.cast_nonneg _), fun _ => trivial⟩

theorem Slot.safe_of_decay (earlier later : Slot layout) {start : ℕ} {ratio : ℚ}
    (decay : layout.Decay start ratio) (sign : 0 ≤ ratio)
    (initial : start ≤ earlier.degree) (next : start ≤ later.degree)
    (charged : start + earlier.degree ≤ layout.order → ratio ^ earlier.degree ≤ earlier.rate)
    (tail : later.precise = true → layout.order < later.degree + start) :
    earlier.Safe later := by
  by_cases equal : earlier.branch = later.branch
  · exact earlier.safe_same later equal
  rw [Safe, later.free_cross earlier equal]
  constructor
  · by_cases due : start + earlier.degree ≤ layout.order
    · exact (decay.iterate sign next earlier.degree).trans
        (mul_le_mul_of_nonneg_right (charged due) (Nat.cast_nonneg _))
    · rw [Layout.nominal_zero (by omega), Nat.cast_zero]
      exact mul_nonneg earlier.nonneg (Nat.cast_nonneg _)
  · intro precise
    have := tail precise
    exact Layout.nominal_zero (by omega)

end RestrictedSums.Chain
