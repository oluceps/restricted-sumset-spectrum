module

public import RestrictedSums.ChainReach
public import RestrictedSums.ChainWeights
import RestrictedSums.Bounds
import RestrictedSums.SeparatedUnion
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Polynomial Finset

def series (points : Finset ℤ) : ℕ[X] :=
  ∑ degree ∈ range (points.card + 1), monomial degree (sums degree points).card

@[simp] theorem coeff_series (points : Finset ℤ) (degree : ℕ) :
    (series points).coeff degree = (sums degree points).card := by
  rw [series, finsetSum_coeff]
  by_cases inside : degree ≤ points.card
  · rw [sum_eq_single_of_mem degree (mem_range.mpr (by omega)), coeff_monomial_same]
    · intro index _ different
      exact coeff_monomial_of_ne _ different.symm
  · rw [card_sums_of_lt (by omega)]
    exact sum_eq_zero fun index mem => by
      have : index < points.card + 1 := mem_range.mp mem
      rw [coeff_monomial_apply]
      split <;> omega

theorem padded_coeff (points : Finset ℤ) (free degree : ℕ) :
    (((series points * (1 + X) ^ free).coeff degree : ℕ) : ℤ) =
      padded points free degree := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [padded, profile, coeff_one_add_X_pow]

theorem series_union (left right : Finset ℤ) :
    ∃ points : Finset ℤ, left ⊆ points ∧ points.card = left.card + right.card ∧
      series points = series left * series right := by
  obtain ⟨scale, shift, _, kept, size, counts⟩ := exists_separatedUnion left right 0
  refine ⟨separatedUnion left right scale shift, kept, size, ?_⟩
  ext degree
  rw [coeff_series, counts, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_series]

theorem series_product (base : Finset ℤ) (branches : Finset ℕ) (width : ℕ → ℕ)
    (state : Factors) (models : ∀ branch ∈ branches, ∃ points : Finset ℤ,
      points.card = width branch ∧ series points = state branch) :
    ∃ points : Finset ℤ, base ⊆ points ∧
      points.card = base.card + ∑ branch ∈ branches, width branch ∧
      series points = series base * ∏ branch ∈ branches, state branch := by
  induction branches using Finset.induction_on with
  | empty => exact ⟨base, by simp⟩
  | @insert branch rest fresh ih =>
    obtain ⟨head, headSize, headSeries⟩ := models branch (mem_insert_self _ _)
    obtain ⟨tail, kept, tailSize, tailSeries⟩ := ih fun index member =>
      models index (mem_insert_of_mem member)
    obtain ⟨points, sub, size, result⟩ := series_union tail head
    refine ⟨points, kept.trans sub, ?_, ?_⟩
    · rw [size, tailSize, headSize, sum_insert fresh]
      ac_rfl
    · rw [result, headSeries, tailSeries, prod_insert fresh]
      ac_rfl

variable {layout : Layout}

theorem Layout.nominal_padded {base : Finset ℤ} (fixed : layout.core = series base)
    {degree : ℕ} (within : degree ≤ layout.order) :
    (layout.nominal degree : ℤ) =
      padded base (layout.size - 2 * degree) (layout.order - degree) := by
  rw [nominal, fixed, mul_right_comm, coeff_mul_X_pow', ite_eq_left within, padded_coeff]

theorem Layout.decay_of_size {base : Finset ℤ} (fixed : layout.core = series base)
    (enough : 2 * layout.order ≤ layout.size) (start : ℕ)
    {ratio : ℚ} (small : 2 * ratio ≤ 1)
    (bound : (layout.order : ℚ) ≤ ratio * layout.size) : layout.Decay start ratio := by
  intro degree _ within
  have select := next_weight base (layout.size - 2 * (degree + 1))
    (layout.order - (degree + 1))
  have count : layout.size - 2 * (degree + 1) + 2 = layout.size - 2 * degree := by omega
  have order : layout.order - (degree + 1) + 1 = layout.order - degree := by omega
  rw [count, order, ← Layout.nominal_padded fixed (show degree ≤ layout.order by omega),
    ← Layout.nominal_padded fixed (show degree + 1 ≤ layout.order by omega)] at select
  have selectionBound : ((layout.size - 2 * degree : ℕ) : ℚ) * layout.nominal (degree + 1) ≤
      ((layout.order - degree : ℕ) : ℚ) * layout.nominal degree := by
    rw [← count, ← order]
    exact_mod_cast select
  have scaled : ((layout.order - degree : ℕ) : ℚ) ≤
      ((layout.size - 2 * degree : ℕ) : ℚ) * ratio := by
    rw [Nat.cast_sub within.le, Nat.cast_sub (show 2 * degree ≤ layout.size by omega),
      Nat.cast_mul, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℚ) degree)]
  have positive : (0 : ℚ) < (layout.size - 2 * degree : ℕ) := by
    exact_mod_cast (show 0 < layout.size - 2 * degree by omega)
  apply le_of_mul_le_mul_left _ positive
  rw [← mul_assoc]
  exact selectionBound.trans (mul_le_mul_of_nonneg_right scaled (Nat.cast_nonneg _))

theorem safe_schedule {slots : List (Slot layout)} {start : ℕ} {ratio : ℚ}
    (decay : layout.Decay start ratio) (nonneg : 0 ≤ ratio)
    (charges : ∀ slot ∈ slots, start ≤ slot.degree ∧
      (start + slot.degree ≤ layout.order → ratio ^ slot.degree ≤ slot.rate) ∧
      (slot.precise = true → layout.order < slot.degree + start)) :
    slots.Pairwise Slot.Safe := by
  induction slots with
  | nil => exact .nil
  | cons slot rest ih =>
    have head := charges slot List.mem_cons_self
    have tail := fun next (mem : next ∈ rest) => charges next (List.mem_cons_of_mem _ mem)
    exact .cons (fun next mem => slot.safe_of_decay next decay nonneg head.1 (tail next mem).1
      head.2.1 (tail next mem).2.2) (ih tail)

def LocalSeries (slots : List (Slot layout)) : Prop :=
  ∀ history, Selected slots history → ∀ branch ∈ layout.branches,
    ∃ points : Finset ℤ, points.card = layout.width branch ∧
      layout.free branch = series points + debits history branch

theorem debits_outside (history : History layout) {branch : ℕ}
    (outside : branch ∉ layout.branches) : debits history branch = 0 := by
  induction history with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨slot, digit⟩ := entry
    have different : branch ≠ slot.branch := fun equal => outside (equal ▸ slot.member)
    simp [debits, Slot.loss, different, ih]

theorem LocalSeries.saturate {slots : List (Slot layout)} (models : LocalSeries slots)
    (nonempty : ∀ slot ∈ slots, slot.digits.Nonempty) :
    ∃ floor : Factors, layout.free = floor + reserve slots := by
  obtain ⟨history, picked, top⟩ := select_maxima slots nonempty
  have witness (branch : ℕ) : ∃ poly : ℕ[X],
      layout.free branch = poly + debits history branch := by
    by_cases inside : branch ∈ layout.branches
    · obtain ⟨points, _, equation⟩ := models history picked branch inside
      exact ⟨series points, equation⟩
    · exact ⟨layout.free branch, by rw [debits_outside history inside, add_zero]⟩
  refine ⟨fun branch => (witness branch).choose, ?_⟩
  rw [← top]
  exact funext fun branch => (witness branch).choose_spec

theorem Reachable.integer_set {slots : List (Slot layout)} {amount : ℕ}
    (reach : Reachable slots amount) (models : LocalSeries slots)
    {base : Finset ℤ} (fixed : layout.core = series base) :
    ∃ points : Finset ℤ, base ⊆ points ∧ points.card = base.card + layout.size ∧
      (sums layout.order points).card + amount = layout.nominal 0 := by
  obtain ⟨history, state, selected, full, result⟩ := reach
  have parts : ∀ branch ∈ layout.branches, ∃ points : Finset ℤ,
      points.card = layout.width branch ∧ series points = state branch := by
    intro branch inside
    obtain ⟨points, count, formula⟩ := models history selected branch inside
    refine ⟨points, count, ?_⟩
    have equal : series points + debits history branch = state branch + debits history branch :=
      formula.symm.trans (congrFun full branch)
    ext degree
    have same := congrArg (fun poly : ℕ[X] => poly.coeff degree) equal
    simp only [coeff_add, add_left_inj] at same
    exact same
  obtain ⟨points, kept, size, product⟩ := series_product base _ _ state parts
  refine ⟨points, kept, size, ?_⟩
  rw [← coeff_series, product, ← fixed]
  exact result.symm

theorem integer_set_of_plan {slots : List (Slot layout)} (models : LocalSeries slots)
    {base : Finset ℤ} (fixed : layout.core = series base)
    (safe : slots.Pairwise Slot.Safe) {alpha room risk : ℚ}
    (plan : Plan alpha (slots.map Slot.nominalMove) room 0 risk)
    (positive : 0 < alpha) (budget : alpha ^ 2 + 2 * risk ≤ 1)
    {amount : ℕ} (fits : (amount : ℚ) < room) :
    ∃ points : Finset ℤ, base ⊆ points ∧ points.card = base.card + layout.size ∧
      (sums layout.order points).card + amount = layout.nominal 0 := by
  have nonempty : ∀ slot ∈ slots, slot.digits.Nonempty :=
    fun slot mem => plan.digits_nonempty _ (List.mem_map.mpr ⟨slot, mem, rfl⟩)
  obtain ⟨floor, saturated⟩ := models.saturate nonempty
  have actual := plan.reweight rfl (fun _ => floor)
  exact (reachable_of_plan saturated safe actual positive budget fits).integer_set models fixed

end RestrictedSums.Chain
