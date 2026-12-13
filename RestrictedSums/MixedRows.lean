module

public import RestrictedSums.MixedGrid
public import RestrictedSums.MixedBudget

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Mixed

open Finset Polynomial

variable {layout : Layout} {core base : Points} {degree branch order heads tails extra excess : ℕ}
  {digit : ℕ} {loss : ℕ[X]}

def Head (degree : ℕ) (loss : ℕ[X]) : Prop :=
  if degree ≤ 3 then loss = 0 else if degree = 4 then
    ∃ third ≤ 13, loss = term 11 3 third
  else ∃ points : Points, points.card = 11 ∧ (1 + X) ^ 11 = series points + loss

theorem head_next (start : 3 ≤ degree) (early : degree < 5)
    (prior : Head degree loss) (bound : digit ≤ 13) :
    Head (degree + 1) (loss + term 11 degree digit) := by
  rcases (show degree = 3 ∨ degree = 4 by omega) with rfl | rfl
  · have zero : loss = 0 := prior
    exact ⟨digit, bound, by rw [zero, zero_add]⟩
  obtain ⟨third, small, rfl⟩ : ∃ third ≤ 13, loss = term 11 3 third := prior
  exact starter.realize small bound

def active (heads tails degree : ℕ) :=
  if degree < 5 then range heads else Ico heads (heads + tails)

theorem card_active (heads tails degree : ℕ) :
    (active heads tails degree).card = if degree < 5 then heads else tails := by
  unfold active
  split <;> simp

structure Arrangement (layout : Layout) (heads tails : ℕ) : Prop where
  all : layout.branches = range (heads + tails)
  short : ∀ branch, branch < heads → layout.width branch = 11
  long : ∀ branch, heads ≤ branch → 2 * layout.order + 8 ≤ layout.width branch

theorem arrange (base : Points) (many : 0 < tails)
    (room : positions order heads tails ≤ 2 * order + extra) :
    ∃ layout : Layout, layout.core = series base ∧ layout.order = order ∧
      layout.size = 2 * order + extra ∧ Arrangement layout heads tails := by
  let unused := 2 * order + extra - positions order heads tails
  let width := fun branch : ℕ =>
    if branch < heads then 11 else 2 * order + 8 + if branch = heads then unused else 0
  refine ⟨⟨order, series base, range (heads + tails), width⟩, rfl, rfl, ?_,
    rfl, fun _ lt => ite_eq_left lt, ?_⟩
  · change ∑ branch ∈ range (heads + tails), width branch = _
    have initial : ∑ branch ∈ range heads, width branch = heads * 11 := by
      rw [sum_const_nat (m := 11) (fun _ mem => ite_eq_left (mem_range.mp mem)), card_range]
    have rest (index : ℕ) : width (heads + index) =
        2 * order + 8 + if index = 0 then unused else 0 := by
      simp [width]
    rw [sum_range_add, initial]
    simp only [rest, sum_add_distrib, sum_const, card_range, smul_eq_mul,
      sum_ite_eq', mem_range, ite_eq_left many]
    rw [mul_comm heads, mul_comm tails, ← add_assoc]
    rw [mul_comm tails 8, ← add_mul]
    exact Nat.add_sub_of_le room
  intro current le
  change 2 * order + 8 ≤ width current
  unfold width
  rw [ite_eq_right (by omega)]
  exact Nat.le_add_right ..

def state (layout : Layout) (core : Points) (heads degree branch : ℕ) :=
  if branch < heads then Head degree
  else Tail core layout.order (layout.width branch) (max 5 degree)

theorem advance (good : Supply core) (placed : Arrangement layout heads tails)
    (start : 3 ≤ degree) (le : degree ≤ layout.order)
    (member : branch ∈ active heads tails degree)
    (prior : state layout core heads degree branch loss) (bound : digit ≤ digits layout.order degree) :
    state layout core heads (degree + 1) branch (loss + term (layout.width branch) degree digit) := by
  unfold active at member
  split at member
  · next early =>
      have short := mem_range.mp member
      simp only [state, ite_eq_left short, placed.short _ short] at prior ⊢
      rw [digits, ite_eq_left early] at bound
      exact head_next start early prior bound
  next late =>
    have long := (mem_Ico.mp member).1
    simp only [state, ite_eq_right (show ¬branch < heads by omega),
      max_eq_right (show 5 ≤ degree by omega), max_eq_right (show 5 ≤ degree + 1 by omega)]
      at prior ⊢
    exact tail_next good (placed.long _ long) (by omega) le prior bound

theorem idle (placed : Arrangement layout heads tails) (member : branch ∈ layout.branches)
    (skipped : branch ∉ active heads tails degree)
    (prior : state layout core heads degree branch loss) :
    state layout core heads (degree + 1) branch loss := by
  rw [placed.all, mem_range] at member
  unfold state at prior ⊢
  unfold active at skipped
  split at skipped
  · rw [mem_range] at skipped
    simp only [ite_eq_right skipped, max_eq_left (show degree ≤ 5 by omega),
      max_eq_left (show degree + 1 ≤ 5 by omega)] at prior ⊢
    exact prior
  next late =>
    rw [mem_Ico] at skipped
    simp only [ite_eq_left (show branch < heads by omega), Head,
      ite_eq_right (show ¬degree ≤ 3 by omega), ite_eq_right (show degree ≠ 4 by omega),
      ite_eq_right (show ¬degree + 1 ≤ 3 by omega), ite_eq_right (show degree + 1 ≠ 4 by omega)]
      at prior ⊢
    exact prior

theorem finish (placed : Arrangement layout heads tails) (large : 7 ≤ layout.order)
    (prior : state layout core heads (layout.order + 1) branch loss) :
    ∃ points : Points, points.card = layout.width branch ∧ layout.free branch = series points + loss := by
  unfold state at prior
  split at prior
  · next short =>
      rw [Layout.free, placed.short _ short]
      simpa only [Head, ite_eq_right (show ¬layout.order + 1 ≤ 3 by omega),
        ite_eq_right (show layout.order + 1 ≠ 4 by omega)] using prior
  obtain ⟨_, ⟨_, _, _, built⟩, _⟩ := prior
  exact built.finish

def rows (good : Supply core) (placed : Arrangement layout heads tails)
    (fixed : layout.core = series base) (large : 7 ≤ layout.order)
    (slots : layout.size = 2 * layout.order + extra)
    (few : base.card ≤ extra) (size : base.card + extra = excess)
    (passed : check layout.order excess heads tails = true)
    (positive : ∀ degree, degree ≤ layout.order → 0 < layout.nominal degree) : Rows layout where
  start := 3
  denom := scale
  pay := scale - risk layout.order excess (total layout.order heads tails)
  digits := digits layout.order
  active := active heads tails
  factor := 1
  charge := total layout.order heads tails
  state := state layout core heads
  first := by decide
  within := by omega
  seed := by
    intro current _
    unfold state
    split
    · exact rfl
    · exact tail_start good (placed.long _ (by omega)) (by omega)
  finish := fun _ _ _ => finish placed large
  sub := by
    intro index current member
    rw [placed.all, mem_range]
    unfold active at member
    split at member
    · have := mem_range.mp member
      omega
    exact (mem_Ico.mp member).2
  idle := fun _ _ _ _ member skipped _ => idle placed member skipped
  advance := fun _ start le _ member _ _ => advance good placed start le member
  space := by
    intro index _ le current member
    unfold active at member
    split at member
    · rw [placed.short _ (mem_range.mp member)]
      omega
    exact le_trans (by omega) (placed.long _ (mem_Ico.mp member).1)
  cost := by
    intro index _ _ current _
    rw [one_mul, total, ← card_active]
    exact Nat.mul_le_mul_right _ card_erase_le
  positive := fun _ _ le => positive _ le
  capacity := by
    intro index start le
    rw [card_active, Binary.nominal fixed slots le, Binary.nominal fixed slots
      (show index - 1 ≤ layout.order by omega),
      show layout.order - (index - 1) = layout.order - index + 1 by omega]
    exact capacity passed few size start le

end RestrictedSums.Chain.Mixed
