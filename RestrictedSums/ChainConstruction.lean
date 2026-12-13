module

public import RestrictedSums.ChainOuter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {old core : Points} {point : ℤ}

theorem extreme_of_gap (inside : core ⊆ old)
    (large : ∀ value ∈ old \ core, 2 * mass core < |value|)
    (near : mass (old \ core) ≤ |point| + mass core) : Extreme old core point := by
  have split : mass (old \ core) + mass core = mass old := sum_sdiff inside
  intro value outer
  have := large value outer
  omega

theorem Independent.series_eq (independent : Independent core) :
    series core = (1 + X) ^ core.card := by
  ext degree
  rw [coeff_series, coeff_one_add_X_pow, Nat.cast_id, sums, card_image_of_injOn,
    card_powersetCard]
  intro first firstMem second secondMem equal
  exact independent (mem_powersetCard.mp firstMem).1 (mem_powersetCard.mp secondMem).1 equal

theorem free_insertion (far : mass old < |point|) :
    point ∉ old ∧ series (insert point old) = series old * (1 + X) := by
  have fresh : point ∉ old := by
    intro member
    have bound : |point| ≤ mass old :=
      single_le_sum (f := fun item : ℤ => |item|) (fun _ _ => abs_nonneg _) member
    exact far.not_ge bound
  have impossible {left right : Points} (matched : Match old point left right) : False := by
    have bound : |point| ≤ mass old := by
      rw [← matched.contribution_sum]
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun item _ => abs_contribution left right item)
    exact far.not_ge bound
  have empty : reduced old point = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ mem => impossible (mem_reduced.mp mem).1
  have unique : UniqueMatches old point := fun matched => (impossible matched).elim
  have uniform : Uniform old point 0 := by simp [Uniform, empty]
  exact ⟨fresh, by simpa [empty] using uniform.insertion unique fresh⟩

def term (size degree digit : ℕ) : ℕ[X] :=
  C digit * X ^ degree * (1 + X) ^ (size - 2 * degree)

inductive Built (size : ℕ) : Points → ℕ[X] → Prop
  | seed {core : Points} (independent : Independent core) (fits : core.card ≤ size) :
      Built size core 0
  | free {old : Points} {point : ℤ} {loss : ℕ[X]}
      (previous : Built size old loss) (space : old.card < size) (far : mass old < |point|) :
      Built size (insert point old) loss
  | active {view : Exterior} {loss : ℕ[X]} {width order : ℕ}
      (previous : Built size view.old loss) (space : view.old.card < size)
      (independent : Independent view.core) (positive : 0 < order)
      (support : ∀ pair ∈ view.patterns, pair.1.card + pair.2.card = width)
      (balance : view.first.card + view.second.card + width = 2 * order + 1)
      (fits : 2 * order + 1 ≤ view.old.card) :
      Built size (insert view.point view.old)
        (loss + term size (order + 1) view.patterns.card)

variable {size : ℕ} {loss : ℕ[X]}

theorem Built.equation (build : Built size old loss) :
    old.card ≤ size ∧ (1 + X) ^ size = series old * (1 + X) ^ (size - old.card) + loss := by
  induction build with
  | seed independent fits =>
    refine ⟨fits, ?_⟩
    rw [independent.series_eq, add_zero, ← pow_add, Nat.add_sub_of_le fits]
  | @free old point loss _ space far ih =>
    obtain ⟨fresh, formula⟩ := free_insertion far
    rw [card_insert_of_notMem fresh, formula, mul_assoc, ← pow_succ']
    rw [show size - (old.card + 1) + 1 = size - old.card by omega]
    exact ⟨space, ih.2⟩
  | @active view loss width order _ space independent positive support balance fits ih =>
    obtain ⟨fresh, formula⟩ := view.insertion independent positive support balance
    let remaining := size - (view.old.card + 1)
    have left : size - view.old.card = remaining + 1 := by unfold remaining; omega
    have right : size - 2 * (order + 1) =
        view.old.card - (2 * order + 1) + remaining := by unfold remaining; omega
    rw [card_insert_of_notMem fresh]
    refine ⟨space, ?_⟩
    rw [ih.2, left, pow_succ', ← mul_assoc, ← formula, add_mul, term, right,
      pow_add (1 + X : ℕ[X]) _ remaining]
    unfold remaining
    ac_rfl

theorem Built.finish (build : Built size old loss) :
    ∃ points : Points, points.card = size ∧ (1 + X) ^ size = series points + loss := by
  suffices extend : ∀ count : ℕ, ∀ current : Points, Built size current loss →
      current.card + count = size →
      ∃ points : Points, points.card = size ∧ (1 + X) ^ size = series points + loss by
    exact extend (size - old.card) old build (Nat.add_sub_of_le build.equation.1)
  intro count
  induction count with
  | zero =>
    intro current built full
    rw [Nat.add_zero] at full
    exact ⟨current, full, by simpa [full] using built.equation.2⟩
  | succ count ih =>
    intro current built full
    have far : mass current < |mass current + 1| := by
      exact lt_of_lt_of_le (by omega : mass current < mass current + 1) (le_abs_self _)
    exact ih _ (built.free (by omega) far) (by rw [card_insert_of_notMem (free_insertion far).1]; omega)

variable {layout : Layout} {slots : List (Slot layout)}

def Constructible (slots : List (Slot layout)) : Prop :=
  ∀ history, Selected slots history → ∀ branch ∈ layout.branches,
    ∃ points, Built (layout.width branch) points (debits history branch)

theorem Constructible.localSeries (build : Constructible slots) : LocalSeries slots := by
  intro history selected branch member
  obtain ⟨points, built⟩ := build history selected branch member
  exact built.finish

theorem integer_set_of_construction (build : Constructible slots)
    {base : Points} (fixed : layout.core = series base)
    (enough : 2 * layout.order ≤ layout.size) {start : ℕ} {ratio : ℚ}
    (nonneg : 0 ≤ ratio) (small : 2 * ratio ≤ 1)
    (bound : (layout.order : ℚ) ≤ ratio * layout.size)
    (charges : ∀ slot ∈ slots, start ≤ slot.degree ∧
      (start + slot.degree ≤ layout.order → ratio ^ slot.degree ≤ slot.rate) ∧
      (slot.precise = true → layout.order < slot.degree + start))
    {alpha room risk : ℚ} (plan : Plan alpha (slots.map Slot.nominalMove) room 0 risk)
    (positive : 0 < alpha) (budget : alpha ^ 2 + 2 * risk ≤ 1)
    {amount : ℕ} (fits : (amount : ℚ) < room) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + layout.size ∧
      (sums layout.order points).card + amount = layout.nominal 0 := by
  have decay := Layout.decay_of_size fixed enough start small bound
  exact integer_set_of_plan build.localSeries fixed (safe_schedule decay nonneg charges)
    plan positive budget fits

end RestrictedSums.Chain
