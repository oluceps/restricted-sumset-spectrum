module

public import RestrictedSums.BridgeDigits

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Bridge

open Finset Polynomial

variable {size count degree order rank extra amount : ℕ} {loss : ℕ[X]} {base : Points}

def room (base : Points) (extra : ℕ) : ℕ → ℕ
  | 0 => 18 * (base.card + (2 + extra)) + extra + 1
  | rank + 1 => 17 * compactWeight base extra (rank + 2) + room base extra rank

theorem space (nonneg : ∀ item ∈ base, 0 ≤ item) (few : base.card ≤ 13)
    (small : base.card + extra ≤ 32) (rank : ℕ) :
    compactWeight base extra (rank + 2) ≤ room base extra rank + 1 := by
  induction rank with
  | zero =>
    obtain ⟨points, _, count, result⟩ := free_finish 2 base.card (4 + extra) base rfl 0 (by decide)
    have high := card_sums_le_choose 2 points
    rw [count] at high
    change paddedCard base (4 + extra) 2 ≤ _
    rw [← result, add_zero, room]
    apply high.trans
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1 + 1)
    rw [Nat.choose_succ_right_eq, Nat.choose_one_right,
      show base.card + (4 + extra) - 1 = base.card + extra + 3 by omega]
    nlinarith [Nat.mul_le_mul_left (base.card + extra) small]
  | succ rank ih =>
    have ratio : compactWeight base extra (rank + 2 + 1) ≤
        18 * compactWeight base extra (rank + 2) :=
      compact_ratio_bound nonneg (by omega)
    rw [room, show rank + 1 + 2 = rank + 2 + 1 by omega]
    omega

theorem two_steps (few : base.card ≤ 13) (enough : 5 ≤ extra)
    (total : size = 2 * order + extra) (atRank : degree + 1 = order)
    (large : 4 ≤ degree) (stage : count + 6 = 2 * degree)
    (ready : Ready core size count loss) (fits : amount ≤ room base extra 0) :
    ∃ first last units used,
      Ready core size used (loss + term size degree first + term size order last) ∧
      2 * order ≤ 8 + used ∧ 8 + used + units ≤ size ∧
      amount = first * (base.card + (2 + extra)) + last + units := by
  let weight := base.card + (2 + extra)
  by_cases ordinary : amount < 18 * weight
  · obtain ⟨first, rest, bound, limit, rfl⟩ := peel_digit (weight := weight) (limit := 17)
      (room := extra + 16) (amount := amount) (by unfold weight; omega) (by unfold weight at *; omega)
    have next := pair ready large stage (by omega) bound
    have final := triple next (degree := order) (by omega) (by omega) (by omega)
      (show min rest 21 ≤ 21 from min_le_right ..)
    exact ⟨first, min rest 21, rest - 21, _, final, by omega, by omega,
      by unfold weight; omega⟩
  rw [room] at fits
  let rest := amount - 18 * weight
  have bound : rest ≤ extra + 1 := by unfold rest weight; omega
  have next := triple ready large stage (by omega) (by decide : 18 ≤ 21)
  have final := next.step (degree := order) (by rw [core_size]; omega) (by omega) (by omega)
    (by omega) (by rw [core_size]; decide) (four (show min rest 5 ≤ 5 from min_le_right ..))
  exact ⟨18, min rest 5, rest - 5, _, final, by omega, by omega,
    by unfold rest weight at *; omega⟩

theorem two_final (few : base.card ≤ 13) (enough : 5 ≤ extra)
    (total : size = 2 * order + extra) (atRank : degree + 1 = order)
    (large : 4 ≤ degree) (stage : count + 6 = 2 * degree)
    (ready : Ready core size count loss) (fits : amount ≤ room base extra 0) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      (sums order points).card + (series base * loss).coeff order + amount =
        paddedCard base size order := by
  obtain ⟨first, last, units, used, ⟨_, chain, state, built⟩, many, bound, amountEq⟩ :=
    two_steps few enough total atRank large stage ready fits
  have length := state.card
  rw [core_size] at length
  obtain ⟨both, kept, number, product⟩ := series_union base chain
  obtain ⟨points, inside, countEq, result⟩ := unit_finish (order := order)
    (used := base.card + chain.card) (free := size - chain.card) (by omega) (by omega)
    both number units (by omega)
  have equation := congrArg (fun poly : ℕ[X] => (series base * poly).coeff order) built.equation.2
  simp only [mul_add, ← mul_assoc (series base) (series chain), ← product, coeff_add,
    coeff_term, ite_eq_left le_rfl, ite_eq_left (show degree ≤ order by omega),
    Nat.sub_self, coeff_padded_zero, mul_one, show order - degree = 1 by omega,
    show size - 2 * degree = 2 + extra by omega, coeff_padded_one] at equation
  refine ⟨points, kept.trans inside, by omega, ?_⟩
  unfold paddedCard at result ⊢
  rw [equation, ← result]
  simp only [mul_add] at amountEq
  omega

theorem tail (nonneg : ∀ item ∈ base, 0 ≤ item) (few : base.card ≤ 13)
    (enough : 5 ≤ extra) (small : base.card + extra ≤ 32) (total : size = 2 * order + extra)
    (atRank : degree + rank + 1 = order) (large : 4 ≤ degree) (stage : count + 6 = 2 * degree)
    (ready : Ready core size count loss) (fits : amount ≤ room base extra rank) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      (sums order points).card + (series base * loss).coeff order + amount =
        paddedCard base size order := by
  induction rank generalizing count degree loss amount with
  | zero => exact two_final few enough total atRank large stage ready fits
  | succ rank ih =>
    rw [room] at fits
    obtain ⟨digit, rest, bound, within, rfl⟩ := peel_digit (space nonneg few small rank) fits
    have next := pair ready large stage (by omega) bound
    obtain ⟨points, kept, number, result⟩ := ih (degree := degree + 1) (by omega) (by omega)
      (by omega) next within
    rw [mul_add, coeff_add, coeff_term, ite_eq_left (by omega),
      show size - 2 * degree = 2 * (rank + 2) + extra by omega,
      show order - degree = rank + 2 by omega] at result
    exact ⟨points, kept, number, by simpa only [Nat.add_assoc, compactWeight, paddedCard] using result⟩

theorem last_weights (base : Points) (enough : 7 ≤ extra) (rank : ℕ) :
    17 * compactWeight base extra (rank + 1) + 17 * compactWeight base extra rank ≤
      room base extra rank := by
  induction rank with
  | zero =>
    rw [compactWeight, compactWeight, paddedCard, paddedCard, coeff_padded_one, coeff_padded_zero,
      room, show 2 * (0 + 1) = 2 by decide]
    omega
  | succ rank ih =>
    rw [room, show rank + 1 + 1 = rank + 2 by omega]
    omega

theorem interval (nonneg : ∀ item ∈ base, 0 ≤ item) (few : base.card ≤ 13)
    (enough : 7 ≤ extra) (small : base.card + extra ≤ 32) (large : 5 ≤ order)
    (fits : amount ≤ 5 * compactWeight base extra (order - 3) +
      17 * compactWeight base extra (order - 4) + 17 * compactWeight base extra (order - 5)) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + (2 * order + extra) ∧
      (sums order points).card + amount = paddedCard base (2 * order + extra) order := by
  have last := last_weights base enough (order - 5)
  rw [show order - 5 + 1 = order - 4 by omega] at last
  have gap := space nonneg few small (order - 5)
  rw [show order - 5 + 2 = order - 3 by omega] at gap
  obtain ⟨digit, rest, bound, within, rfl⟩ :=
    peel_digit (amount := amount) (limit := 5) gap (by omega)
  have start := (Ready.seed unique (size := 2 * order + extra)
    (by rw [core_size]; omega)).free (by rw [core_size]; omega)
  have ready := start.step (degree := 3) (by rw [core_size]; omega) (by decide)
    (by decide) (by decide) (by rw [core_size]; decide) (four bound)
  obtain ⟨points, kept, number, result⟩ := tail (order := order) nonneg few (by omega) small rfl
    (degree := 4) (rank := order - 5) (by omega) le_rfl (by decide) ready within
  rw [zero_add, coeff_term, ite_eq_left (by omega),
    show 2 * order + extra - 2 * 3 = 2 * (order - 3) + extra by omega] at result
  exact ⟨points, kept, number, by simpa only [Nat.add_assoc, compactWeight, paddedCard] using result⟩

end RestrictedSums.Chain.Bridge
