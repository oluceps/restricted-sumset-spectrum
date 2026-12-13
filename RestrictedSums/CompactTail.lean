module

public import RestrictedSums.CompactInterval
public import RestrictedSums.UnitTail

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {base : Points} {order degree size count extra rank amount : ℕ} {loss : ℕ[X]}

def finalDigit (extra : ℕ) := if extra = 0 then 0 else if extra = 1 then 3 else extra + 5

def compactWeight (base : Points) (extra rank : ℕ) := paddedCard base (2 * rank + extra) rank

inductive Digits (weight : ℕ → ℕ) (last : ℕ) : ℕ → ℕ → Prop
  | final {amount : ℕ} (fits : amount ≤ last) : Digits weight last 0 amount
  | step {rank digit rest : ℕ} (small : digit ≤ 7) (tail : Digits weight last rank rest) :
      Digits weight last (rank + 1) (digit * weight (rank + 1) + rest)

theorem compact_final (large : 3 ≤ order) (total : size = 2 * order + extra)
    (stage : count + 5 = 2 * order) (ready : Ready compactCore size count loss)
    (fits : amount ≤ finalDigit extra) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      (sums order points).card + (series base * loss).coeff order + amount =
        paddedCard base size order := by
  let digit := min amount 7
  have build : Ready compactCore size (count + min extra 2) (loss + term size order digit) := by
    unfold finalDigit at fits
    split at fits
    · next zero =>
      rw [zero, show digit = 0 by unfold digit; omega]
      simpa [term] using ready
    split at fits
    · next one =>
      rw [one, show min 1 2 = 1 by decide]
      exact ready.step (by rw [compact_size]; omega) (by omega) (by omega) (by omega)
        (by rw [compact_size]; decide) (compact_four (by unfold digit; omega))
    rw [show min extra 2 = 2 by omega]
    exact compact_steps ready stage (by omega) (min_le_right ..)
  obtain ⟨_, chain, state, built⟩ := build
  have length := state.card
  rw [compact_size] at length
  obtain ⟨both, kept, number, product⟩ := series_union base chain
  have remaining : amount - digit < size - chain.card + 1 := by
    unfold finalDigit at fits
    unfold digit
    split_ifs at fits <;> omega
  obtain ⟨points, inside, countEq, result⟩ := unit_finish (order := order)
    (used := base.card + chain.card) (by omega) (by omega) _ both number _ remaining
  have equation := congrArg (fun poly : ℕ[X] => (series base * poly).coeff order) built.equation.2
  simp only [mul_add, ← mul_assoc (series base) (series chain), ← product, coeff_add,
    coeff_term, ite_eq_left le_rfl, Nat.sub_self, coeff_padded_zero, mul_one] at equation
  refine ⟨points, kept.trans inside, by omega, ?_⟩
  unfold paddedCard at result ⊢
  rw [equation, ← result]
  unfold digit
  omega

theorem compact_digits (total : size = 2 * order + extra) (atRank : degree + rank = order)
    (large : 3 ≤ degree) (stage : count + 5 = 2 * degree)
    (ready : Ready compactCore size count loss)
    (digits : Digits (compactWeight base extra) (finalDigit extra) rank amount) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      (sums order points).card + (series base * loss).coeff order + amount =
        paddedCard base size order := by
  induction digits generalizing count degree loss with
  | final fits =>
    rw [Nat.add_zero] at atRank
    subst degree
    exact compact_final large total stage ready fits
  | @step rank digit rest small _ ih =>
    have next := compact_steps ready stage (by omega) small
    obtain ⟨points, kept, number, result⟩ := ih (degree := degree + 1) (by omega) (by omega)
      (by omega) next
    rw [mul_add, coeff_add, coeff_term, ite_eq_left (by omega),
      show size - 2 * degree = 2 * (rank + 1) + extra by omega,
      show order - degree = rank + 1 by omega] at result
    refine ⟨points, kept, number, ?_⟩
    simpa only [Nat.add_assoc, compactWeight, paddedCard] using result

theorem compact_extension (large : 3 ≤ order)
    (digits : Digits (compactWeight base extra) (finalDigit extra) (order - 3) amount) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + (2 * order + extra) ∧
      (sums order points).card + amount = paddedCard base (2 * order + extra) order := by
  have start := (Ready.seed compact_independent (size := 2 * order + extra)
    (by rw [compact_size]; omega)).free (by rw [compact_size]; omega)
  obtain ⟨points, kept, count, result⟩ := compact_digits (degree := 3) rfl
    (by omega) le_rfl (by decide) start digits
  exact ⟨points, kept, count, by simpa using result⟩

def digitRoom (weight : ℕ → ℕ) (last : ℕ) : ℕ → ℕ
  | 0 => last
  | rank + 1 => 7 * weight (rank + 1) + digitRoom weight last rank

theorem digits_interval {weight : ℕ → ℕ} {last : ℕ}
    (first : weight 1 ≤ last + 1)
    (ratio : ∀ rank, weight (rank + 2) ≤ 8 * weight (rank + 1)) :
    weight (rank + 1) ≤ digitRoom weight last rank + 1 ∧
      ∀ amount ≤ digitRoom weight last rank, Digits weight last rank amount := by
  induction rank with
  | zero => exact ⟨first, fun _ fits => .final fits⟩
  | succ rank ih =>
    rw [digitRoom]
    refine ⟨by have := ratio rank; rw [Nat.add_assoc, show 1 + 1 = 2 by decide]; omega, ?_⟩
    intro amount fits
    obtain ⟨digit, rest, small, within, rfl⟩ := peel_digit ih.1 fits
    exact .step small (ih.2 rest within)

theorem compact_weight_ratio (nonneg : ∀ item ∈ base, 0 ≤ item)
    (small : base.card + extra ≤ 10) (rank : ℕ) :
    compactWeight base extra (rank + 2) ≤ 8 * compactWeight base extra (rank + 1) := by
  by_cases zero : rank = 0
  · subst rank
    let free := 4 + extra
    obtain ⟨points, _, count, result⟩ := free_finish 2 base.card free base rfl 0 (by decide)
    have high := card_sums_le_choose 2 points
    rw [count] at high
    have bound : (base.card + free).choose 2 ≤ 8 * (base.card + (2 + extra)) := by
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1 + 1)
      rw [Nat.choose_succ_right_eq, Nat.choose_one_right]
      unfold free
      rw [show base.card + (4 + extra) - 1 = base.card + extra + 3 by omega]
      nlinarith [Nat.mul_le_mul_left (base.card + extra) small]
    change paddedCard base free 2 ≤ 8 * paddedCard base (2 + extra) 1
    rw [← result, add_zero, paddedCard, coeff_padded_one]
    exact high.trans bound
  let degree := rank + 1
  let free := 2 * degree + extra
  have large : (3 : ℤ) ≤ (degree : ℤ) + 1 := by unfold degree; omega
  have enough : (degree : ℤ) ≤ (free : ℤ) + 1 - degree := by unfold free; omega
  have control : (base.card : ℤ) + free + 2 * ((degree : ℤ) + 1) ≤ 7 * ((degree : ℤ) + 1) := by
    unfold free
    omega
  have prev := previous_weight base nonneg free degree (by unfold free; omega)
  have cost : ((base.card : ℤ) + free + 2 * ((degree : ℤ) + 1)) * (free + 1 - (degree : ℤ)) +
      ((degree : ℤ) + 1) * degree ≤ ((degree : ℤ) + 1) * (free + 1 - (degree : ℤ)) * 8 := by
    linarith only [mul_le_mul_of_nonneg_right control (show (0 : ℤ) ≤ free + 1 - (degree : ℤ) by omega),
      mul_le_mul_of_nonneg_left enough (show (0 : ℤ) ≤ degree + 1 by omega)]
  have result : padded base (free + 2) (degree + 1) ≤ 8 * padded base free degree := by
    apply le_of_mul_le_mul_left _ (show 0 < ((degree : ℤ) + 1) * (free + 1 - (degree : ℤ))
      from mul_pos (by omega) (by omega))
    rw [← mul_assoc]
    exact prev.trans (mul_le_mul_of_nonneg_right cost (by rw [← padded_coeff]; omega))
  rw [← padded_coeff, ← padded_coeff] at result
  unfold compactWeight paddedCard
  rw [show 2 * (rank + 2) + extra = free + 2 by unfold free degree; omega]
  exact_mod_cast result

theorem compact_interval (nonneg : ∀ item ∈ base, 0 ≤ item) (few : base.card ≤ 4)
    (large : 3 ≤ order) (enough : 2 ≤ extra) (small : base.card + extra ≤ 10)
    (fits : amount ≤ digitRoom (compactWeight base extra) (finalDigit extra) (order - 3)) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + (2 * order + extra) ∧
      (sums order points).card + amount = paddedCard base (2 * order + extra) order := by
  have first : compactWeight base extra 1 ≤ finalDigit extra + 1 := by
    rw [compactWeight, paddedCard, coeff_padded_one, finalDigit]
    split_ifs <;> omega
  exact compact_extension large
    ((digits_interval first (compact_weight_ratio nonneg small)).2 amount fits)

end RestrictedSums.Chain
