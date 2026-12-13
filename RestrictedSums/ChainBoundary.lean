module

public import RestrictedSums.ChainEncoding
import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

def Fits (length degree : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | count, width :: rest =>
      count + width + 1 = 2 * degree ∧ width ≤ length ∧ Fits length degree (count + 1) rest

variable {size count degree digit high low amount : ℕ} {loss : ℕ[X]} {steps : List ℕ}

theorem term_add (size degree first second : ℕ) :
    term size degree (first + second) = term size degree first + term size degree second := by
  simp only [term, map_add, add_mul]

theorem DigitSum.build (digits : DigitSum steps digit)
    (ready : Ready boundaryCore size count loss) (started : 0 < count)
    (order : 2 ≤ degree) (schedule : Fits 12 degree count steps)
    (space : 12 + (count + steps.length) ≤ size) :
    Ready boundaryCore size (count + steps.length) (loss + term size degree digit) := by
  induction digits generalizing count loss with
  | zero => simpa [term] using ready
  | @add width first total rest head tail ih =>
    obtain ⟨position, fits, next⟩ := schedule
    rw [List.length_cons] at space ⊢
    have active := ready.step (by rw [boundary_size]; omega) started order position
      (by rwa [boundary_size]) head.available
    rw [term_add, ← add_assoc loss,
      show count + (rest.length + 1) = count + 1 + rest.length by omega]
    exact ih active (by omega) next (by omega)

theorem boundary_build (fifthDigits : DigitSum [8, 7, 6] high)
    (sixthDigits : DigitSum [7, 6, 5, 4] low) (enough : 20 ≤ size) :
    Ready boundaryCore size 8 (term size 5 high + term size 6 low) := by
  have start := (Ready.seed boundary_independent
    (size := size) (by rw [boundary_size]; omega)).free (by rw [boundary_size]; omega)
  have first := fifthDigits.build start (degree := 5) (by decide) (by decide)
    (by simp [Fits]) (by simp; omega)
  rw [zero_add (term size 5 high)] at first
  exact sixthDigits.build first (degree := 6) (by decide) (by decide)
    (by simp [Fits]) (by simpa using enough)

theorem boundary_chain (first : high ≤ 59) (second : low ≤ 44) (enough : 20 ≤ size) :
    ∃ points : Points, points.card = size ∧ (1 + X) ^ size =
      series points + (term size 5 high + term size 6 low) := by
  have fifthDigits : DigitSum [8, 7, 6] high :=
    possible_sound (List.all_eq_true.mp fifth_checked high (List.mem_range.mpr (by omega)))
  have sixthDigits : DigitSum [7, 6, 5, 4] low :=
    possible_sound (List.all_eq_true.mp sixth_checked low (List.mem_range.mpr (by omega)))
  obtain ⟨_, _, _, built⟩ := boundary_build fifthDigits sixthDigits enough
  exact built.finish

theorem coeff_term (base : Points) (size degree digit order : ℕ) :
    (series base * term size degree digit).coeff order =
      if degree ≤ order then
        digit * (series base * (1 + X) ^ (size - 2 * degree)).coeff (order - degree)
      else 0 := by
  rw [show series base * term size degree digit =
      C digit * (series base * (1 + X) ^ (size - 2 * degree)) * X ^ degree by
        unfold term; ac_rfl, coeff_mul_X_pow', coeff_C_mul]

theorem coeff_padded_zero (base : Points) (free : ℕ) :
    (series base * (1 + X) ^ free).coeff 0 = 1 := by
  simp [coeff_one_add_X_pow, card_sums_zero]

theorem coeff_padded_one (base : Points) (free : ℕ) :
    (series base * (1 + X) ^ free).coeff 1 = base.card + free := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, coeff_one_add_X_pow, card_sums_zero, sums_one, Nat.add_comm]

theorem boundary_extension (base : Points) (enough : 20 ≤ size)
    (first : high ≤ 59) (second : low ≤ 44) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      (∀ order < 5, (sums order points).card = (series base * (1 + X) ^ size).coeff order) ∧
      (sums 5 points).card + high = (series base * (1 + X) ^ size).coeff 5 ∧
      (sums 6 points).card + (high * (base.card + size - 10) + low) =
        (series base * (1 + X) ^ size).coeff 6 := by
  obtain ⟨chain, length, equation⟩ := boundary_chain first second enough
  obtain ⟨points, kept, count, product⟩ := series_union base chain
  have coeff (order : ℕ) := congrArg (fun poly : ℕ[X] => poly.coeff order)
    (congrArg (series base * ·) equation)
  simp only [mul_add, ← product, coeff_add, coeff_series, coeff_term] at coeff
  refine ⟨points, kept, by rw [count, length], ?_, ?_, ?_⟩
  · intro order small
    simpa [small.not_ge, show ¬ 6 ≤ order by omega] using (coeff order).symm
  · simpa [coeff_one_add_X_pow, card_sums_zero] using (coeff 5).symm
  · have same : base.card + (size - 10) = base.card + size - 10 := by omega
    simpa [coeff_one_add_X_pow, card_sums_zero, coeff_padded_one, same] using (coeff 6).symm

theorem peel_digit {weight limit room amount : ℕ} (gap : weight ≤ room + 1)
    (fits : amount ≤ limit * weight + room) :
    ∃ digit rest, digit ≤ limit ∧ rest ≤ room ∧ amount = digit * weight + rest := by
  by_cases full : limit * weight ≤ amount
  · exact ⟨limit, amount - limit * weight, le_rfl, by omega, by omega⟩
  have positive : 0 < weight := Nat.pos_of_ne_zero (by rintro rfl; simp at full)
  have bound := (Nat.div_lt_iff_lt_mul positive).mpr (lt_of_not_ge full)
  have remainder := Nat.mod_lt amount positive
  exact ⟨amount / weight, amount % weight, by omega, by omega,
    by rw [mul_comm, Nat.div_add_mod]⟩

theorem sixth_interval (base : Points) (enough : 20 ≤ size) (small : base.card + size ≤ 55)
    (fits : amount ≤ 59 * (base.card + size - 10) + 44) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      (sums 6 points).card + amount = (series base * (1 + X) ^ size).coeff 6 := by
  obtain ⟨high, low, first, second, rfl⟩ :=
    peel_digit (by omega) fits
  obtain ⟨points, kept, count, _, _, result⟩ := boundary_extension base enough first second
  exact ⟨points, kept, count, result⟩

theorem boundary_45 (base : Points) (small : base.card ≤ 25) (fits : amount ≤ 2109) :
    ∃ points : Points, base ⊆ points ∧ points.card = 45 ∧
      (sums 6 points).card + amount = (series base * (1 + X) ^ (45 - base.card)).coeff 6 := by
  have count : base.card + (45 - base.card) = 45 := by omega
  simpa only [count] using sixth_interval (size := 45 - base.card) (amount := amount)
    base (by omega) (by omega) (by omega)

end RestrictedSums.Chain
