module

public import RestrictedSums.SixthWeights

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Sixth

open Finset Polynomial

variable {base : Points} {fourth fifth last weight free pair copies spare amount : ℕ}

theorem short_step (first : fourth ≤ 7) (second : fifth ≤ 31) (third : last ≤ 44)
    (total : weight = base.card + free + 10) (fixed : pair = paddedCard base (free + 12) 2) :
    ∃ next : Points, base ⊆ next ∧ next.card = base.card + 20 ∧
      (8 ≤ free → pair = paddedCard next (free - 8) 2) ∧
      paddedCard next free 6 + (fourth * pair + fifth * weight + last) =
        paddedCard base (20 + free) 6 := by
  obtain ⟨piece, number, equal⟩ := pair_second (size := 20) le_rfl first second third
  obtain ⟨next, kept, count, product⟩ := series_union base piece
  refine ⟨next, kept, by omega, ?_, ?_⟩
  · intro enough
    have low := congrArg (fun poly : ℕ[X] => (series base * (poly * (1 + X) ^ (free - 8))).coeff 2)
      equal
    simp only [add_mul, mul_add, coeff_add, term, mul_assoc, ← pow_add] at low
    have vanish (degree digit : ℕ) (large : 2 < degree) :
        (series base * (C digit * (X ^ degree *
          (1 + X) ^ (20 - 2 * degree + (free - 8))))).coeff 2 = 0 := by
      rw [mul_comm (X ^ degree), ← mul_assoc (C digit), ← mul_assoc, coeff_mul_X_pow',
        ite_eq_right (by omega)]
    rw [fixed, paddedCard, paddedCard, product, mul_assoc,
      show free + 12 = 20 + (free - 8) by omega]
    simpa only [vanish 4 fourth (by decide), vanish 5 fifth (by decide), vanish 6 last (by decide),
      add_zero] using low
  have extend (degree value : ℕ) (small : 2 * degree ≤ 20) :
      term 20 degree value * (1 + X) ^ free = term (20 + free) degree value := by
    rw [term, term, mul_assoc, ← pow_add, show 20 - 2 * degree + free = 20 + free - 2 * degree
      by omega]
  rw [paddedCard, paddedCard, pow_add, equal, add_mul, add_mul, add_mul, extend 4 fourth (by decide),
    extend 5 fifth (by decide), extend 6 last (by decide), mul_add, mul_add, mul_add,
    ← mul_assoc (series base) (series piece), ← product, coeff_add, coeff_add, coeff_add,
    coeff_term, coeff_term, coeff_term]
  simp [coeff_padded_one, card_sums_zero, coeff_one_add_X_pow, show 20 + free - 8 = free + 12 by omega,
    show 20 + free - 10 = free + 10 by omega, total, fixed, paddedCard, Nat.add_assoc]

theorem terminal (large : 11 ≤ base.card) (count : free = 20 * copies + spare)
    (total : weight + 10 = base.card + free)
    (fixed : 0 < copies → pair = paddedCard base (free - 8) 2)
    (first : fourth ≤ 7 * copies) (second : fifth ≤ 31 * copies) (third : last ≤ 44 * copies + spare) :
    Attains 6 base free (fourth * pair + fifth * weight + last) := by
  induction copies generalizing base free fourth fifth last with
  | zero =>
    rw [show fourth = 0 by omega, show fifth = 0 by omega, zero_mul, zero_mul, zero_add, zero_add]
    exact unit_finish (order := 6) (used := base.card) (by decide) (by omega) free base rfl last
      (by omega)
  | succ copies ih =>
    let high := min fourth 7
    let mid := min fifth 31
    let low := min last 44
    let rest := 20 * copies + spare
    have slots : free = 20 + rest := by unfold rest; omega
    specialize fixed (by omega)
    rw [show free - 8 = rest + 12 by omega] at fixed
    obtain ⟨next, kept, size, same, paid⟩ := short_step (base := base) (free := rest) (weight := weight)
      (show high ≤ 7 from min_le_right ..) (show mid ≤ 31 from min_le_right ..)
      (show low ≤ 44 from min_le_right ..) (by omega) fixed
    obtain ⟨points, inside, number, result⟩ := ih (base := next) (free := rest)
      (fourth := fourth - high) (fifth := fifth - mid) (last := last - low)
      (by omega) rfl (by omega) (fun _ => same (by unfold rest; omega))
      (by unfold high; omega) (by unfold mid; omega) (by unfold low; omega)
    refine ⟨points, kept.trans inside, by omega, ?_⟩
    have split (value top cost : ℕ) :
        value * cost = min value top * cost + (value - min value top) * cost := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (min_le_left ..)]
    rw [slots, split fourth 7, split fifth 31]
    unfold high mid at *
    omega

def tail (copies pair weight spare : ℕ) :=
  7 * copies * pair + (31 * copies * weight + (44 * copies + spare))

theorem tail_interval (large : 11 ≤ base.card) (count : free = 20 * copies + spare)
    (total : weight + 10 = base.card + free) (fixed : pair = paddedCard base (free - 8) 2)
    (units : weight ≤ 44 * copies + spare + 1) (small : pair ≤ 31 * copies * weight)
    (fits : amount ≤ tail copies pair weight spare) :
    Attains 6 base free amount := by
  unfold tail at fits
  obtain ⟨fourth, rest, first, within, rfl⟩ := peel_digit (by omega) fits
  obtain ⟨fifth, last, second, third, rfl⟩ := peel_digit units within
  rw [← Nat.add_assoc]
  exact terminal large count total (fun _ => fixed) first second third

end RestrictedSums.Chain.Sixth
