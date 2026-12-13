module

public import RestrictedSums.FifthWeights
public import RestrictedSums.InitialBudget
public import RestrictedSums.Octet

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Fifth

open Finset Polynomial

variable {base : Points} {fourth last weight free copies spare digit amount height : ℕ}

theorem short_chain (first : fourth ≤ 7) (second : last ≤ 44) :
    ∃ points : Points, points.card = 18 ∧ (1 + X) ^ 18 =
      series points + (term 18 4 fourth + term 18 5 last) := by
  have start := (Ready.seed boundary_independent
    (size := 18) (by rw [boundary_size]; decide)).free (by rw [boundary_size]; decide)
  have next := (digits_of_range (digit := fourth) pair_checked.2.1 (by omega)).build start
    (degree := 4) (by decide) (by decide) (by simp [Fits]) (by decide)
  rw [zero_add (term 18 4 fourth)] at next
  obtain ⟨_, _, _, built⟩ :=
    (digits_of_range (digit := last) sixth_checked (by omega)).build next
      (degree := 5) (by decide) (by decide) (by simp [Fits]) (by decide)
  exact built.finish

theorem short_step (first : fourth ≤ 7) (second : last ≤ 44)
    (total : weight = base.card + free + 10) :
    ∃ next : Points, base ⊆ next ∧ next.card = base.card + 18 ∧
      paddedCard next free 5 + (fourth * weight + last) = paddedCard base (18 + free) 5 := by
  obtain ⟨piece, number, equal⟩ := short_chain first second
  obtain ⟨next, kept, count, product⟩ := series_union base piece
  refine ⟨next, kept, by omega, ?_⟩
  have extend (degree value : ℕ) (small : 2 * degree ≤ 18) :
      term 18 degree value * (1 + X) ^ free = term (18 + free) degree value := by
    rw [term, term, mul_assoc, ← pow_add, show 18 - 2 * degree + free = 18 + free - 2 * degree
      by omega]
  unfold paddedCard
  rw [pow_add, equal, add_mul, add_mul, extend 4 fourth (by decide), extend 5 last (by decide),
    mul_add, mul_add, ← mul_assoc (series base) (series piece), ← product, coeff_add, coeff_add,
    coeff_term, coeff_term]
  simp [coeff_padded_one, card_sums_zero, coeff_one_add_X_pow, show 18 + free - 8 = free + 10 by omega, total,
    Nat.add_assoc]

theorem terminal (large : 9 ≤ base.card) (count : free = 18 * copies + spare)
    (total : weight + 8 = base.card + free) (first : fourth ≤ 7 * copies)
    (second : last ≤ 44 * copies + spare) :
    Attains 5 base free (fourth * weight + last) := by
  induction copies generalizing base free fourth last with
  | zero =>
    have zero : fourth = 0 := by omega
    rw [zero, zero_mul, zero_add]
    exact unit_finish (order := 5) (used := base.card) (by decide) (by omega) free base rfl last
      (by omega)
  | succ copies ih =>
    let high := min fourth 7
    let low := min last 44
    let rest := 18 * copies + spare
    have slots : free = 18 + rest := by unfold rest; omega
    obtain ⟨next, kept, size, paid⟩ := short_step (base := base) (free := rest) (weight := weight)
      (show high ≤ 7 from min_le_right ..) (show low ≤ 44 from min_le_right ..) (by omega)
    obtain ⟨points, inside, number, result⟩ := ih (base := next) (free := rest)
      (fourth := fourth - high) (last := last - low) (by omega) rfl (by omega)
      (by unfold high; omega) (by unfold low; omega)
    refine ⟨points, kept.trans inside, by omega, ?_⟩
    have split : fourth * weight = high * weight + (fourth - high) * weight := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (min_le_left ..)]
    rw [slots, split]
    omega

def room (height copies weight spare : ℕ) :=
  (29 * height + 7 * copies) * weight + (44 * copies + spare)

theorem batches (positive : 1 ≤ copies) (large : 35 ≤ weight)
    (units : weight ≤ 44 * copies + spare + 1)
    (count : free = 14 * height + 18 * copies + spare)
    (total : weight + 8 = base.card + free) (started : 9 ≤ base.card + 14 * height)
    (cap : digit ≤ 25 * height) (fits : amount ≤ room height copies weight spare) :
    Attains 5 base free (digit * paddedCard base (free - 6) 2 + amount) := by
  induction height generalizing base free digit amount with
  | zero =>
    rw [show digit = 0 by omega, zero_mul, zero_add]
    simp only [room, mul_zero, zero_add] at fits
    obtain ⟨fourth, last, first, second, rfl⟩ := peel_digit units fits
    exact terminal (by omega) (by omega) total first second
  | succ height ih =>
    let chosen := min digit 25
    let rest := free - 14
    let budget := room height copies weight spare
    have slots : free = 14 + rest := by unfold rest; omega
    have stage : 6 ≤ rest := by omega
    have enough : 7 * weight ≤ budget := by
      apply le_trans (Nat.mul_le_mul_right weight (show 7 ≤ 29 * height + 7 * copies by omega))
      exact Nat.le_add_right ..
    have more : amount ≤ 29 * weight + budget := by
      unfold budget room
      unfold room at fits
      rw [show 29 * (height + 1) + 7 * copies = 29 + (29 * height + 7 * copies) by omega,
        Nat.add_mul] at fits
      omega
    have verified := List.all_eq_true.mp checked chosen (List.mem_range.mpr
      (by unfold chosen; omega))
    have endpoint (pair : ℤ × ℤ) (first : 29 ≤ pair.1) (last : 29 * 35 ≤ pair.2) :
        29 * (weight : ℤ) ≤ shift weight pair := by
      unfold shift
      linarith only [last, mul_le_mul_of_nonneg_left first (show (0 : ℤ) ≤ weight - 35 by omega)]
    obtain ⟨items, distinct, few, pairs, third, small, enoughLeft⟩ :=
      choose_row (target := amount) (room := budget) (shift weight) (shift_step large)
        endpoint (by omega) verified
        (by simp [shift]) (.inl rfl) (by omega)
    obtain ⟨piece, size, counts⟩ := realize distinct few
    obtain ⟨next, kept, number, product⟩ := series_union base piece
    have same := pair_weight size ((counts 2).trans pairs) product stage
    have paid := contribution (weight := weight) (free := rest) size counts pairs third product
      (by omega)
    let left := ((amount : ℤ) - shift weight (correction chosen items)).toNat
    have balance : (left : ℤ) + shift weight (correction chosen items) = amount := by
      unfold left
      omega
    obtain ⟨points, inside, final, result⟩ := ih (base := next) (free := rest)
      (amount := left) (digit := digit - chosen) (by omega) (by omega) (by omega)
      (by unfold chosen; omega) (by change left ≤ budget; omega)
    refine ⟨points, kept.trans inside, by omega, ?_⟩
    rw [same] at result
    rw [show free - 6 = rest + 8 by omega, slots,
      show digit * paddedCard base (rest + 8) 2 =
        chosen * paddedCard base (rest + 8) 2 + (digit - chosen) * paddedCard base (rest + 8) 2 by
        rw [← Nat.add_mul, Nat.add_sub_of_le (min_le_left ..)]]
    omega

theorem batch_count {excess : ℕ} (far : 33 ≤ excess)
    (few : base.card ≤ max 11 ((excess + 25) / 7))
    (total : base.card + free = 10 + excess) :
    ∃ copies spare : ℕ, 1 ≤ copies ∧ free = 32 * copies + spare ∧
      excess ≤ 66 * copies ∧ excess + 2 ≤ 44 * copies + spare + 1 := by
  refine ⟨free / 32, free % 32, by omega, by omega, ?_, ?_⟩ <;>
    by_cases small : free / 32 = 1 <;> omega

theorem fill {excess : ℕ} (far : 33 ≤ excess) (nonneg : ∀ point ∈ base, 0 ≤ point)
    (few : base.card ≤ max 11 ((excess + 25) / 7))
    (total : base.card + free = 10 + excess) (fits : amount < paddedCard base (free - 4) 3) :
    Attains 5 base free amount := by
  obtain ⟨copies, spare, positive, slots, bound, units⟩ := batch_count far few total
  let weight := excess + 2
  let value := paddedCard base (free - 6) 2
  have first : paddedCard base (free - 4) 3 ≤ (25 * copies + 1) * value := by
    have ratio := compact_ratio_bound (degree := 2) (extra := free - 10)
      (factor := 25 * copies + 1) nonneg (by omega)
    unfold compactWeight at ratio
    rwa [show 2 * (2 + 1) + (free - 10) = free - 4 by omega,
      show 2 * 2 + (free - 10) = free - 6 by omega] at ratio
  have second : value ≤ 36 * copies * weight := by
    obtain ⟨points, _, count, result⟩ := free_finish 2 base.card (free - 6) base rfl 0 (by decide)
    have high := card_sums_le_choose 2 points
    rw [count, show base.card + (free - 6) = excess + 4 by omega] at high
    unfold value
    rw [← result, add_zero]
    apply high.trans
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1 + 1)
    rw [Nat.choose_succ_right_eq, Nat.choose_one_right,
      show excess + 4 - 1 = excess + 3 by omega]
    unfold weight
    linarith only [Nat.mul_le_mul_right (excess + 2) (show excess + 6 ≤ 72 * copies by omega),
      Nat.zero_le excess]
  have space : value ≤ room copies copies weight spare + 1 := by
    unfold room
    rw [show 29 * copies + 7 * copies = 36 * copies by omega]
    omega
  rw [Nat.add_mul, one_mul] at first
  obtain ⟨digit, rest, small, later, rfl⟩ := peel_digit (amount := amount)
    (limit := 25 * copies) space (by omega)
  exact batches positive (by omega) units (by omega) (by omega)
    (by omega) small later

theorem filling {excess : ℕ} (far : 33 ≤ excess) :
    GapFilling 5 excess (max 11 ((excess + 25) / 7)) := by
  intro base nonneg few slots amount fits
  obtain ⟨points, kept, number, result⟩ := fill far nonneg few
    (free := 2 * 5 + excess - base.card) (by omega) fits
  exact ⟨points, kept, by omega, result⟩

end RestrictedSums.Chain.Fifth
