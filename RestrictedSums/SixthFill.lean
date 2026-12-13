module

public import RestrictedSums.SixthTail
public import RestrictedSums.InitialBudget
public import RestrictedSums.Octet

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Sixth

open Finset

variable {base : Points} {excess weight pair free copies spare value digit amount height : ℕ}

def cost : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | height + 1, digit, value =>
    min digit 25 * value + cost height (digit - 25) (value - min digit 25)

theorem cost_zero (height value : ℕ) : cost height 0 value = 0 := by
  induction height with
  | zero => rfl
  | succ height ih => simp [cost, ih]

theorem cost_step (height digit value : ℕ) :
    cost height (digit + 1) value ≤ cost height digit value + value := by
  induction height generalizing digit value with
  | zero => simp [cost]
  | succ height ih =>
    rw [cost, cost]
    by_cases small : digit < 25
    · rw [min_eq_left (by omega), min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega),
        Nat.sub_eq_zero_of_le (show digit ≤ 25 by omega), cost_zero, cost_zero, Nat.succ_mul]
      omega
    rw [min_eq_right (by omega), min_eq_right (by omega),
      show digit + 1 - 25 = digit - 25 + 1 by omega]
    have := ih (digit - 25) (value - 25)
    omega

theorem cost_high (height value : ℕ) :
    25 * height * (value - 25 * height) ≤ cost height (25 * height) value := by
  induction height generalizing value with
  | zero => simp [cost]
  | succ height ih =>
    rw [cost, min_eq_right (by omega), show 25 * (height + 1) - 25 = 25 * height by omega,
      show value - 25 * (height + 1) = value - 25 - 25 * height by omega,
      Nat.mul_succ, Nat.add_mul]
    exact (Nat.add_le_add (ih (value - 25)) (Nat.mul_le_mul_left _ (by omega))).trans_eq (add_comm ..)

theorem split_cost {room limit : ℕ} (gap : value ≤ room + 1)
    (fits : amount ≤ cost height limit value + room) :
    ∃ digit rest, digit ≤ limit ∧ rest ≤ room ∧ amount = cost height digit value + rest := by
  induction limit with
  | zero =>
    rw [cost_zero, zero_add] at fits
    exact ⟨0, amount, le_rfl, fits, by simp [cost_zero]⟩
  | succ limit ih =>
    by_cases early : amount ≤ cost height limit value + room
    · obtain ⟨chosen, rest, small, bound, equal⟩ := ih early
      exact ⟨chosen, rest, by omega, bound, equal⟩
    have := cost_step height limit value
    exact ⟨limit + 1, amount - cost height (limit + 1) value, le_rfl, by omega, by omega⟩

def budget (height copies pair weight spare : ℕ) :=
  27 * height * pair + tail copies pair weight spare

theorem budget_step (positive : 1 ≤ copies) (height pair weight spare : ℕ) :
    7 * pair + 22 * weight + 17 ≤ budget height copies pair weight spare := by
  have := Nat.mul_le_mul_right pair (show 7 ≤ 7 * copies by omega)
  have pay := Nat.mul_le_mul_right weight (show 23 ≤ 31 * copies by omega)
  unfold budget tail
  omega

theorem batches (positive : 1 ≤ copies) (large : 35 ≤ weight)
    (units : weight ≤ 44 * copies + spare + 1)
    (count : free = 14 * height + 20 * copies + spare)
    (total : weight + 10 = base.card + free) (started : 11 ≤ base.card + 14 * height)
    (fixed : pair = paddedCard base (free - 8) 2)
    (many : 10 * weight ≤ pair) (small : pair ≤ 31 * copies * weight)
    (limit : digit ≤ 25 * height) (fits : amount ≤ budget height copies pair weight spare) :
    Attains 6 base free (cost height digit (paddedCard base (free - 6) 3) + amount) := by
  induction height generalizing base free amount digit with
  | zero =>
    simp only [budget, mul_zero, zero_mul, zero_add] at fits
    rw [cost, zero_add]
    exact tail_interval (by omega) (by omega) total fixed units small fits
  | succ height ih =>
    let rest := free - 14
    let chosen := min digit 25
    let room := budget height copies pair weight spare
    have slots : free = 14 + rest := by unfold rest; omega
    have stage : 8 ≤ rest := by omega
    have step : budget (height + 1) copies pair weight spare = 27 * pair + room := by
      unfold room budget
      ring
    have enough := budget_step positive height pair weight spare
    change 7 * pair + 22 * weight + 17 ≤ room at enough
    rw [step] at fits
    have mem := List.mem_range.mpr (show chosen < 26 by unfold chosen; omega)
    obtain ⟨items, distinct, few, pairs, third, pay, enoughLeft⟩ :=
      choose_row (target := amount) (room := room) large many (by omega)
        (List.all_eq_true.mp Fifth.checked _ mem) (List.all_eq_true.mp checked _ mem)
        (by simp [shift]) (.inl rfl) (by omega)
    obtain ⟨piece, size, counts⟩ := Fifth.realize distinct few
    obtain ⟨next, kept, number, product⟩ := series_union base piece
    have same := Fifth.pair_weight size ((counts 2).trans pairs) product
      (free := rest - 2) (by omega)
    rw [show rest - 2 - 6 = rest - 8 by omega, show rest - 2 + 8 = rest + 6 by omega] at same
    have prior := triple_weight size ((counts 2).trans pairs)
      (digit := chosen) (by rwa [counts]) product (free := rest) (by omega)
    have paid := contribution (weight := weight) (free := rest) size counts pairs third product
      (by omega)
    rw [show free - 8 = rest + 6 by omega] at fixed
    rw [← fixed] at same paid
    let left := ((amount : ℤ) - shift pair weight (coefficients chosen items)).toNat
    have balance : (left : ℤ) + shift pair weight (coefficients chosen items) = amount := by
      unfold left
      omega
    obtain ⟨points, inside, final, result⟩ := ih (base := next) (free := rest)
      (amount := left) (digit := digit - 25) (by omega) (by omega) (by omega) same.symm (by omega)
      (by change left ≤ room; omega)
    refine ⟨points, kept.trans inside, by omega, ?_⟩
    rw [cost, show free - 6 = rest + 8 by omega, slots,
      show paddedCard base (rest + 8) 3 - min digit 25 = paddedCard next (rest - 6) 3 by
        rw [← prior]; exact Nat.add_sub_cancel ..]
    rw [← show chosen = min digit 25 from rfl]
    omega

theorem batch_count (far : 33 ≤ excess)
    (few : base.card ≤ max 11 ((excess + 25) / 7))
    (total : base.card + free = 12 + excess) :
    ∃ height copies spare : ℕ, 1 ≤ height ∧ height ≤ copies ∧ free = 14 * height + 20 * copies + spare ∧
      excess ≤ 70 * height ∧ excess + 6 ≤ 62 * copies ∧ excess + 2 ≤ 44 * copies + spare + 1 := by
  let height := free / 34
  have limits : 1 ≤ height ∧ 34 * height ≤ free ∧ free < 34 * (height + 1) := by
    unfold height
    omega
  by_cases more : 34 * height + 20 ≤ free
  · refine ⟨height, height + 1, free - (34 * height + 20), ?_⟩
    omega
  refine ⟨height, height, free - 34 * height, ?_⟩
  omega

theorem growth (base : Points) (free degree : ℕ) :
    (free + 2) * paddedCard base free degree ≤
      (degree + 1) * paddedCard base (free + 2) (degree + 1) := by
  have bound := next_weight base free degree
  rw [← padded_coeff, ← padded_coeff] at bound
  unfold paddedCard
  exact_mod_cast bound

theorem fill (far : 33 ≤ excess) (nonneg : ∀ point ∈ base, 0 ≤ point)
    (few : base.card ≤ max 11 ((excess + 25) / 7))
    (total : base.card + free = 12 + excess) (fits : amount < paddedCard base (free - 4) 4) :
    Attains 6 base free amount := by
  obtain ⟨height, copies, spare, positive, lower, slots, upper, count, units⟩ := batch_count far few total
  let weight := excess + 2
  let pair := paddedCard base (free - 8) 2
  let value := paddedCard base (free - 6) 3
  have large : 35 ≤ weight := by unfold weight; omega
  have many : 10 * weight ≤ pair := by
    have bound := growth base (free - 10) 1
    rw [show 1 + 1 = 2 by decide, show free - 10 + 2 = free - 8 by omega, paddedCard, coeff_padded_one,
      show base.card + (free - 10) = weight by unfold weight; omega] at bound
    have := Nat.mul_le_mul_right weight (show 20 ≤ free - 8 by omega)
    unfold pair
    omega
  have small : pair ≤ 31 * copies * weight := by
    obtain ⟨points, _, number, result⟩ := free_finish 2 base.card (free - 8) base rfl 0 (by decide)
    have high := card_sums_le_choose 2 points
    rw [number, show base.card + (free - 8) = excess + 4 by omega] at high
    unfold pair
    rw [← result, add_zero]
    apply high.trans
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1 + 1)
    rw [Nat.choose_succ_right_eq, Nat.choose_one_right, show excess + 4 - 1 = excess + 3 by omega]
    unfold weight
    linarith only [Nat.mul_le_mul_right (excess + 2) count, Nat.zero_le excess]
  have credit : 625 * height ≤ 3 * value := by
    have bound := growth base (free - 8) 2
    rw [show 2 + 1 = 3 by decide, show free - 8 + 2 = free - 6 by omega] at bound
    have middle := Nat.mul_le_mul (show 2 * height ≤ free - 6 by omega) (show 350 ≤ pair by omega)
    unfold pair at middle
    unfold value
    omega
  have high : value ≤ 28 * height * pair := by
    have ratio := compact_ratio_bound (degree := 2) (extra := free - 12)
      (factor := 28 * height) nonneg (by omega)
    unfold compactWeight at ratio
    rwa [show 2 * (2 + 1) + (free - 12) = free - 6 by omega,
      show 2 * 2 + (free - 12) = free - 8 by omega] at ratio
  have first : paddedCard base (free - 4) 4 ≤ 22 * height * value := by
    have ratio := compact_ratio_bound (degree := 3) (extra := free - 12)
      (factor := 22 * height) nonneg (by omega)
    unfold compactWeight at ratio
    rwa [show 2 * (3 + 1) + (free - 12) = free - 4 by omega,
      show 2 * 3 + (free - 12) = free - 6 by omega] at ratio
  have enough : 22 * height * value ≤ cost height (25 * height) value := by
    apply le_trans _ (cost_high ..)
    rw [Nat.mul_right_comm 22, Nat.mul_right_comm 25]
    exact Nat.mul_le_mul_right _ (by omega)
  have gap : value ≤ budget height copies pair weight spare + 1 := by
    have more := Nat.mul_le_mul_right pair (show 28 * height ≤ 27 * height + 7 * copies by omega)
    rw [Nat.add_mul] at more
    unfold budget tail
    omega
  obtain ⟨digit, rest, limit, later, rfl⟩ :=
    split_cost (height := height) (amount := amount) (limit := 25 * height) gap (by omega)
  exact batches (by omega) large units slots (by unfold weight; omega) (by omega) rfl many small limit later

theorem filling (far : 33 ≤ excess) :
    GapFilling 6 excess (max 11 ((excess + 25) / 7)) := by
  intro base nonneg few slots amount fits
  obtain ⟨points, kept, number, result⟩ := fill far nonneg few
    (free := 2 * 6 + excess - base.card) (by omega) fits
  exact ⟨points, kept, by omega, result⟩

end RestrictedSums.Chain.Sixth
