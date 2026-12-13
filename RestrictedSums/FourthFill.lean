module

public import RestrictedSums.FifthWeights
public import RestrictedSums.InitialBudget
public import RestrictedSums.MixedGrid
public import RestrictedSums.CompactTail

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Fourth

open Finset Polynomial

variable {base next piece : Points} {length size free digit weight amount height spare goal : ℕ}

theorem convolution_four (first second : ℕ[X]) :
    (first * second).coeff 4 = first.coeff 0 * second.coeff 4 +
      first.coeff 1 * second.coeff 3 + first.coeff 2 * second.coeff 2 +
      first.coeff 3 * second.coeff 1 + first.coeff 4 * second.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ]

theorem contribution {offset : ℤ} (number : piece.card = size)
    (pairs : (sums 2 piece).card = size.choose 2)
    (third : (sums 3 piece).card + digit = size.choose 3)
    (fourth : ((sums 4 piece).card : ℤ) + ((size : ℤ) - 6) * digit + offset = size.choose 4)
    (product : series next = series base * series piece)
    (total : weight + 6 = base.card + size + free) :
    (paddedCard next free 4 : ℤ) + digit * (weight : ℤ) + offset =
      paddedCard base (size + free) 4 := by
  unfold paddedCard
  rw [product, mul_comm (series base), mul_assoc, pow_add,
    mul_left_comm (series base) ((1 + X) ^ size),
    convolution_four, convolution_four ((1 + X) ^ size)]
  simp only [coeff_series, card_sums_zero, sums_one, number, pairs, coeff_one_add_X_pow,
    Nat.cast_id, Nat.choose_zero_right, Nat.choose_one_right, coeff_padded_zero, coeff_padded_one]
  push_cast
  rw [← fourth, ← show ((sums 3 piece).card : ℤ) + digit = size.choose 3 by omega,
    show (weight : ℤ) = base.card + (size : ℤ) + free - 6 by omega]
  ring

def ten (digit : ℕ) : List ℕ :=
  match digit with
  | 0 => (Mixed.grid.getD 8 []).eraseIdx 9
  | 1 => [0, 45, 65, 77, 107, 138, 145, 194, 216, 275]
  | 2 => (Mixed.grid.getD 111 []).eraseIdx 6
  | 3 => (Mixed.grid.getD 68 []).eraseIdx 6
  | 4 => (Mixed.grid.getD 164 []).eraseIdx 0
  | _ => (Mixed.grid.getD 181 []).eraseIdx 8

def tenCheck (digit : ℕ) : Bool :=
  let items := ten digit
  let count := fun degree => BitSums.popcount
    ((RestrictedSums.row degree items).getD degree 0)
  decide (items.Nodup ∧ items.length = 10 ∧ count 2 = 45 ∧
    count 3 + digit = 120 ∧ count 4 + 4 * digit = 202)

set_option maxHeartbeats 2000000 in
theorem ten_checked : (List.range 6).all tenCheck = true := by decide +kernel

theorem ten_fill (number : base.card = 5) (fits : amount < 55) :
    Attains 4 base 10 amount := by
  let high := amount / 9
  let low := amount % 9
  have split : amount = high * 9 + low := by unfold high low; omega
  by_cases small : low ≤ 7
  · have value : compactWeight base 2 1 = 9 := by
      rw [compactWeight, paddedCard, coeff_padded_one, number]
    rw [split, ← value]
    exact compact_extension (order := 4) (extra := 2) (by decide)
      (.step (by omega) (.final small))
  have last : low = 8 := by unfold low; omega
  have checked := List.all_eq_true.mp ten_checked high (List.mem_range.mpr (by omega))
  simp only [tenCheck, decide_eq_true_eq] at checked
  obtain ⟨distinct, count, pairs, third, fourth⟩ := checked
  rw [row_card distinct] at pairs third fourth
  let piece := (ten high).toFinset.image Int.ofNat
  have size : piece.card = 10 := by
    unfold piece
    rw [card_image_of_injective _ Int.ofNat_injective, List.toFinset_card_of_nodup distinct, count]
  obtain ⟨next, kept, total, product⟩ := series_union base piece
  change (sums 4 piece).card + 4 * high = 202 at fourth
  have paid := contribution (free := 0) (weight := 9) (digit := high) (offset := 8)
    size pairs third (by norm_num [show (10 : ℕ).choose 4 = 210 by decide]; omega)
    product (by omega)
  simp only [paddedCard, pow_zero, mul_one, coeff_series, Nat.add_zero] at paid
  exact ⟨next, kept, by omega, by unfold paddedCard; omega⟩

theorem grid_fill (enough : 11 ≤ free) (total : weight + 6 = base.card + free)
    (first : digit ≤ 13) (second : amount ≤ free + 2) :
    Attains 4 base free (digit * weight + amount) := by
  let low := min amount 13
  obtain ⟨middle, kept, size, paid⟩ := Mixed.starter.pad base first
    (show low ≤ 13 from min_le_right ..)
  have result := paid (free - 11) 4
  rw [show 11 + (free - 11) = free by omega] at result
  simp only [paddedCard, show 3 ≤ 4 by decide, le_refl, ite_true, show 4 - 3 = 1 by decide,
    show 4 - 4 = 0 by decide, coeff_padded_one, coeff_padded_zero, mul_one,
    show base.card + (free - 6) = weight by omega] at result
  obtain ⟨points, inside, count, finish⟩ := unit_finish (order := 4) (used := middle.card)
    (by decide) (by omega) (free - 11) middle rfl (amount - low) (by unfold low; omega)
  refine ⟨points, kept.trans inside, by omega, ?_⟩
  unfold paddedCard at finish ⊢
  unfold low at *
  omega

theorem batches (units : 6 ≤ spare) (count : free = 14 * height + spare)
    (total : weight + 6 = base.card + free) (started : 7 ≤ base.card + 14 * height)
    (cap : digit ≤ 25 * height) (fits : amount ≤ 29 * height + spare) :
    Attains 4 base free (digit * weight + amount) := by
  induction height generalizing base free digit amount with
  | zero =>
    rw [show digit = 0 by omega, zero_mul, zero_add]
    exact unit_finish (order := 4) (used := base.card) (by decide) (by omega) free base rfl amount
      (by omega)
  | succ height ih =>
    let chosen := min digit 25
    let rest := 14 * height + spare
    let budget := 29 * height + spare
    have slots : free = 14 + rest := by unfold rest; omega
    have verified := List.all_eq_true.mp Fifth.checked chosen (List.mem_range.mpr
      (by unfold chosen; omega))
    obtain ⟨items, distinct, few, pairs, third, small, enough⟩ :=
      Fifth.choose_row (target := amount) (room := budget) (scale := 1) Prod.fst
        (fun first _ => by simpa using first) (fun _ first _ => by simpa using first)
        (by unfold budget; omega) verified (by simp) (.inl rfl) (by unfold budget; omega)
    obtain ⟨piece, size, counts⟩ := Fifth.realize distinct few
    obtain ⟨next, kept, number, product⟩ := series_union base piece
    let offset := (Fifth.correction chosen items).1
    have paid := contribution (weight := weight) (free := rest) (digit := chosen)
      (offset := offset) size ((counts 2).trans pairs) (by rw [counts 3]; exact third)
      (by rw [counts 4, show (14 : ℕ).choose 4 = 1001 by decide]
          unfold offset Fifth.correction
          push_cast
          ring) product (by omega)
    let left := ((amount : ℤ) - offset).toNat
    change offset ≤ _ at small
    change _ ≤ offset + _ at enough
    have balance : (left : ℤ) + offset = amount := by unfold left; omega
    obtain ⟨points, inside, final, result⟩ := ih (base := next) (free := rest)
      (amount := left) (digit := digit - chosen) rfl (by omega) (by omega)
      (by unfold chosen; omega) (by change left ≤ budget; omega)
    refine ⟨points, kept.trans inside, by omega, ?_⟩
    rw [slots, show digit * weight = chosen * weight + (digit - chosen) * weight by
      rw [← Nat.add_mul, Nat.add_sub_of_le (min_le_left ..)]]
    omega

theorem jump_bound (enough : 11 ≤ free) (long : 3 ≤ length) (total : weight + 5 = length + free)
    {limit : ℕ} (capacity : free + 5 ≤ 2 * (limit + 1)) :
    startRoom length free 4 ≤ (limit + 1) * weight := by
  have bound : startRoom length free 4 ≤ free.choose 2 + free + 1 := by
    have unit (degree : ℕ) : runValue length degree ≤ 1 := by unfold runValue; split <;> omega
    apply (fastPad_mono unit free 2).trans
    rw [fastPad_sum]
    simp [sum_range_succ]
  have twice : free.choose 2 * 2 = free * (free - 1) :=
    (Nat.choose_succ_right_eq free 1).trans (by rw [Nat.choose_one_right])
  have enoughRoom := Nat.mul_le_mul capacity (show free - 2 ≤ weight by omega)
  nlinarith only [bound, twice, enoughRoom, enough, show free - 2 + 2 = free by omega,
    show free - 1 + 1 = free by omega]

theorem fill (long : 3 ≤ length) (number : base.card = length + 1)
    (many : 2 * length + 1 ≤ free) (enough : 10 ≤ free)
    (tenCase : free = 10 → length = 4) (short : free ≤ 19 → length ≤ 8)
    (fits : amount < startRoom length free 4) : Attains 4 base free amount := by
  by_cases tenSlots : free = 10
  · rw [tenCase tenSlots, tenSlots, show startRoom 4 10 4 = 55 by decide +kernel] at fits
    rw [tenSlots]
    exact ten_fill (by have := tenCase tenSlots; omega) fits
  let weight := length + free - 5
  have total : weight + 5 = length + free := by unfold weight; omega
  have digits (limit room : ℕ) (capacity : free + 5 ≤ 2 * (limit + 1)) (units : weight ≤ room + 1) :
      ∃ digit rest, digit ≤ limit ∧ rest ≤ room ∧ amount = digit * weight + rest := by
    have bound := jump_bound (by omega) long total capacity
    rw [Nat.add_mul, one_mul] at bound
    exact peel_digit units (by omega)
  by_cases small : free ≤ 19
  · obtain ⟨digit, rest, first, last, rfl⟩ := digits 13 (free + 2) (by omega)
      (by have := short small; omega)
    exact grid_fill (by omega) (by omega) first last
  let height := (free - 6) / 14
  let spare := free - 14 * height
  have positive : 1 ≤ height := by unfold height; omega
  have count : free = 14 * height + spare := by unfold spare height; omega
  have units : 6 ≤ spare ∧ spare ≤ 19 := by unfold spare height; omega
  obtain ⟨digit, rest, first, last, rfl⟩ := digits (25 * height) (29 * height + spare)
    (by omega) (by omega)
  exact batches units.1 count (by omega) (by omega) first last

theorem band (long : 3 ≤ length) (far : 15 ≤ length + (free + 1))
    (above : blockCap 4 free (length + 1) < goal)
    (below : goal ≤ blockCap 4 (free + 1) length) :
    ∃ points : Points, points.card = length + (free + 1) ∧ block length ⊆ points ∧
      (sums 4 points).card = goal := by
  by_cases wide : 5 ≤ length ∧ (length + (free + 1) ≤ 8 + max 10 (3 * length - 7) ∨
      length = 9 ∧ length + (free + 1) ≤ 31)
  · exact wide_band_or_nine wide.1 (by decide) (by omega) wide.2 above below
  obtain ⟨base, rest, kept, _, number, difference, fits⟩ :=
    move_first long (by decide) (by omega) above below
  obtain ⟨points, inside, size, result⟩ :=
    fill long number (by omega) (by omega) (by omega) (by omega) fits
  exact ⟨points, by omega, kept.trans inside, by omega⟩

end RestrictedSums.Chain.Fourth
