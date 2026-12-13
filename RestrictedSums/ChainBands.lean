module

public import RestrictedSums.ChainCompact
public import RestrictedSums.Moving
import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

def blockValue (length order : ℕ) :=
  if order ≤ length then order * (length - order) + 1 else 0

def movingValue (length point : ℕ) : ℕ → ℕ
  | 0 => 1
  | prev + 1 =>
      blockValue length (prev + 1) + min (blockValue length prev) (point - length + prev + 1)

theorem blockValue_eq (length order : ℕ) :
    blockValue length order = (sums order (block length)).card := by
  unfold blockValue
  split
  · next within => exact (card_sums_block within).symm
  · exact (card_sums_of_lt (by rw [card_block]; omega)).symm

variable {length point size steps goal : ℕ}

theorem movingValue_eq (right : length ≤ point) (order : ℕ) :
    movingValue length point order = (sums order (insert (point : ℤ) (block length))).card := by
  have far : (length : ℤ) ≤ point := by exact_mod_cast right
  have sizeEq : (insert (point : ℤ) (block length)).card = length + 1 := by
    rw [card_insert_of_notMem (notMem_block far), card_block]
  cases order with
  | zero => exact (card_sums_zero _).symm
  | succ prev =>
    rw [movingValue]
    by_cases inside : prev + 1 ≤ length
    · rw [blockValue_eq, blockValue_eq]
      apply Int.ofNat_inj.mp
      rw [Nat.cast_add, Nat.cast_min, Nat.cast_add, Nat.cast_add, Nat.cast_sub right, Nat.cast_one]
      exact (sizes_insert_block inside far).symm
    by_cases edge : prev = length
    · subst prev
      have eq := card_sums_compl (insert (point : ℤ) (block length)) (h := length + 1)
        (by omega)
      rw [sizeEq, Nat.sub_self, card_sums_zero] at eq
      simp [blockValue, ← eq]
    · rw [card_sums_of_lt (by omega)]
      simp [blockValue, show ¬ prev + 1 ≤ length by omega, show ¬ prev ≤ length by omega]

def fastPad (values : ℕ → ℕ) (free order : ℕ) :=
  ((List.range (order + 1)).map fun index =>
    values index * Nat.fast_choose free (order - index)).sum

theorem fastPad_eq {values : ℕ → ℕ} {base : Points}
    (correct : ∀ order, values order = (sums order base).card) (free order : ℕ) :
    fastPad values free order = paddedCard base free order := by
  rw [paddedCard, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fastPad]
  simp only [coeff_series, coeff_one_add_X_pow, Nat.cast_id, Nat.choose_eq_fast_choose, correct]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

def ceiling (size length : ℕ) := fastPad (blockValue length) (size - length) 6

theorem ceiling_eq (size length : ℕ) : ceiling size length = blockCap 6 (size - length) length := by
  rw [ceiling, fastPad_eq (blockValue_eq length)]
  apply Int.ofNat_inj.mp
  rw [paddedCard, padded_coeff]
  exact profile_block 6 (size - length) length

def position (size length point : ℕ) :=
  fastPad (movingValue length point) (size - (length + 1)) 6

theorem position_start (size length : ℕ) :
    position size length length = ceiling size (length + 1) := by
  rw [position, ceiling, fastPad_eq (movingValue_eq le_rfl), fastPad_eq (blockValue_eq _),
    block_succ]

instance (cap weight3 weight4 weight5 amount : ℕ) :
    Decidable (PairRoom cap weight3 weight4 weight5 amount) := by
  unfold PairRoom
  infer_instance

def checkStep (cap size length point : ℕ) : Bool :=
  let free := size - (length + 1)
  let values := movingValue length point
  decide (PairRoom cap (fastPad values (free - 6) 3) (fastPad values (free - 8) 2)
    (size - 10) (position size length point - position size length (point - 1)))

def checkBand (used cap size length steps : ℕ) : Bool :=
  decide (length + 1 + (used + 20) ≤ size) &&
    (List.range steps).all (fun index => checkStep cap size length (length + index + 1)) &&
    decide (ceiling size length ≤ position size length (length + steps))

def Witness (size length goal : ℕ) : Prop :=
  ∃ points : Points, points.card = size ∧ block length ⊆ points ∧ (sums 6 points).card = goal

variable {used cap : ℕ}

theorem step_sound (start : Starter used cap)
    (space : length + 1 + (used + 20) ≤ size) (right : length ≤ point)
    (checked : checkStep cap size length point = true)
    (above : position size length (point - 1) < goal) (below : goal ≤ position size length point) :
    Witness size length goal := by
  let base := insert (point : ℤ) (block length)
  have count : base.card = length + 1 := by
    rw [show base = insert (point : ℤ) (block length) from rfl,
      card_insert_of_notMem (notMem_block (by exact_mod_cast right)), card_block]
  have full : base.card + (size - (length + 1)) = size := by omega
  simp only [checkStep, decide_eq_true_eq, fastPad_eq (movingValue_eq right)] at checked
  obtain ⟨last, next, gap, bound⟩ := checked
  have room : PairRoom cap (paddedCard base (size - (length + 1) - 6) 3)
      (paddedCard base (size - (length + 1) - 8) 2) (base.card + (size - (length + 1)) - 10)
      (position size length point - goal) := by
    rw [full]
    exact ⟨last, next, gap, (Nat.sub_le_sub_left above.le _).trans bound⟩
  obtain ⟨points, kept, amount, result⟩ := pair_interval start base (by omega) room
  refine ⟨points, amount.trans full, (subset_insert _ _).trans kept, ?_⟩
  rw [position, fastPad_eq (movingValue_eq right)] at below result
  unfold base at result
  omega

theorem band_sound (start : Starter used cap) (checked : checkBand used cap size length steps = true)
    (above : ceiling size (length + 1) < goal) (below : goal ≤ ceiling size length) :
    Witness size length goal := by
  simp only [checkBand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at checked
  obtain ⟨⟨space, all⟩, top⟩ := checked
  suffices reach : ∀ index ≤ steps, goal ≤ position size length (length + index) →
      Witness size length goal from reach steps le_rfl (below.trans top)
  intro index
  induction index with
  | zero =>
    rw [add_zero, position_start]
    exact fun _ lower => (above.not_ge lower).elim
  | succ index ih =>
    intro within upper
    by_cases earlier : goal ≤ position size length (length + index)
    · exact ih (by omega) earlier
    exact step_sound start space (by omega) (all index within)
      (by simpa using lt_of_not_ge earlier) upper

def shortSteps (length : ℕ) := (length + 1) ^ 2 / 4 - length

set_option maxHeartbeats 2000000 in
theorem short_checked :
    (List.range' 41 5).all (fun size =>
      (List.range' 3 (size - 40)).all (fun length =>
        checkBand 17 10 size length (shortSteps length))) = true := by
  decide +kernel

theorem short_band (lower : 41 ≤ size) (upper : size ≤ 45) (enough : length + 38 ≤ size)
    (above : blockCap 6 (size - (length + 1)) (length + 1) < goal)
    (below : goal ≤ blockCap 6 (size - length) length) :
    Witness size length goal := by
  by_cases small : length ≤ 2
  · rw [blockCap_succ_of_le_two 6 _ small, show size - (length + 1) + 1 = size - length
      by omega] at above
    exact (above.not_ge below).elim
  have checked := List.all_eq_true.mp short_checked size (List.mem_range'_1.mpr (by omega))
  have band := List.all_eq_true.mp checked length (List.mem_range'_1.mpr (by omega))
  exact band_sound large_starter band (by rwa [ceiling_eq]) (by rwa [ceiling_eq])

theorem short_interval (lower : 41 ≤ size) (upper : size ≤ 45) (enough : length + 38 ≤ size)
    (above : ceiling size (size - 37) < goal) (below : goal ≤ ceiling size length) :
    Witness size length goal := by
  have allowed : length ≤ size - 38 := by omega
  induction allowed using Nat.decreasingInduction with
  | self =>
    have last : size - 37 = size - 38 + 1 := by omega
    rw [last, ceiling_eq] at above
    rw [ceiling_eq] at below
    exact short_band lower upper enough above below
  | of_succ length smaller ih =>
    by_cases earlier : goal ≤ ceiling size (length + 1)
    · obtain ⟨points, count, kept, result⟩ := ih (by omega) earlier
      exact ⟨points, count, (block_subset_succ length).trans kept, result⟩
    rw [ceiling_eq] at below earlier
    exact short_band lower upper enough (lt_of_not_ge earlier) below

theorem upper_45 (above : 6806792 < goal) (below : goal ≤ 8145060) : Witness 45 3 goal :=
  short_interval (by decide) (by decide) (by decide)
    (by rw [show ceiling 45 (45 - 37) = 6806792 by decide +kernel]; exact above)
    (by rw [show ceiling 45 3 = 8145060 by decide +kernel]; exact below)

set_option maxHeartbeats 4000000 in
theorem compact_bands_checked : (List.range' 8 7).all (fun length =>
    checkBand 10 7 45 length (shortSteps length)) = true := by
  decide +kernel

theorem band_45 (short : length ≤ 14)
    (above : ceiling 45 (length + 1) < goal) (below : goal ≤ ceiling 45 length) :
    Witness 45 length goal := by
  by_cases small : length ≤ 7
  · rw [ceiling_eq] at above below
    exact short_band (by decide) (by decide) (by omega) above below
  have checked := List.all_eq_true.mp compact_bands_checked length
    (List.mem_range'_1.mpr (by omega))
  exact band_sound compact_starter checked above below

theorem block_fifteen (above : 3585376 ≤ goal) (below : goal ≤ ceiling 45 15) :
    Witness 45 15 goal := by
  have blockSize : (block 15).card = 15 := card_block 15
  have bounds : PairRoom 7 (fastPad (blockValue 15) 24 3)
      (fastPad (blockValue 15) 22 2) 35 (ceiling 45 15 - 3585376) := by decide +kernel
  rw [fastPad_eq (blockValue_eq 15), fastPad_eq (blockValue_eq 15)] at bounds
  obtain ⟨small, next, gap, fits⟩ := bounds
  have room : PairRoom 7 (paddedCard (block 15) (30 - 6) 3)
      (paddedCard (block 15) (30 - 8) 2) ((block 15).card + 30 - 10)
      (ceiling 45 15 - goal) := by
    rw [blockSize]
    exact ⟨small, next, gap, (Nat.sub_le_sub_left above _).trans fits⟩
  obtain ⟨points, kept, count, result⟩ :=
    pair_interval compact_starter (block 15) (size := 30) (by decide) room
  refine ⟨points, by rw [count, blockSize], kept, ?_⟩
  have same : paddedCard (block 15) 30 6 = ceiling 45 15 :=
    (fastPad_eq (blockValue_eq 15) 30 6).symm
  rw [same] at result
  omega

theorem extended_45 (short : length ≤ 15) (above : 3585376 ≤ goal)
    (below : goal ≤ blockCap 6 (45 - length) length) : Witness 45 length goal := by
  rw [← ceiling_eq] at below
  induction short using Nat.decreasingInduction with
  | self => exact block_fifteen above below
  | of_succ length smaller ih =>
    by_cases earlier : goal ≤ ceiling 45 (length + 1)
    · obtain ⟨points, count, kept, result⟩ := ih earlier
      exact ⟨points, count, (block_subset_succ length).trans kept, result⟩
    exact band_45 (by omega) (lt_of_not_ge earlier) below

theorem six_and_complement_45 (above : 3585376 ≤ goal) (below : goal ≤ 8145060) :
    ∃ points : Points, points.card = 45 ∧ block 3 ⊆ points ∧
      (sums 6 points).card = goal ∧ (sums 39 points).card = goal := by
  have cap : blockCap 6 (45 - 3) 3 = 8145060 := by rw [← ceiling_eq]; decide +kernel
  obtain ⟨points, count, kept, result⟩ :=
    extended_45 (length := 3) (by decide) above (by rwa [cap])
  have complement := card_sums_compl points (h := 6) (by omega)
  rw [count, result] at complement
  exact ⟨points, count, kept, result, complement⟩

end RestrictedSums.Chain
