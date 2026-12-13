module

public import RestrictedSums.BridgeCheck
public import RestrictedSums.BridgeInterval
public import RestrictedSums.LongBlock
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Bridge

open Finset Polynomial

variable {left right : List ℕ} {order excess : ℕ}

def fixed (items : List ℕ) : Points := items.toFinset.image Int.ofNat

theorem fixed_card (distinct : left.Nodup) : (fixed left).card = left.length := by
  rw [fixed, card_image_of_injective _ Int.ofNat_injective, List.toFinset_card_of_nodup distinct]

theorem fixed_range (length : ℕ) : fixed (List.range length) = block length := by
  ext point
  simp only [fixed, List.toFinset_range, mem_image, mem_range, block, mem_Icc]
  constructor
  · rintro ⟨value, bound, rfl⟩
    change 0 ≤ (value : ℤ) ∧ (value : ℤ) ≤ length - 1
    omega
  · intro inside
    exact ⟨point.toNat, by omega, Int.toNat_of_nonneg inside.1⟩

theorem values_eq (distinct : left.Nodup) (degree : ℕ) :
    bridgeValues left degree = (sums degree (fixed left)).card := by
  unfold bridgeValues
  split
  · exact row_card distinct degree
  · exact (card_sums_of_lt (by rw [fixed_card distinct]; omega)).symm

theorem read_coeff {radix : ℕ} {poly : ℕ[X]} (small : ∀ degree, poly.coeff degree < radix)
    (degree : ℕ) : poly.eval radix / radix ^ degree % radix = poly.coeff degree := by
  induction degree generalizing poly with
  | zero =>
    have step := congrArg (eval radix) (divX_mul_X_add poly)
    rw [eval_add, eval_mul, eval_X, eval_C, add_comm] at step
    rw [pow_zero, Nat.div_one, ← step, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (small 0)]
  | succ degree ih =>
    have step := congrArg (eval radix) (divX_mul_X_add poly)
    rw [eval_add, eval_mul, eval_X, eval_C, add_comm] at step
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← step,
      Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt (small 0)), Nat.div_eq_of_lt (small 0), zero_add,
      ih (poly := divX poly) (by intro index; rw [coeff_divX]; exact small _), coeff_divX]

theorem code_eq (distinct : left.Nodup) :
    bridgeCode left = (series (fixed left)).eval bridgeRadix := by
  rw [bridgeCode, series, eval_finsetSum, fixed_card distinct, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  simp only [eval_monomial, values_eq distinct]

theorem pad_eq (distinct : left.Nodup) {free : ℕ} (small : left.length + free ≤ 42)
    (degree : ℤ) :
    bridgePad left free degree = signedPad (bridgeValues left) free degree := by
  have bound (index : ℕ) :
      (series (fixed left) * (1 + X) ^ free).coeff index < bridgeRadix := by
    obtain ⟨points, _, number, count⟩ :=
      free_finish index (fixed left).card free (fixed left) rfl 0 (by decide)
    have high := (card_sums_le_choose index points).trans (Nat.choose_le_two_pow _ _)
    rw [number, fixed_card distinct] at high
    rw [add_zero] at count
    change paddedCard (fixed left) free index < _
    rw [← count]
    exact lt_of_le_of_lt (high.trans (Nat.pow_le_pow_right (by decide) small)) (by decide)
  rw [bridgePad, signedPad, fastPad_eq (values_eq distinct), paddedCard, code_eq distinct,
    ← read_coeff bound, eval_mul, eval_pow, eval_add, eval_one, eval_X]

def bridgeRow := bridgeMargin (fun items => signedPad (bridgeValues items))

theorem start_eq (first : left.Nodup) (few : left.length ≤ 13)
    (second : right.Nodup) (short : right.length ≤ 13) (high : excess ≤ 32) :
    bridgeMargin bridgePad left right 5 excess = bridgeRow left right 5 excess := by
  funext index
  unfold bridgeRow bridgeMargin
  dsimp only
  rw [pad_eq second (by omega), pad_eq first (by omega), pad_eq first (by omega),
    pad_eq first (by omega), pad_eq first (by omega)]

theorem row_pair (few : left.length ≤ 13) (short : right.length ≤ 13)
    (low : 24 ≤ excess) (large : 5 ≤ order) :
    bridgeRow left right (order + 1) excess = smooth (bridgeRow left right order excess) := by
  funext index
  let free := 2 * order + excess - left.length
  have enough : 10 ≤ free := by unfold free; omega
  simp only [smooth, bridgeRow, bridgeMargin, Nat.cast_add, Nat.cast_one]
  rw [show 2 * (order + 1) + excess - left.length = free + 2 by unfold free; omega,
    show 2 * (order + 1) + excess - right.length = 2 * order + excess - right.length + 2 by omega,
    show free + 2 - 6 = free - 6 + 2 by omega, show free + 2 - 8 = free - 8 + 2 by omega,
    show free + 2 - 10 = free - 10 + 2 by omega,
    show (order : ℤ) + 1 + index = order + index + 1 by omega,
    show (order : ℤ) + index + 1 - 3 = order + index - 3 + 1 by omega,
    show (order : ℤ) + index + 1 - 4 = order + index - 4 + 1 by omega,
    show (order : ℤ) + index + 1 - 5 = order + index - 5 + 1 by omega,
    signedPad_pair, signedPad_pair, signedPad_pair, signedPad_pair, signedPad_pair]
  unfold free
  simp only [← add_sub_assoc, ← add_assoc, sub_right_comm ((order : ℤ) + index) 1,
    add_sub_right_comm ((order : ℤ) + index) 1]
  ring

theorem row_end (few : left.length ≤ 13) (short : right.length ≤ 13)
    (low : 24 ≤ excess) (index : ℤ) (outside : ((5 + excess : ℕ) : ℤ) < |index|) :
    bridgeRow left right 5 excess index = 0 := by
  have support (items : List ℕ) : ∀ degree > items.length, bridgeValues items degree = 0 := by
    intro degree large
    simp [bridgeValues, not_le.mpr large]
  rw [lt_abs] at outside
  simp only [bridgeRow, bridgeMargin]
  rw [signedPad_end (support right) _ _ (by omega),
    signedPad_end (support left) _ _ (by omega), signedPad_end (support left) _ _ (by omega),
    signedPad_end (support left) _ _ (by omega), signedPad_end (support left) _ _ (by omega)]
  norm_num

theorem windows (check : bridgeCheck left right = true) (low : 24 ≤ excess)
    (high : excess ≤ 32) (large : 5 ≤ order) (radius : ℕ) :
    0 ≤ window (bridgeRow left right order excess) radius := by
  rw [bridgeCheck, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨first, few, second, short⟩, all⟩ := check
  induction large generalizing radius with
  | refl =>
    have start := List.all_eq_true.mp all excess (List.mem_range'_1.mpr (by omega))
    rw [start_eq first few second short high] at start
    exact windowCheck_sound (row_end few short low) start radius
  | step bound ih =>
    rw [row_pair few short low bound]
    exact window_stable ih radius

def upper (items : List ℕ) (order excess : ℕ) :=
  paddedCard (fixed items) (2 * order + excess - items.length) order

theorem overlap (check : bridgeCheck left right = true) (low : 24 ≤ excess)
    (high : excess ≤ 32) (large : 5 ≤ order) :
    let weight := compactWeight (fixed left) (excess - left.length)
    upper left order excess ≤ upper right order excess +
      (5 * weight (order - 3) + 17 * weight (order - 4) + 17 * weight (order - 5)) := by
  have center := windows check low high large 0
  rw [bridgeCheck, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨first, few, second, _⟩, _⟩ := check
  simp only [window, bridgeRow, bridgeMargin, add_zero, signedPad, ite_eq_right (show ¬(order : ℤ) < 0 by omega),
    ite_eq_right (show ¬(order : ℤ) - 3 < 0 by omega),
    ite_eq_right (show ¬(order : ℤ) - 4 < 0 by omega),
    ite_eq_right (show ¬(order : ℤ) - 5 < 0 by omega), Int.toNat_natCast,
    show ((order : ℤ) - 3).toNat = order - 3 by omega,
    show ((order : ℤ) - 4).toNat = order - 4 by omega,
    show ((order : ℤ) - 5).toNat = order - 5 by omega,
    fastPad_eq (values_eq first), fastPad_eq (values_eq second),
    show 2 * order + excess - left.length - 6 = 2 * (order - 3) + (excess - left.length) by omega,
    show 2 * order + excess - left.length - 8 = 2 * (order - 4) + (excess - left.length) by omega,
    show 2 * order + excess - left.length - 10 = 2 * (order - 5) + (excess - left.length) by omega]
    at center
  dsimp only [upper, compactWeight]
  omega

variable {length remaining goal : ℕ}

theorem realize (check : bridgeCheck left right = true) (low : 24 ≤ excess)
    (high : excess ≤ 32) (large : 5 ≤ order) (inside : block length ⊆ fixed left)
    (above : upper right order excess < goal) (below : goal ≤ upper left order excess) :
    ∃ points : Points, points.card = 2 * order + excess ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  have bound := overlap check low high large
  dsimp only at bound
  rw [bridgeCheck, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨first, few, _, _⟩, _⟩ := check
  have nonneg : ∀ point ∈ fixed left, 0 ≤ point := by
    intro point member
    obtain ⟨item, _, rfl⟩ := mem_image.mp member
    exact Int.natCast_nonneg _
  obtain ⟨points, kept, number, result⟩ := interval (extra := excess - left.length)
    (amount := upper left order excess - goal) nonneg (by rwa [fixed_card first]) (by omega)
    (by rw [fixed_card first]; omega) large (by omega)
  rw [fixed_card first] at number
  rw [show 2 * order + (excess - left.length) = 2 * order + excess - left.length by omega] at result
  unfold upper at below result
  exact ⟨points, by omega, inside.trans kept, by omega⟩

theorem path_sound {path : List (List ℕ)} (check : pathCheck length left path = true)
    (low : 24 ≤ excess) (high : excess ≤ 32) (large : 5 ≤ order)
    (inside : block length ⊆ fixed left) (above : upper (List.range (length + 1)) order excess < goal)
    (below : goal ≤ upper left order excess) :
    ∃ points : Points, points.card = 2 * order + excess ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  induction path generalizing left with
  | nil => exact realize check low high large inside above below
  | cons outer rest ih =>
    rw [pathCheck, Bool.and_eq_true] at check
    by_cases later : goal ≤ upper (outer ++ List.range length) order excess
    · apply ih check.2 _ later
      rw [← fixed_range, fixed, fixed, List.toFinset_append, image_union]
      exact subset_union_right
    exact realize check.1 low high large inside (lt_of_not_ge later) below

theorem band (long : 3 ≤ length) (short : length ≤ 11) (low : 24 ≤ excess)
    (high : excess ≤ 32) (large : 5 ≤ order)
    (count : length + (remaining + 1) = 2 * order + excess)
    (above : blockCap order remaining (length + 1) < goal)
    (below : goal ≤ blockCap order (remaining + 1) length) :
    ∃ points : Points, points.card = length + (remaining + 1) ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  rw [count]
  apply path_sound (path_checked long short) low high large
  · rw [fixed_range]
  · rwa [upper, fixed_range, List.length_range, block_padded,
      show 2 * order + excess - (length + 1) = remaining by omega]
  · rwa [upper, fixed_range, List.length_range, block_padded,
      show 2 * order + excess - length = remaining + 1 by omega]

end RestrictedSums.Chain.Bridge
