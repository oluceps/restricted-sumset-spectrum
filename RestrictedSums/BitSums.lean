/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RestrictedSums.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace RestrictedSums.BitSums

open Finset

/-- Count the set bits of a natural-number mask. -/
def popcount (mask : ℕ) : ℕ := countChunks (findDepth mask mask 0) mask
where
  -- Double the bit-width bound until it covers the mask. The fuel only bounds the recursion.
  findDepth (mask : ℕ) : ℕ → ℕ → ℕ
    | 0, depth => depth
    | fuel + 1, depth =>
      if mask < 2 ^ (8 * 2 ^ depth) then depth else findDepth mask fuel (depth + 1)
  -- Sum adjacent bit counts in parallel within a byte.
  countByte (mask : ℕ) : ℕ :=
    let pairs := (mask &&& 0x55) + ((mask >>> 1) &&& 0x55)
    let nibbles := (pairs &&& 0x33) + ((pairs >>> 2) &&& 0x33)
    (nibbles &&& 0x0F) + (nibbles >>> 4)
  -- Split in half so recursion depth is logarithmic in the bit width.
  countChunks : ℕ → ℕ → ℕ
    | 0, mask => countByte mask
    | depth + 1, mask =>
      if mask < 256 then countByte mask
      else
        let half := 8 * 2 ^ depth
        if mask = 2 ^ (half + half) - 1 then half + half
        else
          let base := 2 ^ half
          countChunks depth (mask % base) + countChunks depth (mask / base)

open popcount (countByte countChunks findDepth)

/-- The set of bit addresses in a mask. -/
def support (mask : ℕ) : Finset ℕ :=
  (range (mask.log2 + 1)).filter fun i => mask.testBit i = true

@[simp] theorem mem_support {mask i : ℕ} : i ∈ support mask ↔ mask.testBit i = true := by
  rw [support, mem_filter, mem_range]
  refine ⟨And.right, fun hb => ⟨?_, hb⟩⟩
  by_contra! h
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le hpow)] at hb
  contradiction

set_option maxRecDepth 4096 in
private theorem countByte_correct_fin : ∀ mask : Fin 256,
    countByte mask.val = ∑ i ∈ range 8, (mask.val.testBit i).toNat := by
  decide +kernel

private theorem countByte_correct {mask : ℕ} (h : mask < 256) :
    countByte mask = ∑ i ∈ range 8, (mask.testBit i).toNat :=
  countByte_correct_fin ⟨mask, h⟩

private theorem sum_bits_split (mask width rest : ℕ) :
    (∑ i ∈ range (width + rest), (mask.testBit i).toNat) =
      (∑ i ∈ range width, ((mask % 2 ^ width).testBit i).toNat) +
      ∑ i ∈ range rest, ((mask >>> width).testBit i).toNat := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  · simp only [Nat.testBit_shiftRight]

private theorem sum_bits_width {mask lo hi : ℕ} (h : mask < 2 ^ lo) (hw : lo ≤ hi) :
    (∑ i ∈ range hi, (mask.testBit i).toNat) = ∑ i ∈ range lo, (mask.testBit i).toNat := by
  have hshift : mask >>> lo = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  simpa [Nat.add_sub_of_le hw, Nat.mod_eq_of_lt h, hshift] using sum_bits_split mask lo (hi - lo)

private theorem sum_bits_full (width : ℕ) :
    (∑ i ∈ range width, ((2 ^ width - 1 : ℕ).testBit i).toNat) = width := by
  calc
    _ = ∑ _ ∈ range width, 1 := sum_congr rfl fun i hi => by simp [mem_range.mp hi]
    _ = width := by simp

private theorem countChunks_correct (depth mask : ℕ) (h : mask < 2 ^ (8 * 2 ^ depth)) :
    countChunks depth mask = ∑ i ∈ range (8 * 2 ^ depth), (mask.testBit i).toNat := by
  induction depth generalizing mask with
  | zero => exact countByte_correct h
  | succ depth ih =>
    let half := 8 * 2 ^ depth
    have hwidth : 8 * 2 ^ (depth + 1) = half + half := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [hwidth] at h ⊢
    rw [countChunks]
    by_cases hbyte : mask < 256
    · rw [ite_eq_left hbyte, countByte_correct hbyte]
      apply (sum_bits_width (lo := 8) hbyte ?_).symm
      exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right hbyte]
      change (if mask = 2 ^ (half + half) - 1 then half + half else
        countChunks depth (mask % 2 ^ half) + countChunks depth (mask / 2 ^ half)) = _
      split
      · rename_i hfull
        rw [hfull, sum_bits_full]
      · have hbase : 0 < 2 ^ half := Nat.pow_pos (by decide)
        have hhigh : mask / 2 ^ half < 2 ^ half := by
          rwa [Nat.div_lt_iff_lt_mul hbase, ← pow_add]
        rw [ih _ (Nat.mod_lt _ hbase), ih _ hhigh, ← Nat.shiftRight_eq_div_pow, sum_bits_split]

private theorem findDepth_correct (mask fuel depth : ℕ) (h : mask ≤ fuel + 8 * 2 ^ depth) :
    mask < 2 ^ (8 * 2 ^ findDepth mask fuel depth) := by
  induction fuel generalizing depth with
  | zero =>
    rw [findDepth]
    exact (Nat.zero_add _ ▸ h).trans_lt Nat.lt_two_pow_self
  | succ fuel ih =>
    rw [findDepth]
    split
    · assumption
    · apply ih
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      have hpos : 0 < 8 * 2 ^ depth := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      omega

/-- The executable population count agrees with the cardinality of the bit support. -/
theorem popcount_eq_card_support (mask : ℕ) : popcount mask = (support mask).card := by
  have hbound := findDepth_correct mask mask 0 (Nat.le_add_right _ _)
  have hwidth : mask.log2 + 1 ≤ 8 * 2 ^ findDepth mask mask 0 := by
    by_cases h : mask = 0
    · subst mask
      exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    · exact (Nat.log2_lt h).mpr hbound
  rw [popcount, countChunks_correct _ _ hbound,
    sum_bits_width Nat.lt_log2_self hwidth, support, card_filter]
  exact sum_congr rfl fun i _ => by cases mask.testBit i <;> rfl

/-- Count a finite set of nonnegative integers by any mask that represents it. -/
theorem card_eq_popcount {A : Finset ℤ} {mask : ℕ} (hA : ∀ x ∈ A, 0 ≤ x)
    (h : ∀ t : ℕ, mask.testBit t = true ↔ (t : ℤ) ∈ A) : A.card = popcount mask := by
  have heq : (support mask).image Int.ofNat = A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      exact (h t).mp (mem_support.mp ht)
    · intro hx
      have ht : Int.ofNat x.toNat = x := Int.toNat_of_nonneg (hA x hx)
      exact mem_image.mpr ⟨x.toNat, mem_support.mpr ((h _).mpr (ht.symm ▸ hx)), ht⟩
  rw [popcount_eq_card_support, ← heq, card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)]

end RestrictedSums.BitSums
