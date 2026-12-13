/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import RestrictedSums.Cap
public import RestrictedSums.Padding
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for restricted sumsets

Every `k`-element set of integers has between `h * (k - h) + 1` and `k.choose h` restricted
`h`-fold sums, and complementary orders give equally many sums. A set that contains a block
of `m` consecutive integers and `r` further points has at most `blockCap h r m` of them.
-/

public section

namespace RestrictedSums

open Finset

/-! ### General sets -/

/-- Counting the `h`-element subsets bounds the number of their sums. -/
theorem card_sums_le_choose (h : ℕ) (A : Finset ℤ) : (sums h A).card ≤ A.card.choose h := by
  rw [sums]
  exact card_image_le.trans_eq (card_powersetCard h A)

theorem card_sums_of_lt {h : ℕ} {A : Finset ℤ} (hA : A.card < h) : (sums h A).card = 0 := by
  rw [sums, powersetCard_eq_empty.mpr hA, image_empty, card_empty]

/-- A new maximum `t` gives `h` new sums: replace each member of a maximizing subset by `t`. -/
private theorem card_sums_insert_max (h : ℕ) (A : Finset ℤ) {t : ℤ} (hA : h ≤ A.card)
    (ht : ∀ x ∈ A, x < t) : (sums h A).card + h ≤ (sums h (insert t A)).card := by
  cases h with
  | zero => simp [card_sums_zero]
  | succ j =>
    have hne : (sums (j + 1) A).Nonempty := (powersetCard_nonempty.mpr hA).image _
    let s := (sums (j + 1) A).max' hne
    obtain ⟨U, hU, hsum⟩ := mem_image.mp (max'_mem _ hne)
    change (∑ a ∈ U, a) = s at hsum
    obtain ⟨hUA, hcard⟩ := mem_powersetCard.mp hU
    let T := U.image (fun x => t + s - x)
    have htA : t ∉ A := fun h => (lt_irrefl t) (ht t h)
    have hcardT : T.card = j + 1 := by
      have hinj : Function.Injective (fun x : ℤ => t + s - x) := by
        intro x y h
        change t + s - x = t + s - y at h
        omega
      exact (card_image_of_injective U hinj).trans hcard
    have habove {y : ℤ} (hy : y ∈ T) : s < y := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := ht x (hUA hx)
      omega
    have hdisjoint : Disjoint (sums (j + 1) A) T := disjoint_left.mpr fun y hy hyT =>
      (not_lt_of_ge (le_max' _ _ hy)) (habove hyT)
    have hsub : (sums (j + 1) A ∪ T) ⊆ sums (j + 1) (insert t A) := by
      rw [sums_insert htA]
      intro y hy
      rcases mem_union.mp hy with h | h
      · exact mem_union_left _ h
      · apply mem_union_right
        obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        refine mem_image.mpr ⟨∑ a ∈ U.erase x, a, ?_, ?_⟩
        · have hc : (U.erase x).card = j := by rw [card_erase_of_mem hx, hcard, Nat.add_sub_cancel]
          exact mem_image.mpr ⟨U.erase x, mem_powersetCard.mpr ⟨(erase_subset _ _).trans hUA, hc⟩, rfl⟩
        · have h := sum_erase_add (s := U) (fun a => a) hx
          change (∑ a ∈ U.erase x, a) + x = ∑ a ∈ U, a at h
          rw [hsum] at h
          change t + (∑ a ∈ U.erase x, a) = t + s - x
          omega
    simpa [card_union_of_disjoint hdisjoint, hcardT] using card_le_card hsub

/-- A `k`-element set has at least `h * (k - h) + 1` restricted `h`-fold sums. The proof inserts
the elements in increasing order. -/
theorem lower_bound (h : ℕ) (A : Finset ℤ) (hA : h ≤ A.card) :
    h * (A.card - h) + 1 ≤ (sums h A).card := by
  induction A using Finset.induction_on_max with
  | empty =>
    obtain rfl : h = 0 := by simpa using hA
    simp [card_sums_zero]
  | insert t A ht ih =>
    have htA : t ∉ A := fun h => (lt_irrefl t) (ht t h)
    have hpos : 0 < (sums h (insert t A)).card :=
      card_pos.mpr ((powersetCard_nonempty.mpr hA).image _)
    rw [card_insert_of_notMem htA] at hA ⊢
    by_cases hle : h ≤ A.card
    · have hstep := card_sums_insert_max h A hle ht
      have hprev := ih hle
      rw [show A.card + 1 - h = A.card - h + 1 by omega, Nat.mul_succ]
      omega
    · rw [show A.card + 1 - h = 0 by omega]
      omega

private theorem card_sums_le_compl (A : Finset ℤ) (h : ℕ) :
    (sums h A).card ≤ (sums (A.card - h) A).card := by
  have hsub : (sums h A).image ((∑ x ∈ A, x) - ·) ⊆ sums (A.card - h) A := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hs
    obtain ⟨hUA, hc⟩ := mem_powersetCard.mp hU
    refine mem_image.mpr ⟨A \ U, mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset hUA, hc]
    · have h := sum_sdiff (f := fun x : ℤ => x) hUA
      change ∑ x ∈ A \ U, x = (∑ x ∈ A, x) - ∑ x ∈ U, x
      omega
  rw [← card_image_of_injective (sums h A) (sub_right_injective (b := ∑ x ∈ A, x))]
  exact card_le_card hsub

/-- Complementary orders give the same number of restricted sums. -/
theorem card_sums_compl (A : Finset ℤ) {h : ℕ} (hA : h ≤ A.card) :
    (sums (A.card - h) A).card = (sums h A).card := by
  refine le_antisymm ?_ (card_sums_le_compl A h)
  simpa only [Nat.sub_sub_self hA] using card_sums_le_compl A (A.card - h)

/-! ### Blocks of consecutive integers -/

theorem card_block (m : ℕ) : (block m).card = m := by
  rw [block, Int.card_Icc]
  omega

theorem notMem_block {m : ℕ} {v : ℤ} (hv : (m : ℤ) ≤ v) : v ∉ block m := by
  simp only [block, mem_Icc]
  omega

theorem block_succ (m : ℕ) : block ((m + 1 : ℕ) : ℤ) = insert (m : ℤ) (block m) := by
  ext x
  simp only [block, mem_insert, mem_Icc, Nat.cast_add, Nat.cast_one]
  omega

theorem block_subset_succ (m : ℕ) : block (m : ℤ) ⊆ block ((m + 1 : ℕ) : ℤ) :=
  block_succ m ▸ subset_insert _ _

theorem choose_two_succ (i : ℕ) : (((i + 1).choose 2 : ℕ) : ℤ) = (i.choose 2 : ℕ) + i := by
  rw [Nat.choose_succ_succ' i 1, Nat.choose_one_right, Nat.cast_add, add_comm]

private theorem sums_block_bounds (m j : ℕ) {s : ℤ} (hs : s ∈ sums j (block m)) :
    ((j.choose 2 : ℕ) : ℤ) ≤ s ∧ s ≤ (j.choose 2 : ℕ) + (j : ℤ) * (m - j) := by
  induction m generalizing j s with
  | zero =>
    cases j with
    | zero =>
      obtain rfl : s = 0 := by simpa [sums] using hs
      simp
    | succ j => simp [sums, block] at hs
  | succ m ih =>
    cases j with
    | zero =>
      obtain rfl : s = 0 := by simpa [sums] using hs
      simp
    | succ i =>
      rw [block_succ, sums_insert (notMem_block le_rfl)] at hs
      rcases mem_union.mp hs with hs | hs
      · obtain ⟨hl, hu⟩ := ih (i + 1) hs
        refine ⟨hl, hu.trans ?_⟩
        push_cast
        linarith
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
        have him : i ≤ m := by
          by_contra h
          have hc := card_sums_of_lt (h := i) (A := block m) (by rw [card_block]; omega)
          rw [card_eq_zero.mp hc] at hy
          exact notMem_empty _ hy
        obtain ⟨hl, hu⟩ := ih i hy
        rw [choose_two_succ]
        push_cast
        constructor
        · omega
        · linarith

/-- The `j`-fold sums of a block of length `m` form an interval with `j * (m - j) + 1` elements. -/
theorem card_sums_block {j m : ℕ} (hj : j ≤ m) : (sums j (block m)).card = j * (m - j) + 1 := by
  have hcast : (j : ℤ) * (m - j) = ((j * (m - j) : ℕ) : ℤ) := by rw [Nat.cast_mul, Nat.cast_sub hj]
  apply le_antisymm
  · refine (card_le_card fun s hs => mem_Icc.mpr (sums_block_bounds m j hs)).trans_eq ?_
    rw [Int.card_Icc, hcast]
    omega
  · simpa only [card_block] using lower_bound j (block m) (by rwa [card_block])

theorem sums_block {j m : ℕ} (hj : j ≤ m) :
    sums j (block m) = Icc ((j.choose 2 : ℕ) : ℤ) ((j.choose 2 : ℕ) + (j : ℤ) * (m - j)) := by
  have hcast : (j : ℤ) * (m - j) = ((j * (m - j) : ℕ) : ℤ) := by rw [Nat.cast_mul, Nat.cast_sub hj]
  refine eq_of_subset_of_card_le (fun s hs => mem_Icc.mpr (sums_block_bounds m j hs)) ?_
  rw [card_sums_block hj, Int.card_Icc, hcast]
  omega

/-! ### The cap for sets containing a block -/

theorem profile_block (h r m : ℕ) :
    profile r (fun j => (sums j (block m)).card) h = (blockCap h r m : ℤ) := by
  have hflip : profile r (fun j => ((sums j (block m)).card : ℤ)) h =
      ∑ j ∈ range (h + 1), (r.choose (h - j) : ℤ) * (sums j (block m)).card := by
    rw [profile, ← sum_flip]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.sub_sub_self (mem_range_succ_iff.mp hi)]
  rw [hflip, blockCap, Nat.cast_sum]
  symm
  apply sum_subset_zero_on_sdiff
  · intro j hj
    rw [mem_range] at hj ⊢
    omega
  · intro j hj
    rw [mem_sdiff, mem_range, mem_range] at hj
    rw [card_sums_of_lt (by rw [card_block]; omega), Nat.cast_zero, mul_zero]
  · intro j hj
    rw [mem_range] at hj
    rw [card_sums_block (by omega), Nat.cast_mul]

/-- A set containing a block of length `m` and `r` further points obeys the cap. -/
theorem card_sums_le_blockCap {A : Finset ℤ} {m r : ℕ} (h : ℕ) (hc : A.card = m + r)
    (hb : block m ⊆ A) : (sums h A).card ≤ blockCap h r m := by
  have hr : (A \ block m).card = r := by
    rw [card_sdiff_of_subset hb, card_block]
    omega
  have hle := card_union_le_profile (block m) (A \ block m) h
  rw [union_sdiff_of_subset hb, hr, profile_block] at hle
  exact_mod_cast hle

theorem blockCap_zero_right (h r : ℕ) : blockCap h r 0 = r.choose h := by
  simp [blockCap]

theorem blockCap_zero_points {h m : ℕ} (hm : h ≤ m) : blockCap h 0 m = h * (m - h) + 1 := by
  apply Int.ofNat_inj.mp
  rw [← profile_block, profile_zero, card_sums_block hm]

/-- Complementary orders have the same cap. Both sides count sums of one padded block. -/
theorem blockCap_compl {h m r : ℕ} (hk : h ≤ m + r) : blockCap (m + r - h) r m = blockCap h r m := by
  obtain ⟨C, _, hc, _, hs⟩ := exists_padded_profile (block m) (fun x hx => (mem_Icc.mp hx).1) r
  rw [card_block] at hc
  apply Int.ofNat_inj.mp
  rw [← profile_block, ← profile_block, ← hs, ← hs, ← hc, card_sums_compl C (hc ▸ hk)]

/-- If one point can be added without any coincidence among sums of at most `n` elements, then
adding it has the effect of one more padding point. -/
theorem profile_shift {n : ℕ} {f g : ℕ → ℤ} (hzero : g 0 = f 0)
    (hsucc : ∀ j < n, g (j + 1) = f (j + 1) + f j) (q : ℕ) {j : ℕ} (hj : j ≤ n) :
    profile q g j = profile (q + 1) f j := by
  induction q generalizing j with
  | zero =>
    cases j with
    | zero => simpa using hzero
    | succ j => rw [profile_zero, profile_succ_succ, profile_zero, profile_zero, hsucc j hj]
  | succ q ih =>
    cases j with
    | zero => simpa using hzero
    | succ j => rw [profile_succ_succ, ih hj, ih (by omega), ← profile_succ_succ]

/-- Lengthening a block of length at most two does not change the cap. -/
theorem blockCap_succ_of_le_two (h q : ℕ) {m : ℕ} (hm : m ≤ 2) :
    blockCap h q (m + 1) = blockCap h (q + 1) m := by
  apply Int.ofNat_inj.mp
  rw [← profile_block, ← profile_block]
  refine profile_shift (n := h) (by simp [card_sums_zero]) (fun j _ => ?_) q le_rfl
  by_cases hj : j ≤ m
  · rw [← Nat.cast_add, Int.ofNat_inj]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide
  · rw [card_sums_of_lt (by rw [card_block]; omega), card_sums_of_lt (by rw [card_block]; omega),
      card_sums_of_lt (by rw [card_block]; omega)]
    simp

/-- A block of at most three points imposes no restriction on the cap. -/
theorem blockCap_of_le_three (h r : ℕ) {m : ℕ} (hm : m ≤ 3) :
    blockCap h r m = (m + r).choose h := by
  induction m generalizing r with
  | zero => rw [blockCap_zero_right, Nat.zero_add]
  | succ m ih =>
    rw [blockCap_succ_of_le_two h r (by omega), ih (r + 1) (by omega)]
    congr 1
    omega

/-! ### Reduction to the new bands -/

/-- A set containing a block of length `m + 1` contains one of length `m`. So for sets with `k`
elements it suffices to realize, for each block length `m`, the sizes above the cap for length
`m + 1`. -/
theorem exists_of_bands {h k : ℕ} (hk : h ≤ k)
    (hband : ∀ m q t : ℕ, m + (q + 1) = k → blockCap h q (m + 1) < t → t ≤ blockCap h (q + 1) m →
      ∃ A : Finset ℤ, A.card = k ∧ block m ⊆ A ∧ (sums h A).card = t)
    {m r t : ℕ} (hmr : m + r = k) (hl : h * (k - h) + 1 ≤ t) (hu : t ≤ blockCap h r m) :
    ∃ A : Finset ℤ, A.card = k ∧ block m ⊆ A ∧ (sums h A).card = t := by
  induction r generalizing m with
  | zero =>
    obtain rfl : m = k := hmr
    rw [blockCap_zero_points hk] at hu
    refine ⟨block m, card_block m, Subset.rfl, ?_⟩
    rw [card_sums_block hk]
    exact le_antisymm hl hu
  | succ q ih =>
    by_cases hprev : t ≤ blockCap h q (m + 1)
    · obtain ⟨A, hc, hb, ht⟩ := ih (m := m + 1) (by omega) hprev
      exact ⟨A, hc, (block_subset_succ m).trans hb, ht⟩
    · exact hband m q t hmr (lt_of_not_ge hprev) hu

end RestrictedSums
