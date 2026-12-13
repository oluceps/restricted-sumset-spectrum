/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import RestrictedSums.Moving
public import RestrictedSums.Lift
import Mathlib.Tactic.Linarith

/-!
# Restricted sums of at most three elements

For `h ≤ 3`, the sizes of the restricted `h`-fold sumsets of the `k`-element sets that contain a
block of `m` consecutive integers fill the interval from `h * (k - h) + 1` to the cap. A block and
one moving point give sizes whose gaps have length at most `q`, where `q` is the number of points
still to be added. For `h = 3`, each of these points can create one coincidence, which fills the
gaps. For `h = 2` there are no gaps.
-/

public section

namespace RestrictedSums

open Finset

/-! ### Adding points with a prescribed number of coincidences -/

private theorem profile_one (q : ℕ) (f : ℕ → ℤ) : profile q f 1 = f 1 + q * f 0 := by
  simp [profile, sum_range_succ]

private theorem profile_two (q : ℕ) (f : ℕ → ℤ) :
    profile q f 2 = f 2 + q * f 1 + q.choose 2 * f 0 := by
  simp [profile, sum_range_succ]

private theorem profile_three (q : ℕ) (f : ℕ → ℤ) :
    profile q f 3 = f 3 + q * f 2 + q.choose 2 * f 1 + q.choose 3 * f 0 := by
  simp [profile, sum_range_succ]

/-- For every `d ≤ q`, a set of at least five elements has an extension by `q` points with no
coincidence among pair sums and exactly `d` coincidences among triple sums. -/
theorem exists_extension (A : Finset ℤ) (hA : 5 ≤ A.card) (q d : ℕ) (hd : d ≤ q) :
    ∃ C : Finset ℤ, A ⊆ C ∧ C.card = A.card + q ∧ sizes C 2 = profile q (sizes A) 2 ∧
      sizes C 3 = profile q (sizes A) 3 - d := by
  induction q generalizing d with
  | zero =>
    obtain rfl : d = 0 := by omega
    exact ⟨A, Subset.rfl, rfl, by simp, by simp⟩
  | succ q ih =>
    have h₁ : profile q (sizes A) 1 = A.card + q := by
      rw [profile_one, sizes_one, sizes_zero, mul_one]
    have h₂ : profile (q + 1) (sizes A) 2 = profile q (sizes A) 2 + profile q (sizes A) 1 :=
      profile_succ_succ q (sizes A) 1
    have h₃ : profile (q + 1) (sizes A) 3 = profile q (sizes A) 3 + profile q (sizes A) 2 :=
      profile_succ_succ q (sizes A) 2
    by_cases hdq : d ≤ q
    · obtain ⟨D, hAD, hc, hD₂, hD₃⟩ := ih d hdq
      obtain ⟨_, C, _, hDC, _, hcC, _, hC₂, _, hC₃⟩ := exists_extensions D (by omega)
      exact ⟨C, hAD.trans hDC, by omega, by dsimp only [sizes] at *; omega,
        by dsimp only [sizes] at *; omega⟩
    · obtain ⟨D, hAD, hc, hD₂, hD₃⟩ := ih q le_rfl
      obtain ⟨C, _, hDC, _, hcC, _, hC₂, _, hC₃, _⟩ := exists_extensions D (by omega)
      exact ⟨C, hAD.trans hDC, by omega, by dsimp only [sizes] at *; omega,
        by dsimp only [sizes] at *; omega⟩

/-! ### Filling the bands -/

private theorem block_nonneg {m : ℕ} {v : ℤ} (hv : (m : ℤ) ≤ v) :
    ∀ x ∈ insert v (block m), 0 ≤ x := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · omega
  · exact (mem_Icc.mp hx).1

private theorem card_insert_block {m : ℕ} {v : ℤ} (hv : (m : ℤ) ≤ v) :
    (insert v (block m)).card = m + 1 := by
  rw [card_insert_of_notMem (notMem_block hv), card_block]

private theorem band_two (m q t : ℕ) (hl : blockCap 2 q (m + 1) < t)
    (hu : t ≤ blockCap 2 (q + 1) m) :
    ∃ A : Finset ℤ, A.card = m + (q + 1) ∧ block m ⊆ A ∧ (sums 2 A).card = t := by
  by_cases hm : m ≤ 2
  · rw [blockCap_succ_of_le_two 2 q hm] at hl
    omega
  have hstep (v : ℤ) (hv : (m : ℤ) ≤ v) (_ : v < 2 * m - 2) :
      profile q (sizes (insert (v + 1) (block m))) 2 ≤
        profile q (sizes (insert v (block m))) 2 + 1 := by
    have h := sizes_insert_block_step (j := 2) (by omega) hv
    rw [profile_two, profile_two, sizes_one, sizes_one, sizes_zero, sizes_zero,
      card_insert_block hv, card_insert_block (by omega)]
    linarith
  obtain ⟨v, d, hv, _, hd, hd', ht⟩ := discrete_intermediate_value
    (fun v => profile q (sizes (insert v (block m))) 2) (a := m) (b := 2 * m - 2) (t := t)
    (by omega) (by decide) hstep
    (by rw [profile_insert_block_start]; exact_mod_cast hl.le)
    (by
      rw [profile_insert_block (by omega) (by omega) (fun i hi => ?_)]
      · exact_mod_cast hu
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> push_cast <;> linarith)
  obtain ⟨A, hsub, hc, _, hs⟩ := exists_padded_profile _ (block_nonneg hv) q
  refine ⟨A, by rw [hc, card_insert_block hv]; omega, (subset_insert _ _).trans hsub, ?_⟩
  have h : ((sums 2 A).card : ℤ) = profile q (sizes (insert v (block m))) 2 := hs 2
  omega

private theorem band_three_long {m : ℕ} (hm : 4 ≤ m) (q t : ℕ) (hl : blockCap 3 q (m + 1) < t)
    (hu : t ≤ blockCap 3 (q + 1) m) :
    ∃ A : Finset ℤ, A.card = m + (q + 1) ∧ block m ⊆ A ∧ (sums 3 A).card = t := by
  have hstep (v : ℤ) (hv : (m : ℤ) ≤ v) (_ : v < 3 * m - 6) :
      profile q (sizes (insert (v + 1) (block m))) 3 ≤
        profile q (sizes (insert v (block m))) 3 + (q + 1) := by
    have h₃ := sizes_insert_block_step (j := 3) (by omega) hv
    have h₂ := Int.mul_le_mul_of_nonneg_left (sizes_insert_block_step (j := 2) (by omega) hv)
      (Int.natCast_nonneg q)
    rw [profile_three, profile_three, sizes_one, sizes_one, sizes_zero, sizes_zero,
      card_insert_block hv, card_insert_block (by omega)]
    linarith
  obtain ⟨v, d, hv, _, hd, hd', ht⟩ := discrete_intermediate_value
    (fun v => profile q (sizes (insert v (block m))) 3) (a := m) (b := 3 * m - 6) (t := t)
    (by omega) (by omega) hstep
    (by rw [profile_insert_block_start]; exact_mod_cast hl.le)
    (by
      rw [profile_insert_block (by omega) (by omega) (fun i hi => ?_)]
      · exact_mod_cast hu
      · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> push_cast <;> linarith)
  obtain ⟨A, hsub, hc, _, hs⟩ := exists_extension (insert v (block m))
    (by rw [card_insert_block hv]; omega) q d.toNat (by omega)
  refine ⟨A, by rw [hc, card_insert_block hv]; omega, (subset_insert _ _).trans hsub, ?_⟩
  dsimp only [sizes] at hs ht
  omega

/-- Five points that contain a block of length three and whose pair sums and triple sums are
distinct. -/
private def seed : Finset ℤ := {0, 1, 2, 4, 8}

private theorem card_seed : seed.card = 5 := by decide

private theorem block_subset_seed : block (3 : ℕ) ⊆ seed := by decide

private theorem sizes_seed_two : sizes seed 2 = 10 := by
  have h : (sums 2 seed).card = 10 := by decide
  rw [sizes, h]
  rfl

private theorem sizes_seed_three : sizes seed 3 = 10 := by
  have h : (sums 3 seed).card = 10 := by decide
  rw [sizes, h]
  rfl

/-- For a block of length three, `seed` and `q - 1` further points suffice. -/
private theorem band_three_short (q t : ℕ) (hl : blockCap 3 q 4 < t)
    (hu : t ≤ blockCap 3 (q + 1) 3) :
    ∃ A : Finset ℤ, A.card = 3 + (q + 1) ∧ block (3 : ℕ) ⊆ A ∧ (sums 3 A).card = t := by
  rw [blockCap_of_le_three 3 _ le_rfl] at hu
  cases q with
  | zero =>
    have h : blockCap 3 0 4 = 4 := by decide
    have h' : (3 + (0 + 1)).choose 3 = 4 := by decide
    omega
  | succ p =>
    rw [show 3 + (p + 1 + 1) = p + 1 + 1 + 1 + 1 + 1 by omega] at hu
    have htop : profile p (sizes seed) 3 = ((p + 1 + 1 + 1 + 1 + 1).choose 3 : ℕ) := by
      rw [profile_three, sizes_one, sizes_zero, sizes_seed_two, sizes_seed_three, card_seed]
      simp only [Nat.choose_succ_succ', Nat.choose_one_right, Nat.choose_zero_right, Nat.reduceAdd,
        Nat.zero_add]
      omega
    have hprev : blockCap 3 (p + 1) 4 + (p + 1) = (p + 1 + 1 + 1 + 1 + 1).choose 3 := by
      simp [blockCap, sum_range_succ, Nat.choose_succ_succ']
      omega
    obtain ⟨A, hsub, hc, _, hs⟩ := exists_extension seed card_seed.ge p
      ((p + 1 + 1 + 1 + 1 + 1).choose 3 - t) (by omega)
    refine ⟨A, by rw [hc, card_seed]; omega, block_subset_seed.trans hsub, ?_⟩
    rw [htop] at hs
    dsimp only [sizes] at hs
    omega

private theorem band_three (m q t : ℕ) (hl : blockCap 3 q (m + 1) < t)
    (hu : t ≤ blockCap 3 (q + 1) m) :
    ∃ A : Finset ℤ, A.card = m + (q + 1) ∧ block m ⊆ A ∧ (sums 3 A).card = t := by
  rcases (show m ≤ 2 ∨ m = 3 ∨ 4 ≤ m by omega) with hm | rfl | hm
  · rw [blockCap_succ_of_le_two 3 q hm] at hl
    omega
  · exact band_three_short q t hl hu
  · exact band_three_long hm q t hl hu

/-! ### The spectrum -/

private theorem blockCap_order_zero (r m : ℕ) : blockCap 0 r m = 1 := by
  simp [blockCap]

private theorem blockCap_order_one (r m : ℕ) : blockCap 1 r m = m + r := by
  apply Int.ofNat_inj.mp
  rw [← profile_block, profile_one, sums_one, card_block, card_sums_zero]
  simp

/-- For `h ≤ 3`, the restricted `h`-fold sumsets of the `(m + r)`-element sets that contain a
block of length `m` have exactly the sizes from `h * (m + r - h) + 1` to the cap. -/
theorem block_spectrum_of_le_three {h : ℕ} (hh : h ≤ 3) (m r t : ℕ) (hk : h ≤ m + r) :
    (∃ A : Finset ℤ, A.card = m + r ∧ block m ⊆ A ∧ (sums h A).card = t) ↔
      h * (m + r - h) + 1 ≤ t ∧ t ≤ blockCap h r m := by
  constructor
  · rintro ⟨A, hc, hb, rfl⟩
    exact ⟨hc ▸ lower_bound h A (hc ▸ hk), card_sums_le_blockCap h hc hb⟩
  · rintro ⟨hl, hu⟩
    refine exists_of_bands hk (fun m' q t hmq hl hu => ?_) rfl hl hu
    rw [← hmq]
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [blockCap_order_zero] at hl hu
      omega
    · rw [blockCap_order_one] at hl hu
      omega
    · exact band_two m' q t hl hu
    · exact band_three m' q t hl hu

end RestrictedSums
