module

public import RestrictedSums.BridgeWindow
public import RestrictedSums.CompactBands
public import RestrictedSums.FifthFill
public import RestrictedSums.FourthFill
public import RestrictedSums.OctetSeeds
public import RestrictedSums.SeventhBlock
public import RestrictedSums.SixthFill
public import RestrictedSums.SixthSpectrum
public import RestrictedSums.SparseCheck
public import RestrictedSums.TwinFill

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {size order length goal : ℕ}

private theorem three_interval (within : length ≤ size) (enough : order ≤ size) (small : order ≤ 3)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ blockCap order (size - length) length) :
    ∃ points : Points, points.card = size ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  have result := block_spectrum_of_le_three small length (size - length)
    goal (by omega)
  rw [Nat.add_sub_of_le within] at result
  exact result.mpr ⟨low, high⟩

theorem near_interval (within : length ≤ size)
    (lower : 2 * order < size) (upper : order ≤ 4 ∨ size ≤ 2 * order + 32)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ blockCap order (size - length) length) :
    ∃ points : Points, points.card = size ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  by_cases small : order ≤ 3
  · exact three_interval within (by omega) small low high
  refine exists_of_bands (by omega : order ≤ size) ?_ (Nat.add_sub_of_le within) low high
  intro index remaining target count above below
  by_cases tiny : index ≤ 2
  · rw [blockCap_succ_of_le_two order remaining tiny] at above
    exact (above.not_ge below).elim
  by_cases fourth : order = 4 ∧ 15 ≤ size
  · obtain ⟨rfl, far⟩ := fourth
    rw [← count]
    exact Fourth.band (by omega) (by omega) above below
  by_cases far : 2 * order + 24 ≤ size
  · rw [← count]
    by_cases short : index ≤ 11
    · exact Bridge.band (excess := size - 2 * order) (by omega) short (by omega) (by omega)
        (by omega) (by omega) above below
    exact wide_start_band (by omega) (by omega) (by omega) (by omega) above below
  by_cases outer : 2 * order + 11 ≤ size
  · rw [← count]
    by_cases short : index ≤ 8 ∧ 2 * order + index + 5 ≤ size
    · by_cases late : octetStart (size - 2 * order) ≤ order
      · exact octet_band (by omega) short.1 (by omega) (by omega) late
          (by omega) (by omega) above below
      exact octet_short_band (by omega) short.1 (by omega) (lt_of_not_ge late)
        (by omega) (by omega) above below
    exact wide_band_or_nine (by omega) (by omega) (by omega) (by omega) above below
  by_cases three : index = 3
  · subst index
    by_cases far : 2 * order + 7 ≤ size
    · rw [← count]
      exact extended_three_band (excess := size - 2 * order) (by omega) (by omega)
        (by omega) (by omega) above below
    rw [blockCap_of_le_three order _ le_rfl, count] at below
    exact compact_band (excess := size - 2 * order) (by omega) (by omega) (by omega)
      (by omega) (by rwa [show size - 4 = remaining by omega]) below
  rw [← count]
  by_cases four : index = 4 ∧ 2 * order + 4 ≤ size
  · obtain ⟨rfl, _⟩ := four
    by_cases far : 2 * order + 7 ≤ size
    · exact extended_four_band (excess := size - 2 * order) (by omega) (by omega)
        (by omega) (by omega) above below
    exact paired_four_band (excess := size - 2 * order) (by omega) (by omega) (by omega)
      (by omega) above below
  by_cases longer : 5 ≤ index
  · exact wide_band longer (by omega) (by omega) (by omega) above below
  exact long_band (by omega) (by omega) (by omega) above below

theorem central_interval (within : length ≤ size)
    (half : 2 * order ≤ size) (near : order ≤ 4 ∨ size ≤ 2 * order + 32)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ blockCap order (size - length) length) :
    ∃ points : Points, points.card = size ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  by_cases off : 2 * order < size
  · exact near_interval within off near low high
  by_cases small : order ≤ 3
  · exact three_interval within (by omega) small low high
  by_cases full : length = size
  · exact long_interval (by omega) (Nat.add_sub_of_le within) half (by omega) low high
  obtain ⟨previous, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : order ≠ 0)
  let count := size - length - 1
  have total : length + count = 2 * previous + 1 := by unfold count; omega
  have last : 2 * previous + 2 = size := by omega
  have before (target : ℕ) (first : previous * (previous + 1) + 1 ≤ target)
      (final : target ≤ blockCap previous count length) :
      ∃ points : Points, points.card = 2 * previous + 1 ∧ block length ⊆ points ∧
        (sums previous points).card = target := by
    apply near_interval (by omega) (by omega) (by omega)
    · rwa [show 2 * previous + 1 - previous = previous + 1 by omega]
    · rwa [show 2 * previous + 1 - length = count by omega]
  rw [show size - (previous + 1) = previous + 1 by omega] at low
  rw [show size - length = count + 1 by omega] at high
  rw [← last]
  exact central_of_previous (by omega) total before low high

def Covered (size order length : ℕ) : Prop :=
  order ≤ 6 ∨ 17 ≤ order ∨ size ≤ 2 * order + max 32 (7 * length - 19) ∨
    2 * order + 11 * Sparse.rate order < size ∨ Sparse.trial order (size - 2 * order) = true

theorem outside_covered (outside : ¬ Covered size order length) :
    7 ≤ order ∧ order ≤ 16 ∧ size - 2 * order ∈ Sparse.exceptions order := by
  unfold Covered at outside
  rw [Sparse.mem_exceptions, Bool.eq_false_iff]
  exact ⟨by omega, by omega, by omega, by omega, fun accepted => outside (by tauto)⟩

theorem low_filling {excess : ℕ} (large : 5 ≤ order) (small : order ≤ 6) (far : 33 ≤ excess) :
    GapFilling order excess (max 11 ((excess + 25) / 7)) := by
  rcases (show order = 5 ∨ order = 6 by omega) with rfl | rfl
  · exact Fifth.filling far
  · exact Sixth.filling far

theorem high_filling {excess : ℕ} (large : 17 ≤ order) (far : 33 ≤ excess) :
    GapFilling order excess (max 11 ((excess + 25) / 7)) := by
  by_cases high : 45 ≤ order
  · exact Binary.filling high far
  exact Twin.filling large (by omega) far

theorem covered_interval (within : length ≤ size) (half : 2 * order ≤ size)
    (known : Covered size order length)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ blockCap order (size - length) length) :
    ∃ points : Points, points.card = size ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  by_cases near : order ≤ 4 ∨ size ≤ 2 * order + 32
  · exact central_interval within half near low high
  refine interval_from_bands (Nat.add_sub_of_le within) (by omega) ?_ low high
  intro index rest large count above below
  by_cases tiny : index ≤ 2
  · rw [blockCap_succ_of_le_two order rest tiny] at above
    exact (above.not_ge below).elim
  by_cases long : size + 7 ≤ 2 * order + 3 * index
  · rw [← count]
    exact wide_band (by omega) (by omega) (by omega) (by omega) above below
  by_cases middle : size + 19 ≤ 2 * order + 7 * index
  · rw [← count]
    exact seventh_band (by omega) (by omega) (by omega) (by omega) above below
  unfold Covered at known
  have fill : GapFilling order (size - 2 * order) (max 11 ((size - 2 * order + 25) / 7)) := by
    by_cases highOrder : 17 ≤ order
    · exact high_filling highOrder (by omega)
    by_cases lowOrder : order ≤ 6
    · exact low_filling (by omega) lowOrder (by omega)
    by_cases far : 2 * order + 11 * Sparse.rate order < size
    · exact Sparse.filling (by omega) (by omega) (by omega)
    apply Sparse.trial_filling (by omega) (by omega) (by omega)
    exact known.resolve_left lowOrder |>.resolve_left highOrder |>.resolve_left
      (by omega) |>.resolve_left far
  have result := band_of_gap (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) fill above below
  rwa [Nat.add_sub_of_le half] at result

theorem covered_spectrum (within : length ≤ size) (enough : order ≤ size)
    (known : Covered size (min order (size - order)) length) (start : ℤ) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums order points).card = goal ∧ (sums (size - order) points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ blockCap order (size - length) length := by
  apply spectrum_of_interval enough within
  by_cases half : 2 * order ≤ size
  · rw [min_eq_left (by omega)] at known
    exact covered_interval within half known
  intro low high
  rw [min_eq_right (by omega)] at known
  have same := blockCap_compl (m := length) (r := size - length) (h := order) (by omega)
  rw [Nat.add_sub_of_le within] at same
  obtain ⟨points, count, kept, result⟩ := covered_interval (goal := goal)
    within (by omega) known (by rwa [Nat.sub_sub_self enough, mul_comm]) (by rwa [same])
  have complement := card_sums_compl points (h := order) (by omega)
  rw [count, result] at complement
  exact ⟨points, count, kept, complement.symm⟩

theorem low_interval (within : length ≤ size) (enough : order ≤ size) (small : order ≤ 4)
    (low : order * (size - order) + 1 ≤ goal) (high : goal ≤ blockCap order (size - length) length) :
    ∃ points : Points, points.card = size ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  obtain ⟨points, count, kept, hits, _⟩ :=
    (covered_spectrum within enough (.inl (by omega)) 0).mpr ⟨low, high⟩
  exact ⟨points, count, by simpa only [block, zero_add] using kept, hits⟩

theorem covered_unrestricted (enough : order ≤ size)
    (known : Covered size (min order (size - order)) 0) :
    (∃ points : Points, points.card = size ∧ (sums order points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order := by
  constructor
  · rintro ⟨points, count, rfl⟩
    rw [← count]
    exact ⟨lower_bound order points (by omega), card_sums_le_choose ..⟩
  · rintro ⟨low, high⟩
    obtain ⟨points, count, _, result, _⟩ :=
      (covered_spectrum (length := 0) (Nat.zero_le size) enough known 0).mpr
        ⟨low, by rwa [Nat.sub_zero, blockCap_zero_right]⟩
    exact ⟨points, count, result⟩

theorem central_spectrum (within : length ≤ size) (enough : order ≤ size)
    (near : size ≤ 2 * min order (size - order) + 32) (start : ℤ) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums order points).card = goal ∧ (sums (size - order) points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ blockCap order (size - length) length :=
  covered_spectrum within enough (.inr (.inr (.inl (by omega)))) start

theorem central_unrestricted (enough : order ≤ size)
    (near : size ≤ 2 * min order (size - order) + 32) :
    (∃ points : Points, points.card = size ∧ (sums order points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order :=
  covered_unrestricted enough (.inr (.inr (.inl near)))

theorem covered_large (large : 270 ≤ size) : Covered size (min order (size - order)) length := by
  by_contra outside
  obtain ⟨first, last, mem⟩ := outside_covered outside
  have := Sparse.exception_size first last mem
  omega

theorem large_spectrum (within : length ≤ size) (enough : order ≤ size)
    (large : 270 ≤ size) (start : ℤ) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums order points).card = goal ∧ (sums (size - order) points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ blockCap order (size - length) length :=
  covered_spectrum within enough (covered_large large) start

theorem large_unrestricted (enough : order ≤ size) (large : 270 ≤ size) :
    (∃ points : Points, points.card = size ∧ (sums order points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order :=
  covered_unrestricted enough (covered_large large)

theorem high_spectrum (within : length ≤ size) (large : 17 ≤ min order (size - order))
    (start : ℤ) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums order points).card = goal ∧ (sums (size - order) points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ blockCap order (size - length) length :=
  covered_spectrum within (by omega) (.inr (.inl large)) start

theorem high_unrestricted (large : 17 ≤ min order (size - order)) :
    (∃ points : Points, points.card = size ∧ (sums order points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order :=
  covered_unrestricted (by omega) (.inr (.inl large))

theorem fifth_spectrum (within : length ≤ size) (enough : 5 ≤ size) (start : ℤ) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums 5 points).card = goal ∧ (sums (size - 5) points).card = goal) ↔
      5 * (size - 5) + 1 ≤ goal ∧ goal ≤ blockCap 5 (size - length) length :=
  covered_spectrum within enough (.inl (by omega)) start

theorem fifth_unrestricted (enough : 5 ≤ size) :
    (∃ points : Points, points.card = size ∧ (sums 5 points).card = goal) ↔
      5 * (size - 5) + 1 ≤ goal ∧ goal ≤ size.choose 5 :=
  covered_unrestricted enough (.inl (by omega))

theorem sixth_spectrum (within : length ≤ size) (enough : 6 ≤ size) (start : ℤ) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums 6 points).card = goal ∧ (sums (size - 6) points).card = goal) ↔
      6 * (size - 6) + 1 ≤ goal ∧ goal ≤ blockCap 6 (size - length) length :=
  covered_spectrum within enough (.inl (min_le_left ..)) start

theorem sixth_unrestricted (enough : 6 ≤ size) :
    (∃ points : Points, points.card = size ∧ (sums 6 points).card = goal) ↔
      6 * (size - 6) + 1 ≤ goal ∧ goal ≤ size.choose 6 :=
  covered_unrestricted enough (.inl (min_le_left ..))

theorem covered_forty_six (small : size ≤ 46) : Covered size (min order (size - order)) length := by
  unfold Covered
  omega

theorem covered_forty_five (small : size ≤ 45) : Covered size (min order (size - order)) length :=
  covered_forty_six (by omega)

theorem covered_forty_two (small : size ≤ 42) : Covered size (min order (size - order)) length :=
  covered_forty_five (by omega)

theorem covered_thirty_three (small : size ≤ 33) : Covered size (min order (size - order)) length :=
  covered_forty_two (by omega)

theorem covered_twenty (small : size ≤ 20) : Covered size (min order (size - order)) length :=
  covered_thirty_three (by omega)

end RestrictedSums.Chain
