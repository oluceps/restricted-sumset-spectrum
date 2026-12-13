module

public import RestrictedSums.CentralSpectrum

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {order excess length free limit size goal : ℕ}

def LongerBands (order excess limit : ℕ) : Prop :=
  ∀ length free goal : ℕ, limit ≤ length → 3 * length ≤ excess + 6 →
    length + (free + 1) = 2 * order + excess →
    blockCap order free (length + 1) < goal → goal ≤ blockCap order (free + 1) length →
    ∃ points : Points, points.card = 2 * order + excess ∧ block length ⊆ points ∧
      (sums order points).card = goal

def GapPlan (order excess : ℕ) : Prop :=
  ∃ limit, 11 ≤ limit ∧ limit ≤ excess ∧ GapFilling order excess limit ∧
    LongerBands order excess limit

theorem plan_of_third (far : 33 ≤ excess) (fill : GapFilling order excess ((excess + 9) / 3)) :
    GapPlan order excess := by
  refine ⟨_, by omega, by omega, fill, ?_⟩
  intro length free goal long short
  omega

theorem plan_of_seventh (large : 5 ≤ order) (far : 33 ≤ excess)
    (fill : GapFilling order excess (max 11 ((excess + 25) / 7))) :
    GapPlan order excess := by
  refine ⟨_, by omega, by omega, fill, ?_⟩
  intro length free goal long short count above below
  rw [← count]
  exact seventh_band (by omega) large (by omega) (by omega) above below

def RemainingGaps : Prop :=
  ∀ order excess : ℕ, 7 ≤ order → order ≤ 16 → excess ∈ Sparse.exceptions order →
    GapPlan order excess

theorem gaps_of_filling (fill : ∀ order excess : ℕ, 7 ≤ order → order ≤ 16 →
    excess ∈ Sparse.exceptions order → GapFilling order excess (max 11 ((excess + 25) / 7))) :
    RemainingGaps := by
  intro order excess large small mem
  exact plan_of_seventh (by omega) (Sparse.mem_exceptions.mp mem).1 (fill order excess large small mem)

theorem interval_of_gaps (fill : RemainingGaps) (half : 2 * order ≤ size)
    (within : length ≤ size) (low : order * (size - order) + 1 ≤ goal)
    (high : goal ≤ blockCap order (size - length) length) :
    ∃ points : Points, points.card = size ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  by_cases known : Covered size order length
  · exact covered_interval within half known low high
  obtain ⟨large, small, mem⟩ := outside_covered known
  have far := (Sparse.mem_exceptions.mp mem).1
  obtain ⟨limit, enough, fits, tails, bands⟩ := fill order (size - 2 * order) large small mem
  refine exists_of_bands (by omega : order ≤ size) ?_ (Nat.add_sub_of_le within) low high
  intro index rest target count above below
  by_cases tiny : index ≤ 2
  · rw [blockCap_succ_of_le_two order rest tiny] at above
    exact (above.not_ge below).elim
  by_cases long : size + 7 ≤ 2 * order + 3 * index
  · rw [← count]
    exact wide_band (by omega) (by omega) (by omega) (by omega) above below
  by_cases middle : limit ≤ index
  · have result := bands index rest target middle (by omega) (by omega) above below
    rwa [Nat.add_sub_of_le half] at result
  have result := band_of_gap (by omega) (by omega) (by omega) (by omega) fits
    (by omega) tails above below
  rwa [Nat.add_sub_of_le half] at result

theorem unrestricted_of_gaps (fill : RemainingGaps) (enough : order ≤ size) :
    (∃ points : Points, points.card = size ∧ (sums order points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order := by
  constructor
  · rintro ⟨points, count, rfl⟩
    rw [← count]
    exact ⟨lower_bound order points (by omega), card_sums_le_choose ..⟩
  rintro ⟨low, high⟩
  have attain (degree : ℕ) (half : 2 * degree ≤ size)
      (start : degree * (size - degree) + 1 ≤ goal) (stop : goal ≤ size.choose degree) :=
    interval_of_gaps fill half (Nat.zero_le size) start (by rwa [Nat.sub_zero, blockCap_zero_right])
  by_cases half : 2 * order ≤ size
  · obtain ⟨points, number, _, result⟩ := attain order half low high
    exact ⟨points, number, result⟩
  obtain ⟨points, number, _, result⟩ := attain (size - order) (by omega)
    (by rwa [Nat.sub_sub_self enough, mul_comm]) (by rwa [Nat.choose_symm enough])
  have complement := card_sums_compl points (h := order) (by omega)
  rw [number, result] at complement
  exact ⟨points, number, complement.symm⟩

end RestrictedSums.Chain
