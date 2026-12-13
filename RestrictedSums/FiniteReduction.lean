module

public import RestrictedSums.GapReduction

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

def remainingPairs : Finset (Σ _ : ℕ, ℕ) :=
  (List.range' 7 10).toFinset.sigma fun order => (Sparse.exceptions order).toFinset

theorem remaining_count : remainingPairs.card = 372 := by
  have count (order : ℕ) :
      (Sparse.exceptions order).toFinset.card = (Sparse.report order).1 :=
    List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_range' ..))
  rw [remainingPairs, card_sigma, List.sum_toFinset _ (List.nodup_range' ..)]
  simp only [count]
  change ((List.range' 7 10).map (Prod.fst ∘ Sparse.report)).sum = 372
  rw [← List.map_map, Sparse.checked_reports]
  decide

theorem remaining_iff (order excess : ℕ) :
    ⟨order, excess⟩ ∈ remainingPairs ↔ ¬ Covered (2 * order + excess) order 0 := by
  have bounds : order ∈ List.range' 7 10 ↔ 7 ≤ order ∧ order ≤ 16 := by
    simp only [List.mem_range', one_mul]
    constructor
    · rintro ⟨index, lt, rfl⟩; omega
    exact fun _ => ⟨order - 7, by omega, by omega⟩
  simp only [remainingPairs, mem_sigma, List.mem_toFinset, bounds, Sparse.mem_exceptions,
    Covered, Nat.add_sub_cancel_left, Bool.eq_false_iff, not_or]
  constructor
  · rintro ⟨⟨_, _⟩, _, _, check⟩
    exact ⟨by omega, by omega, by omega, by omega, check⟩
  rintro ⟨_, _, _, _, check⟩
  exact ⟨⟨by omega, by omega⟩, by omega, by omega, check⟩

def IntegerProblem : Prop :=
  ∀ size order goal : ℕ, order ≤ size →
    order * (size - order) + 1 ≤ goal → goal ≤ size.choose order →
      ∃ points : Points, points.card = size ∧ (sums order points).card = goal

def FiniteProblem : Prop :=
  ∀ order excess : ℕ, ⟨order, excess⟩ ∈ remainingPairs →
    ∀ goal ∈ Icc (order * (order + excess) + 1) ((2 * order + excess).choose order),
      ∃ points : Points, points.card = 2 * order + excess ∧ (sums order points).card = goal

theorem integer_iff_finite : IntegerProblem ↔ FiniteProblem := by
  constructor
  · intro all size excess _ goal mem
    obtain ⟨low, high⟩ := mem_Icc.mp mem
    exact all _ _ _ (by omega) (by rwa [show 2 * size + excess - size = size + excess by omega]) high
  intro finite size order goal enough low high
  have attain (degree : ℕ) (half : 2 * degree ≤ size)
      (start : degree * (size - degree) + 1 ≤ goal) (stop : goal ≤ size.choose degree) :
      ∃ points : Points, points.card = size ∧ (sums degree points).card = goal := by
    by_cases known : Covered size degree 0
    · have covered : Covered size (min degree (size - degree)) 0 := by
        rwa [min_eq_left (by omega)]
      exact (covered_unrestricted (by omega) covered).mpr ⟨start, stop⟩
    have mem := (remaining_iff degree (size - 2 * degree)).mpr (by rwa [Nat.add_sub_of_le half])
    have targets : goal ∈ Icc (degree * (degree + (size - 2 * degree)) + 1)
        ((2 * degree + (size - 2 * degree)).choose degree) := by
      rw [Nat.add_sub_of_le half, show degree + (size - 2 * degree) = size - degree by omega]
      exact mem_Icc.mpr ⟨start, stop⟩
    simpa only [Nat.add_sub_of_le half] using finite _ _ mem goal targets
  by_cases half : 2 * order ≤ size
  · exact attain order half low high
  obtain ⟨points, count, result⟩ := attain (size - order) (by omega)
    (by rwa [Nat.sub_sub_self enough, mul_comm]) (by rwa [Nat.choose_symm enough])
  have complement := card_sums_compl points (h := order) (by omega)
  rw [count, result] at complement
  exact ⟨points, count, complement.symm⟩

theorem finite_of_gaps (fill : RemainingGaps) : FiniteProblem := by
  apply integer_iff_finite.mp
  intro size order goal enough low high
  exact (unrestricted_of_gaps fill enough).mpr ⟨low, high⟩

end RestrictedSums.Chain
