module

public import RestrictedSums.FiniteReduction
public import RestrictedSums.MixedFill

@[expose] public section

noncomputable section

namespace RestrictedSums

open Finset Chain

theorem Chain.remaining_gaps : RemainingGaps :=
  gaps_of_filling fun _ _ large small mem => Mixed.filling large small mem

theorem Chain.finite_problem : FiniteProblem :=
  finite_of_gaps remaining_gaps

theorem integer_problem : IntegerProblem :=
  integer_iff_finite.mpr finite_problem

theorem full_spectrum (order size goal : ℕ) (enough : order ≤ size) :
    (∃ points : Finset ℤ, points.card = size ∧ (sums order points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ size.choose order :=
  unrestricted_of_gaps remaining_gaps enough

theorem full_block_spectrum (order size length goal : ℕ) (start : ℤ)
    (enough : order ≤ size) (within : length ≤ size) :
    (∃ points : Finset ℤ, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums order points).card = goal ∧ (sums (size - order) points).card = goal) ↔
      order * (size - order) + 1 ≤ goal ∧ goal ≤ blockCap order (size - length) length := by
  apply spectrum_of_interval enough within
  intro low high
  by_cases half : 2 * order ≤ size
  · exact interval_of_gaps remaining_gaps half within low high
  have same := blockCap_compl (m := length) (r := size - length) (h := order) (by omega)
  rw [Nat.add_sub_of_le within] at same
  obtain ⟨points, count, kept, result⟩ := interval_of_gaps (goal := goal)
    remaining_gaps (show 2 * (size - order) ≤ size by omega) within
    (by rwa [Nat.sub_sub_self enough, mul_comm]) (by rwa [same])
  have complement := card_sums_compl points (h := order) (by omega)
  rw [count, result] at complement
  exact ⟨points, count, kept, complement.symm⟩

end RestrictedSums
