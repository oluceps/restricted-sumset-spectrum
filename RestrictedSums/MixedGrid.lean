module

public import RestrictedSums.SmallCheck
public import RestrictedSums.ChainPair
import RestrictedSums.Bounds
import Lean.Elab.Tactic.Basic

@[expose] public section

namespace RestrictedSums.Chain.Mixed

open Finset Polynomial

def grid : List (List ℕ) := by
  run_tac do
    let source := include_str ".."/"data"/"mixed_grid.txt"
    let data := (source.trimAscii.toString.splitOn "\n").map fun line =>
      (line.splitOn " ").map String.toNat!
    Lean.Elab.Tactic.closeMainGoal `grid (Lean.toExpr data)

def sample (third fourth : ℕ) := grid.getD (14 * third + fourth) []

def adjustment (degree third fourth : ℕ) :=
  (if 3 ≤ degree then third * Nat.choose 5 (degree - 3) else 0) +
    (if 4 ≤ degree then fourth * Nat.choose 3 (degree - 4) else 0)

def gridCheck (third fourth : ℕ) : Bool :=
  let items := sample third fourth
  decide (items.Nodup ∧ items.length = 11) &&
    (List.range 12).all fun degree =>
      let index := min degree (11 - degree)
      decide (BitSums.popcount ((row 5 items).getD index 0) +
        adjustment degree third fourth = Nat.choose 11 degree)

set_option maxHeartbeats 40000000 in
theorem grid_checked : (List.range 14).all (fun third =>
    (List.range 14).all (gridCheck third)) = true := by
  iterate 14
    apply all_range_step
    · decide +kernel
  rfl

theorem starter : Starter 11 13 := by
  refine ⟨by decide, ?_⟩
  intro third fourth first second
  have checked := List.all_eq_true.mp
    (List.all_eq_true.mp grid_checked third (List.mem_range.mpr (by omega))) fourth
    (List.mem_range.mpr (by omega))
  simp only [gridCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨distinct, length⟩, checked⟩ := checked
  let points := (sample third fourth).toFinset.image Int.ofNat
  have size : points.card = 11 := by
    unfold points
    rw [card_image_of_injective _ Int.ofNat_injective, List.toFinset_card_of_nodup distinct, length]
  refine ⟨points, size, ?_⟩
  ext degree
  have counts : (sums degree points).card + adjustment degree third fourth = Nat.choose 11 degree := by
    by_cases small : degree < 12
    · have eq := of_decide_eq_true (List.all_eq_true.mp checked degree (List.mem_range.mpr small))
      rw [row_card_of_le distinct (show min degree (11 - degree) ≤ 5 by omega)] at eq
      by_cases half : degree ≤ 11 - degree
      · rwa [min_eq_left half] at eq
      have same := card_sums_compl points (h := degree) (by omega)
      rw [size] at same
      rw [min_eq_right (by omega)] at eq
      rwa [← same]
    simp [card_sums_of_lt (show points.card < degree by omega), adjustment,
      Nat.choose_eq_zero_of_lt (show 11 < degree by omega),
      Nat.choose_eq_zero_of_lt (show 5 < degree - 3 by omega),
      Nat.choose_eq_zero_of_lt (show 3 < degree - 4 by omega)]
  have coeff (index digit : ℕ) : (term 11 index digit).coeff degree =
      if index ≤ degree then digit * Nat.choose (11 - 2 * index) (degree - index) else 0 := by
    rw [term, mul_right_comm, coeff_mul_X_pow', coeff_C_mul, coeff_one_add_X_pow, Nat.cast_id]
  rw [coeff_one_add_X_pow, Nat.cast_id, coeff_add, coeff_add, coeff_series, coeff, coeff]
  exact counts.symm

end RestrictedSums.Chain.Mixed
