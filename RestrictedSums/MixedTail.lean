module

public import RestrictedSums.SparseRows

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Mixed

open Polynomial

def left : List Entry := [
  (3, -3, -113, 1), (4, 2, 13, 4), (4, 2, 17, 5), (5, -1, -85, 5)]

def right : List Entry := [
  (2, 0, -7, 1), (4, -4, -14, 1), (4, -2, -10, 3), (4, 0, -10, 1),
  (4, 4, 7, 1), (5, 1, -8, 1)]

def options := Twin.products (Twin.leftEntries ++ Sparse.extraEntries ++ left)
  (fiveEntries ++ right)

abbrev Supply := Twin.Group 13 options

set_option maxHeartbeats 4000000 in
theorem entries : checkEntries octet left = true ∧ checkEntries five right = true := by
  decide +kernel

theorem supply : ∃ core, Supply core := by
  have first : checkEntries octet (Twin.leftEntries ++ Sparse.extraEntries ++ left) = true := by
    simp only [checkEntries, List.all_append, Bool.and_eq_true]
    exact ⟨⟨Twin.left_checked, Sparse.extra_checked⟩, entries.1⟩
  have second : checkEntries five (fiveEntries ++ right) = true := by
    rw [checkEntries, List.all_append, Bool.and_eq_true]
    exact ⟨five_checked, entries.2⟩
  exact Twin.group first second (by decide) (by decide)

set_option maxHeartbeats 5000000 in
theorem digits_checked : Twin.covers (Sparse.values options 8 2) 48 = true ∧
    Twin.covers (Sparse.values options 8 4) 72 = true := by decide +kernel

def digits (order degree : ℕ) :=
  if degree < 5 then 13 else if degree < order then 48 else 72

def Tail (core : Points) (order size degree : ℕ) (loss : ℕ[X]) :=
  ∃ count, Ready core size count loss ∧ (degree ≤ order → count + 9 = 2 * degree)

variable {core : Points} {order degree digit size : ℕ} {loss : ℕ[X]}

theorem tail_start (good : Supply core) (room : 2 * order + 8 ≤ size) (large : 5 ≤ order) :
    Tail core order size 5 0 := by
  have := good.1
  exact ⟨1, (Ready.seed good.2.1 (by omega)).free (by omega), fun _ => rfl⟩

theorem tail_next (good : Supply core) (room : 2 * order + 8 ≤ size)
    (large : 5 ≤ degree) (le : degree ≤ order)
    (prior : Tail core order size degree loss) (small : digit ≤ digits order degree) :
    Tail core order size (degree + 1) (loss + term size degree digit) := by
  obtain ⟨count, ready, position⟩ := prior
  have stage := position le
  rw [digits, ite_eq_right (by omega)] at small
  split at small
  · exact ⟨_, Sparse.build good ready (by omega) (by omega) (by omega)
      (by omega) (by decide) (by decide) (Twin.covered digits_checked.1 small), by omega⟩
  · exact ⟨_, Sparse.build good ready (by omega) (by omega) (by omega)
      (by omega) (by decide) (by decide) (Twin.covered digits_checked.2 small), by omega⟩

end RestrictedSums.Chain.Mixed
