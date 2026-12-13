module

public import RestrictedSums.TwinDigits

@[expose] public section

namespace RestrictedSums.Chain.Sparse

def four : List ℤ := [0, 1, 2, 4]

def extraEntries : List Entry := [(4, 2, 1, 3), (6, -2, -104, 5)]

def fourEntries : List Entry := [
  (0, 0, 0, 1), (1, -1, -4, 1), (2, 0, -4, 1), (2, 0, -2, 2),
  (3, -3, -7, 1), (3, -1, -3, 3), (3, 1, 3, 3), (4, 0, -5, 1)]

set_option maxHeartbeats 3000000 in
theorem extra_checked : checkEntries octet extraEntries = true := by decide +kernel

theorem four_checked : checkEntries four fourEntries = true := by decide +kernel

def options := Twin.products (Twin.leftEntries ++ extraEntries) fourEntries
def Supply := Twin.Group 12 options

theorem supply : ∃ core, Supply core := by
  have left : checkEntries octet (Twin.leftEntries ++ extraEntries) = true := by
    rw [checkEntries, List.all_append, Bool.and_eq_true]
    exact ⟨Twin.left_checked, extra_checked⟩
  exact Twin.group left four_checked (by decide) (by decide)

def values (table : ℕ → List ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | width, count + 1 =>
    (Twin.sumsOf (table width) (values table (width - 1) count)).eraseDups

def peak (order : ℕ) := min (order - 1) 8
def width (order degree : ℕ) := min (degree + 1) (peak order)

def steps (order degree : ℕ) :=
  if degree + 1 < peak order then 1 else if degree < order then 2 else if order = 8 then 3 else 4

def digits (order degree : ℕ) :=
  if degree + 1 < peak order then
    if degree = 3 then 6 else if degree ≤ 5 then 8 else 10
  else if order = 7 then
    if degree < order then 16 else 29
  else if order = 8 then
    if degree < order then 24 else 34
  else if degree < order then 32 else 60

def rate (order : ℕ) := max 28 (3 * order + 6)

def checkStep (order degree : ℕ) : Bool :=
  let top := digits order degree
  let rank := order - degree
  Twin.covers (values options (width order degree) (steps order degree)) top &&
    decide (top ≤ 8 * 2 ^ (degree - 4)) &&
    decide (100 * (12 * rate order + 4 * rank + 2) ≤ (rank + 1) * (100 + 12 * (top * 99)))

set_option maxHeartbeats 6000000 in
theorem checked : (List.range 10).all (fun index =>
    (List.range (index + 5)).all (fun degree => checkStep (index + 7) (degree + 3))) = true := by
  decide +kernel

variable {order degree : ℕ}

theorem data_at (large : 7 ≤ order) (small : order ≤ 16)
    (start : 3 ≤ degree) (within : degree ≤ order) :
    (Twin.covers (values options (width order degree) (steps order degree)) (digits order degree) = true ∧
      digits order degree ≤ 8 * 2 ^ (degree - 4)) ∧
    100 * (12 * rate order + 4 * (order - degree) + 2) ≤
      (order - degree + 1) * (100 + 12 * (digits order degree * 99)) := by
  have result := List.all_eq_true.mp (List.all_eq_true.mp checked (order - 7)
    (List.mem_range.mpr (by omega))) (degree - 3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel large, Nat.sub_add_cancel start] at result
  simpa only [checkStep, Bool.and_eq_true, decide_eq_true_eq] using result

end RestrictedSums.Chain.Sparse
