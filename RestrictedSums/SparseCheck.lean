module

public import RestrictedSums.SparseFill

@[expose] public section

namespace RestrictedSums.Chain.Sparse

def count (order excess : ℕ) :=
  (2 * order + excess - max 11 ((excess + 25) / 7)) / need order

def denominator (copies : ℕ) :=
  if copies = 1 then 1 else (2 * copies * (2 * copies * (2 * copies))) / ((copies - 1) * 10)

def payment (copies : ℕ) :=
  if copies = 1 then 1 else denominator copies - 1

def trial (order excess : ℕ) : Bool :=
  let copies := count order excess
  let den := denominator copies
  let pay := payment copies
  decide (0 < copies) && decide (0 < den) &&
    (List.range (order - 2)).all fun index =>
      let degree := index + 3
      let rank := order - degree
      decide (den * (excess + 4 * rank + 2) ≤ (rank + 1) * (den + copies * (digits order degree * pay)))

variable {order excess copies : ℕ}

theorem discount (many : 0 < copies) (pos : 0 < denominator copies) :
    Rows.Discount copies (denominator copies) (payment copies) := by
  by_cases single : copies = 1
  · exact .inl ⟨single, by simp [payment, denominator, single]⟩
  refine .inr ⟨by omega, by rw [payment, ite_eq_right single]; omega, ?_⟩
  rw [denominator, ite_eq_right single, mul_comm]
  exact Nat.mul_div_le ..

theorem trial_filling (large : 7 ≤ order) (small : order ≤ 16) (far : 33 ≤ excess)
    (check : trial order excess = true) :
    GapFilling order excess (max 11 ((excess + 25) / 7)) := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at check
  refine fill_scaled large small far check.1.1 check.1.2 (discount check.1.1 check.1.2) ?_ ?_
  · rw [mul_comm]
    exact Nat.mul_div_le ..
  intro degree start le
  have accepted := List.all_eq_true.mp check.2 (degree - 3) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel start, decide_eq_true_eq] at accepted

def exceptions (order : ℕ) :=
  (List.range' 33 (11 * rate order - 32)).filter fun excess => !trial order excess

theorem mem_exceptions : excess ∈ exceptions order ↔
    33 ≤ excess ∧ excess ≤ 11 * rate order ∧ trial order excess = false := by
  simp only [exceptions, List.mem_filter, List.mem_range', one_mul, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨index, lt, rfl⟩, test⟩
    exact ⟨by omega, by omega, test⟩
  rintro ⟨low, high, test⟩
  exact ⟨⟨excess - 33, by omega, by omega⟩, test⟩

def report (order : ℕ) :=
  let remaining := exceptions order
  (remaining.length, remaining.all fun excess => decide (2 * order + excess ≤ 269))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checked_reports : (List.range' 7 10).map report =
    [(128, true), (54, true), (32, true), (28, true), (27, true),
      (27, true), (24, true), (20, true), (17, true), (15, true)] := by
  decide +kernel

theorem exception_size (large : 7 ≤ order) (small : order ≤ 16)
    (mem : excess ∈ exceptions order) : 2 * order + excess ≤ 269 := by
  have inside : order ∈ List.range' 7 10 := List.mem_range'.mpr ⟨order - 7, by omega, by omega⟩
  have found := List.mem_map_of_mem (f := report) inside
  have ok : ((List.range' 7 10).map report).all Prod.snd = true := by
    rw [checked_reports]
    decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok _ found) _ mem)

end RestrictedSums.Chain.Sparse
