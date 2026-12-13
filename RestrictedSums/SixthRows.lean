module

public import RestrictedSums.FifthRows

@[expose] public section

namespace RestrictedSums.Chain.Sixth

open Fifth

abbrev Coefficients := ℤ × ℤ × ℤ

def coefficients (digit : ℕ) (items : List ℕ) : Coefficients :=
  let fourth := 1001 - (paddedSize items 4 : ℤ) - 8 * digit
  let fifth := 2002 - (paddedSize items 5 : ℤ) - 28 * digit - 6 * fourth
  let sixth := 3003 - (paddedSize items 6 : ℤ) - 56 * digit - 15 * fourth - 4 * fifth
  (fourth, 10 * fourth + fifth, sixth)

def inspectRow (digit : ℕ) : List (List ℕ) → Coefficients → Bool
  | [], high => decide (34 ≤ high.1 ∧ 365 ≤ high.2.1 ∧ -64 ≤ high.2.2)
  | items :: rest, high =>
    let next := coefficients digit items
    decide (next.1 ≤ high.1 ∧ next.2.1 ≤ high.2.1 ∧ next.2.2 ≤ high.2.2) &&
      inspectRow digit rest (next.1 + 7, next.2.1 + 92, next.2.2 + 17)

def inspect (digit : ℕ) := inspectRow digit (rows.getD digit []) (0, 0, 0)

set_option maxHeartbeats 30000000 in
theorem checked : (List.range 26).all inspect = true := by
  iterate 26
    apply all_range_step
    · decide +kernel
  rfl

end RestrictedSums.Chain.Sixth
