module

public import RestrictedSums.SmallCheck
public import RestrictedSums.ChainBands
import Lean.Elab.Tactic.Basic

@[expose] public section

namespace RestrictedSums.Chain.Fifth

def rows : List (List (List ℕ)) := by
  run_tac do
    let source := include_str ".."/"data"/"fifth_rows.txt"
    let data := (source.trimAscii.toString.splitOn "\n").map fun line =>
      (line.splitOn "|").map fun group => (group.splitOn " ").map String.toNat!
    Lean.Elab.Tactic.closeMainGoal `rows (Lean.toExpr data)

def paddedSize (items : List ℕ) :=
  fastPad (fun degree => BitSums.popcount
    ((RestrictedSums.row degree items).getD degree 0)) (14 - items.length)

def correction (digit : ℕ) (items : List ℕ) : ℤ × ℤ :=
  let slope := 1001 - (paddedSize items 4 : ℤ) - 8 * digit
  (slope, 2002 - (paddedSize items 5 : ℤ) - 28 * digit + 29 * slope)

def rowCheck (digit : ℕ) : List (List ℕ) → ℤ × ℤ → ℤ → Bool
  | [], prev, _ => decide (29 ≤ prev.1 ∧ 29 * 35 ≤ prev.2)
  | items :: rest, prev, gap =>
    let next := correction digit items
    decide (items.Nodup ∧ items.length ≤ 14 ∧ paddedSize items 2 = 91 ∧
      paddedSize items 3 + digit = 364 ∧ next.1 ≤ prev.1 + gap ∧ next.2 ≤ prev.2 + 35 * gap) &&
      rowCheck digit rest next 7

def check (digit : ℕ) := rowCheck digit (rows.getD digit []) (0, 0) 0

set_option Elab.async false
set_option maxHeartbeats 20000000

theorem checked : (List.range 26).all check = true := by
  iterate 26
    apply all_range_step
    · decide +kernel
  rfl

end RestrictedSums.Chain.Fifth
