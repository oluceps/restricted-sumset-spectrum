module

public import RestrictedSums.SmallCheck
public import RestrictedSums.PascalWindow

@[expose] public section

namespace RestrictedSums.Chain

def bridgeValues (points : List ℕ) (degree : ℕ) :=
  if degree ≤ points.length then
    BitSums.popcount ((RestrictedSums.row degree points).getD degree 0)
  else 0

def bridgeRadix : ℕ := 2 ^ 48

def bridgeCode (points : List ℕ) :=
  ((List.range (points.length + 1)).map fun degree =>
    bridgeValues points degree * bridgeRadix ^ degree).sum

def bridgePad (points : List ℕ) (free : ℕ) (degree : ℤ) : ℤ :=
  if degree < 0 then 0 else
    ((bridgeCode points * (1 + bridgeRadix) ^ free / bridgeRadix ^ degree.toNat % bridgeRadix : ℕ) : ℤ)

def bridgeMargin (pad : List ℕ → ℕ → ℤ → ℤ) (left right : List ℕ) (order excess : ℕ)
    (index : ℤ) :=
  let degree := (order : ℤ) + index
  let free := 2 * order + excess - left.length
  pad right (2 * order + excess - right.length) degree - pad left free degree +
    5 * pad left (free - 6) (degree - 3) + 17 * pad left (free - 8) (degree - 4) +
    17 * pad left (free - 10) (degree - 5)

def bridgeCheck (left right : List ℕ) :=
  decide (left.Nodup ∧ left.length ≤ 13 ∧ right.Nodup ∧ right.length ≤ 13) &&
    (List.range' 24 9).all fun excess =>
      windowCheck (bridgeMargin bridgePad left right 5 excess) (5 + excess)

def pathCheck (length : ℕ) (left : List ℕ) : List (List ℕ) → Bool
  | [] => bridgeCheck left (List.range (length + 1))
  | outer :: rest =>
    let right := outer ++ List.range length
    bridgeCheck left right && pathCheck length right rest

def bridgePath : ℕ → List (List ℕ)
  | 3 => [[4, 7, 12], [4, 8, 13, 18], [4, 8, 16, 21, 26]]
  | 4 => [[6, 10], [8, 12, 16], [9, 13, 18, 23], [10, 18, 23, 27], [6, 11, 15, 22]]
  | 5 => [[8], [8, 13], [10, 15, 20], [12, 17, 24, 31], [7, 12, 20, 39],
          [9, 15, 19, 29], [6, 11, 19, 36], [9, 14, 18, 27]]
  | 6 => [[10], [10, 16], [12, 18, 24], [9, 16], [10, 16, 23], [8, 18, 29],
          [9, 15, 21], [7, 17, 27], [7, 13, 21]]
  | 7 => [[12], [12, 19], [14, 22, 29], [11, 18, 35], [12, 19, 27], [10, 17, 32],
          [9, 21, 39], [9, 16, 29], [13, 24, 27], [8, 15, 26]]
  | 8 => [[14], [14, 22], [13, 26], [13, 21], [12, 25], [12, 20], [11, 24],
          [11, 19], [10, 23], [10, 18], [9, 22], [18, 20]]
  | 9 => [[16], [16, 25], [15, 28], [15, 24], [14, 27], [21, 27], [13, 24],
          [12, 27], [21, 25], [11, 24], [18, 21], [10, 20]]
  | 10 => [[19], [18], [18, 28], [17, 30], [16, 32], [24, 31], [15, 27], [19, 25],
           [21, 26], [23, 27], [12, 26], [11, 29], [20, 22]]
  | 11 => [[22], [20], [20, 32], [19, 34], [24, 33], [26, 34], [30, 37], [16],
           [16, 31], [15, 33], [24, 29], [14, 28], [30, 33], [12], [12, 31], [12, 23]]
  | _ => []

def pathAt (length : ℕ) := pathCheck length (List.range length) (bridgePath length)

set_option Elab.async false
set_option maxHeartbeats 20000000

theorem paths_three : (List.range' 3 2).all pathAt = true := by decide +kernel
theorem paths_five : pathAt 5 = true := by decide +kernel
theorem paths_six : pathAt 6 = true := by decide +kernel
theorem paths_seven : pathAt 7 = true := by decide +kernel
theorem paths_eight : pathAt 8 = true := by decide +kernel
theorem paths_nine : pathAt 9 = true := by decide +kernel
theorem paths_ten : pathAt 10 = true := by decide +kernel
theorem paths_eleven : pathAt 11 = true := by decide +kernel

theorem path_checked {length : ℕ} (lower : 3 ≤ length) (upper : length ≤ 11) :
    pathCheck length (List.range length) (bridgePath length) = true := by
  by_cases early : length ≤ 4
  · exact List.all_eq_true.mp paths_three _ (List.mem_range'_1.mpr (by omega))
  rcases (show length = 5 ∨ length = 6 ∨ length = 7 ∨ length = 8 ∨ length = 9 ∨
    length = 10 ∨ length = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paths_five
  · exact paths_six
  · exact paths_seven
  · exact paths_eight
  · exact paths_nine
  · exact paths_ten
  · exact paths_eleven

end RestrictedSums.Chain
