module

public import RestrictedSums.CompactTail

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {mask weight amount order excess length : ℕ}

def initialMask (width : ℕ) := ((1 : ℕ) <<< width) - 1

theorem initial_bit (width index : ℕ) :
    (initialMask width).testBit index = decide (index < width) := by
  rw [initialMask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

def addBit (mask weight : ℕ) := mask ||| (mask <<< weight)

theorem addBit_sound (bit : (addBit mask weight).testBit amount = true) :
    ∃ digit rest, digit ≤ 1 ∧ mask.testBit rest = true ∧ amount = digit * weight + rest := by
  rw [addBit, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at bit
  rcases bit with old | ⟨large, old⟩
  · exact ⟨0, amount, by decide, old, by simp⟩
  · exact ⟨1, amount - weight, le_rfl, old, by omega⟩

def digitMask (values : ℕ → ℕ) (last : ℕ) : ℕ → ℕ
  | 0 => initialMask (last + 1)
  | rank + 1 =>
    let value := values (rank + 1)
    let tail := digitMask values last rank
    addBit (addBit (addBit tail value) (2 * value)) (4 * value)

theorem digitMask_sound {values : ℕ → ℕ} {last rank : ℕ}
    (bit : (digitMask values last rank).testBit amount = true) :
    Digits values last rank amount := by
  induction rank generalizing amount with
  | zero =>
    rw [digitMask, initial_bit, decide_eq_true_eq] at bit
    exact .final (by omega)
  | succ rank ih =>
    rw [digitMask] at bit
    obtain ⟨high, _, first, afterHigh, rfl⟩ := addBit_sound bit
    obtain ⟨middle, _, second, afterMiddle, rfl⟩ := addBit_sound afterHigh
    obtain ⟨low, rest, third, tail, rfl⟩ := addBit_sound afterMiddle
    convert Digits.step (digit := 4 * high + 2 * middle + low) (by omega) (ih tail) using 1
    ring

def seedPad (points : Points) (free order : ℕ) :=
  fastPad (fun degree => (sums degree points).card) free order

theorem seedPad_eq (points : Points) (free order : ℕ) :
    seedPad points free order = paddedCard points free order :=
  fastPad_eq (fun _ => rfl) free order

def seedMask (order excess top : ℕ) (points : Points) :=
  let extra := excess - points.card
  let upper := seedPad points (2 * order + extra) order
  if points.card ≤ excess ∧ upper ≤ top then
    digitMask (fun rank => seedPad points (2 * rank + extra) rank) (finalDigit extra)
      (order - 3) <<< (top - upper)
  else 0

def familyMask (order excess top : ℕ) : List Points → ℕ
  | [] => 0
  | points :: tail => seedMask order excess top points ||| familyMask order excess top tail

theorem familyMask_sound {family : List Points} {top : ℕ}
    (kept : ∀ points ∈ family, block length ⊆ points) (large : 3 ≤ order)
    (bit : (familyMask order excess top family).testBit amount = true) :
    ∃ points : Points, points.card = 2 * order + excess ∧ block length ⊆ points ∧
      (sums order points).card + amount = top := by
  induction family with
  | nil => simp [familyMask] at bit
  | cons base tail ih =>
    rw [familyMask, Nat.testBit_or, Bool.or_eq_true] at bit
    rcases bit with here | later
    · rw [seedMask] at here
      split at here
      · next allowed =>
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at here
        simp only [seedPad_eq] at here allowed
        obtain ⟨points, inside, number, result⟩ := compact_extension (base := base)
          (extra := excess - base.card) large (digitMask_sound here.2)
        exact ⟨points, by omega, (kept base List.mem_cons_self).trans inside, by omega⟩
      · simp at here
    exact ih (fun points member => kept points (List.mem_cons_of_mem _ member)) later

def fourSeeds : List Points :=
  [[], [-2], [-11, -7], [-11, 13], [-11, -9], [-11, -6, 9], [-12, 15], [-12, -8, 8]].map
    (fun outer : List ℤ => ([0, 1, 2, 3] ++ outer).toFinset)

theorem fourSeeds_keep : ∀ points ∈ fourSeeds, block 4 ⊆ points := by
  intro points member
  obtain ⟨outer, _, rfl⟩ := List.mem_map.mp member
  have inside : block 4 ⊆ ([0, 1, 2, 3] : List ℤ).toFinset := by decide +kernel
  rw [List.toFinset_append]
  exact inside.trans subset_union_left

def fourCheck (order excess : ℕ) :=
  let free := 2 * order + excess - 4
  let top := fastPad (blockValue 4) free order
  let bottom := fastPad (blockValue 5) (free - 1) order
  let band := initialMask (top - bottom)
  (familyMask order excess top fourSeeds &&& band) == band

theorem fourCheck_sound {remaining goal : ℕ} (large : 3 ≤ order)
    (count : 4 + (remaining + 1) = 2 * order + excess) (checked : fourCheck order excess = true)
    (above : blockCap order remaining 5 < goal) (below : goal ≤ blockCap order (remaining + 1) 4) :
    ∃ points : Points, points.card = 4 + (remaining + 1) ∧ block 4 ⊆ points ∧
      (sums order points).card = goal := by
  simp only [fourCheck, beq_iff_eq, show 2 * order + excess - 4 = remaining + 1 by omega,
    Nat.add_sub_cancel, fastPad_eq (blockValue_eq 4), fastPad_eq (blockValue_eq 5),
    block_padded] at checked
  have bit := congrArg (fun mask => mask.testBit (blockCap order (remaining + 1) 4 - goal)) checked
  simp only [Nat.testBit_and, initial_bit, decide_eq_true (show
    blockCap order (remaining + 1) 4 - goal <
      blockCap order (remaining + 1) 4 - blockCap order remaining 5 by omega), Bool.and_true] at bit
  obtain ⟨points, number, inside, result⟩ := familyMask_sound fourSeeds_keep large bit
  exact ⟨points, by omega, inside, by omega⟩

set_option maxHeartbeats 4000000 in
theorem four_checked : (List.range' 5 8).all
    (fun order => (List.range' 7 4).all (fourCheck order)) = true := by
  decide +kernel

end RestrictedSums.Chain
