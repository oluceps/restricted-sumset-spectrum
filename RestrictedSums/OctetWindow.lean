module

public import RestrictedSums.Octet
public import RestrictedSums.PascalWindow

@[expose] public section

namespace RestrictedSums.Chain

variable {length order excess free : ℕ}

def octetRow (length order free : ℕ) (index : ℤ) :=
  let degree := (order : ℤ) + index
  let values := movingValue length (length + 1)
  6 * signedPad values (free - 6) (degree - 3) +
    14 * signedPad values (free - 8) (degree - 4) +
    14 * signedPad values (free - 10) (degree - 5) -
    signedPad (flag length 0 0) free degree

theorem octetRow_pair (enough : 10 ≤ free) (length order : ℕ) :
    octetRow length (order + 1) (free + 2) = smooth (octetRow length order free) := by
  funext index
  simp only [smooth, octetRow, Nat.cast_add, Nat.cast_one]
  rw [show free + 2 - 6 = free - 6 + 2 by omega, show free + 2 - 8 = free - 8 + 2 by omega,
    show free + 2 - 10 = free - 10 + 2 by omega,
    show (order : ℤ) + 1 + index = order + index + 1 by omega,
    show (order : ℤ) + index + 1 - 3 = order + index - 3 + 1 by omega,
    show (order : ℤ) + index + 1 - 4 = order + index - 4 + 1 by omega,
    show (order : ℤ) + index + 1 - 5 = order + index - 5 + 1 by omega,
    signedPad_pair, signedPad_pair, signedPad_pair, signedPad_pair]
  simp only [← add_sub_assoc, ← add_assoc, sub_right_comm ((order : ℤ) + index) 1,
    add_sub_right_comm ((order : ℤ) + index) 1]
  ring

theorem octetRow_support (enough : 10 ≤ free) (count : length + 1 + free = 2 * order + excess)
    (index : ℤ) (outside : ((order + excess : ℕ) : ℤ) < |index|) :
    octetRow length order free index = 0 := by
  have moving : ∀ degree > length + 1, movingValue length (length + 1) degree = 0 := by
    intro degree large
    cases degree with
    | zero => omega
    | succ prev =>
      rw [movingValue, blockValue, blockValue, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  have gap : ∀ degree > length, flag length 0 0 degree = 0 := by
    intro degree large
    simp [flag, depth, not_le.mpr large]
  rw [lt_abs] at outside
  simp only [octetRow]
  rw [signedPad_end moving _ _ (by omega), signedPad_end moving _ _ (by omega),
    signedPad_end moving _ _ (by omega), signedPad_end gap _ _ (by omega)]
  norm_num

def octetStart (excess : ℕ) := if excess ≤ 14 then 5 else if excess ≤ 18 then 6 else 7

def octetCheck (excess length : ℕ) :=
  let order := octetStart excess
  let free := 2 * order + excess - (length + 1)
  windowCheck (octetRow length order free) (order + excess)

set_option maxHeartbeats 8000000 in
theorem octet_windows_checked : (List.range' 11 13).all
    (fun excess => (List.range' 3 6).all (octetCheck excess)) = true := by
  decide +kernel

theorem octet_windows (long : 3 ≤ length) (short : length ≤ 8)
    (low : 11 ≤ excess) (high : excess ≤ 23) (large : octetStart excess ≤ order)
    (count : length + 1 + free = 2 * order + excess) (radius : ℕ) :
    0 ≤ window (octetRow length order free) radius := by
  have initial : 5 ≤ octetStart excess := by unfold octetStart; split_ifs <;> omega
  induction large generalizing free radius with
  | refl =>
    have first := List.all_eq_true.mp octet_windows_checked excess (List.mem_range'_1.mpr (by omega))
    have check := List.all_eq_true.mp first length (List.mem_range'_1.mpr (by omega))
    rw [octetCheck, show 2 * octetStart excess + excess - (length + 1) = free by omega] at check
    exact windowCheck_sound (octetRow_support (by omega) count) check radius
  | @step prev above ih =>
    have prior : 5 ≤ prev := initial.trans above
    have enough : 10 ≤ free - 2 := by omega
    rw [show free = (free - 2) + 2 by omega, octetRow_pair enough]
    exact window_stable (ih (by omega)) radius

theorem octet_jump (long : 3 ≤ length) (short : length ≤ 8)
    (low : 11 ≤ excess) (high : excess ≤ 23) (large : octetStart excess ≤ order)
    (count : length + 1 + free = 2 * order + excess) :
    let values := movingValue length (length + 1)
    jump (row length 0) free order ≤ 6 * fastPad values (free - 6) (order - 3) +
      14 * fastPad values (free - 8) (order - 4) + 14 * fastPad values (free - 10) (order - 5) := by
  have lower : 5 ≤ order := by unfold octetStart at large; split_ifs at large <;> omega
  have bound := octet_windows long short low high large count 0
  simp only [window, octetRow, add_zero, signedPad, ite_eq_right (show ¬(order : ℤ) - 3 < 0 by omega),
    ite_eq_right (show ¬(order : ℤ) - 4 < 0 by omega), ite_eq_right (show ¬(order : ℤ) - 5 < 0 by omega),
    ite_eq_right (show ¬(order : ℤ) < 0 by omega), Int.toNat_natCast,
    show ((order : ℤ) - 3).toNat = order - 3 by omega,
    show ((order : ℤ) - 4).toNat = order - 4 by omega,
    show ((order : ℤ) - 5).toNat = order - 5 by omega] at bound
  dsimp only
  change fastPad (flag length 0 0) free order ≤ _
  omega

end RestrictedSums.Chain
