module

public import RestrictedSums.BinaryCounter
public import RestrictedSums.Octet

@[expose] public section

namespace RestrictedSums.Chain.Binary

variable {first second : List ℤ} {scale offset factor shift : ℤ}

theorem separate {left right next last bound : ℤ}
    (small : |left| ≤ bound) (fits : |next| ≤ bound)
    (same : left + (2 * bound + 1) * right = next + (2 * bound + 1) * last) :
    left = next ∧ right = last := by
  have positive : 0 ≤ 2 * bound + 1 := by have := abs_nonneg left; omega
  rw [abs_le] at small fits
  rcases lt_trichotomy right last with less | equal | more
  · have := mul_le_mul_of_nonneg_left (show right + 1 ≤ last by omega) positive
    rw [mul_add, mul_one] at this
    omega
  · rw [equal] at same
    exact ⟨by omega, equal⟩
  · have := mul_le_mul_of_nonneg_left (show last + 1 ≤ right by omega) positive
    rw [mul_add, mul_one] at this
    omega

theorem pack (first second : List ℤ) :
    ∃ offset factor shift, Packed first second 1 offset factor shift := by
  let radix := 2 * radius first + 1
  let middle := 2 * (first.length : ℤ) + 1
  let high := 2 * radius second + 1
  refine ⟨radix, radix * middle, radix * middle * high, ?_⟩
  intro left value right other next actual last final firstFit secondFit thirdFit fourthFit same
  simp only [one_mul, mul_assoc, add_assoc, ← mul_add] at same
  obtain ⟨valEq, rest⟩ := separate firstFit.2 thirdFit.2 same
  obtain ⟨leftEq, rest⟩ := separate firstFit.1 thirdFit.1 rest
  obtain ⟨finalEq, rightEq⟩ := separate secondFit.2 fourthFit.2 rest
  exact ⟨leftEq, valEq, rightEq, finalEq⟩

theorem packed_zero (packed : Packed first second scale offset factor shift)
    (left : widths first 0 0 = [0]) (right : widths second 0 0 = [0]) :
    widths (joinGroups first second scale offset factor shift) 0 0 = [0] := by
  have result := packed_widths packed (left := (0, 0, 0, 1)) (right := (0, 0, 0, 1))
    left right (by decide) (by decide) 0
  simpa [encode] using result

def spacers : List ℤ := [1, 3, 9, 27, 81, 243, 729]

def extraEntries : List Entry := [
  (0, 0, 0, 1), (4, 0, 19, 6), (5, -1, -75, 7), (5, -1, -53, 8),
  (7, -3, -130, 1), (8, 0, -112, 1), (8, 4, -52, 1)]

def spacerEntries : List Entry := [
  (0, 0, 0, 1), (1, -1, -729, 1), (1, 1, 1, 1), (2, -2, -972, 1),
  (2, 0, -728, 1), (3, -3, -1053, 1), (3, 1, -725, 1), (4, -2, -1052, 1),
  (4, 0, -968, 1), (5, -3, -1079, 1), (5, 1, -959, 1), (6, -6, -1092, 1),
  (6, -2, -1076, 1), (6, 0, -1040, 1), (7, -3, -1085, 1), (7, 1, -1013, 1)]

set_option maxHeartbeats 4000000 in
theorem extra_checked : checkEntries octet extraEntries = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem spacer_checked : checkEntries spacers spacerEntries = true := by decide +kernel

def top (width : ℕ) := if width = 4 then 6 else if 5 ≤ width ∧ width ≤ 12 then 8 else 1

def hasPair (width digit : ℕ) : Bool :=
  (octetTable ++ extraEntries).any fun left => spacerEntries.any fun right =>
    left.1 + right.1 == width && left.2.1 + right.2.1 == balanceFor width &&
      left.2.2.2 * right.2.2.2 == digit

set_option maxHeartbeats 4000000 in
theorem pairs_checked : (List.range 15).all (fun index =>
    (List.range (top (index + 1))).all (fun digit => hasPair (index + 1) (digit + 1))) = true := by
  decide +kernel

theorem starter :
    ∃ points : List ℤ, points.length = 15 ∧ widths points 0 0 = [0] ∧
      ∀ width digit : ℕ, 1 ≤ width → width ≤ 15 → 1 ≤ digit → digit ≤ top width →
        ∃ value, widths points (balanceFor width) value = List.replicate digit width := by
  obtain ⟨offset, factor, shift, packed⟩ := pack octet spacers
  have zero := packed_zero packed
    (valid_of_check extra_checked (entry := (0, 0, 0, 1)) List.mem_cons_self)
    (valid_of_check spacer_checked (entry := (0, 0, 0, 1)) List.mem_cons_self)
  refine ⟨_, by simp [joinGroups, octet, spacers], zero, ?_⟩
  rintro (_ | width) (_ | digit) pos fits positive small
  all_goals try omega
  have test := List.all_eq_true.mp (List.all_eq_true.mp pairs_checked width
    (List.mem_range.mpr (by omega))) digit (List.mem_range.mpr (by omega))
  obtain ⟨left, member, rest⟩ := List.any_eq_true.mp test
  obtain ⟨right, other, eq⟩ := List.any_eq_true.mp rest
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  have checked : Valid octet left := by
    rcases List.mem_append.mp member with old | new
    · exact valid_of_check octet_checked old
    exact valid_of_check extra_checked new
  have nonzero : left.2.2.2 * right.2.2.2 ≠ 0 := by omega
  have result := packed_widths packed checked (valid_of_check spacer_checked other)
    (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero) (balanceFor (width + 1))
  rw [ite_eq_left eq.1.2.symm, eq.1.1, eq.2] at result
  exact ⟨_, result⟩

def Supply (core : Points) (bits : ℕ) : Prop :=
  core.card = 15 + 6 * bits ∧ Independent core ∧
  ∀ width active digit : ℕ, 1 ≤ width → width ≤ 15 → active ≤ bits →
    digit ≤ (if active = 0 then top width else 2 ^ active) →
    Available core (width + 4 * active) digit

theorem supply (bits : ℕ) : ∃ core, Supply core bits := by
  obtain ⟨small, size, unique, initial⟩ := starter
  obtain ⟨large, length, single, _, runs⟩ := construct bits
  obtain ⟨offset, factor, shift, packed⟩ := pack small large
  have distinct := nodup (packed_zero packed unique single)
  refine ⟨_, ?_, packed_independent packed distinct unique single, ?_⟩
  · rw [List.toFinset_card_of_nodup distinct, joinGroups, List.length_append,
      List.length_map, List.length_map, size, length]
  intro width active digit pos fits few bound
  by_cases zero : digit = 0
  · exact .inl zero
  let left := if active = 0 then digit else 1
  let right := if active = 0 then 1 else digit
  have first : 1 ≤ left ∧ left ≤ top width := by
    unfold left
    split
    · next equal => rw [ite_eq_left equal] at bound; omega
    · unfold top; split_ifs <;> decide
  have second : 1 ≤ right ∧ right ≤ 2 ^ active := by
    unfold right
    split
    · next equal => simp [equal]
    · next diff => rw [ite_eq_right diff] at bound; omega
  obtain ⟨value, found⟩ := initial width left pos fits first.1 first.2
  obtain ⟨other, checked⟩ := runs active few right second.1 second.2
  have same : left * right = digit := by unfold left right; split <;> simp
  rw [← same]
  exact packed_pattern packed distinct (left := (width, balanceFor width, value, left))
    (right := (4 * active, 0, other, right)) found checked
    ⟨rfl, by simp only [balanceFor, add_zero]; split_ifs <;> omega⟩

end RestrictedSums.Chain.Binary
