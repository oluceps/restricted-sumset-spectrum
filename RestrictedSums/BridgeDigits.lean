module

public import RestrictedSums.Octet

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Bridge

open Finset Polynomial

def offsets : List ℤ := [0, 4, 8, 13, 31, 43, 49, 55]
def points := joinGroups offsets [] 1 1024 1048576 1073741824
def core := points.toFinset

theorem distinct : points.Nodup := by decide

theorem core_size : core.card = 8 :=
  (List.toFinset_card_of_nodup distinct).trans rfl

theorem packed : Packed offsets [] 1 1024 1048576 1073741824 := by
  have size : (offsets.length : ℤ) = 8 := by decide
  have bound : radius offsets = 203 := by decide
  intro left value right other next actual last final firstFit secondFit thirdFit fourthFit same
  simp only [InBox, abs_le, size, bound, List.length_nil, Nat.cast_zero, show radius [] = 0 by rfl]
    at firstFit secondFit thirdFit fourthFit
  exact ⟨by omega, by omega, by omega, by omega⟩

def table : List Entry := [
  (0, 0, 0, 1), (4, -2, -147, 1), (4, -2, -116, 2), (4, -2, -9, 3),
  (4, -2, -50, 4), (4, -2, -25, 5), (5, 1, -17, 5), (5, 1, 65, 8),
  (5, 1, 33, 12), (3, 1, 37, 4)]

set_option maxHeartbeats 8000000 in
theorem checked : checkEntries offsets table = true := by decide +kernel

theorem unique : Independent core :=
  packed_independent packed distinct
    (valid_of_check checked (entry := (0, 0, 0, 1)) List.mem_cons_self) rfl

theorem entry {width digit : ℕ} {value : ℤ}
    (member : (width, balanceFor width, value, digit) ∈ table) :
    Available core width digit := by
  simpa only [Nat.mul_one, core, points] using
    packed_pattern packed distinct (valid_of_check checked member)
      (right := (0, 0, 0, 1)) (by rfl) (width := width) ⟨rfl, by simp⟩

variable {size count degree digit : ℕ} {loss : ℕ[X]}

theorem four (bound : digit ≤ 5) : Available core 4 digit := by
  rcases (show digit = 0 ∨ digit = 1 ∨ digit = 2 ∨ digit = 3 ∨ digit = 4 ∨
    digit = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact entry (value := -147) (by decide)
  · exact entry (value := -116) (by decide)
  · exact entry (value := -9) (by decide)
  · exact entry (value := -50) (by decide)
  · exact entry (value := -25) (by decide)

theorem split_pair (small : digit ≤ 17) :
    ∃ first second, Available core 5 first ∧ Available core 4 second ∧ first + second = digit := by
  by_cases low : digit ≤ 5
  · exact ⟨0, digit, .inl rfl, four low, by omega⟩
  by_cases middle : digit ≤ 10
  · exact ⟨5, digit - 5, entry (value := -17) (by decide), four (by omega), by omega⟩
  by_cases high : digit ≤ 13
  · exact ⟨8, digit - 8, entry (value := 65) (by decide), four (by omega), by omega⟩
  exact ⟨12, digit - 12, entry (value := 33) (by decide), four (by omega), by omega⟩

theorem pair (ready : Ready core size count loss) (large : 4 ≤ degree)
    (stage : count + 6 = 2 * degree) (space : 2 * degree + 4 ≤ size) (small : digit ≤ 17) :
    Ready core size (count + 2) (loss + term size degree digit) := by
  obtain ⟨first, second, left, right, rfl⟩ := split_pair small
  have start := ready.step (degree := degree) (by rw [core_size]; omega) (by omega)
    (by omega) (by omega) (by rw [core_size]; decide) left
  rw [term_add, ← add_assoc]
  exact start.step (by rw [core_size]; omega) (by omega) (by omega) (by omega)
    (by rw [core_size]; decide) right

theorem triple (ready : Ready core size count loss) (large : 4 ≤ degree)
    (stage : count + 6 = 2 * degree) (space : 2 * degree + 5 ≤ size) (small : digit ≤ 21) :
    Ready core size (count + 3) (loss + term size degree digit) := by
  obtain ⟨first, second, bound, last, rfl⟩ :
      ∃ first second, first ≤ 17 ∧ Available core 3 second ∧ first + second = digit := by
    by_cases low : digit ≤ 17
    · exact ⟨digit, 0, low, .inl rfl, rfl⟩
    exact ⟨digit - 4, 4, by omega, entry (value := 37) (by decide), by omega⟩
  have start := pair ready large stage (by omega) bound
  rw [term_add, ← add_assoc]
  exact start.step (by rw [core_size]; omega) (by omega) (by omega) (by omega)
    (by rw [core_size]; decide) last

end RestrictedSums.Chain.Bridge
