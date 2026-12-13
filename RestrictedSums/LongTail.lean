module

public import RestrictedSums.RightSteps
public import RestrictedSums.WideBlock

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length pairs extra free amount steps spare width : ℕ} {base : Points}

theorem RightState.finish (state : RightState length pairs extra base)
    (long : 3 ≤ length) (many : 2 ≤ pairs) (count : steps + spare = free)
    (size : width + 1 = length + extra + free) (fits : amount ≤ spare) :
    ∃ points : Points, points.card = base.card + free ∧ block length ⊆ points ∧
      (sums (pairs + 2) points).card + (steps * width + amount) =
        paddedCard base free (pairs + 2) := by
  induction steps generalizing base extra free with
  | zero =>
    have used := state.1
    obtain ⟨_, _, slice⟩ := state.2.1 0 (by omega)
    obtain ⟨points, kept, number, result⟩ := unit_finish (order := pairs + 2)
      (used := base.card) (by omega) (by omega) free base rfl amount (by omega)
    exact ⟨points, number, slice.kept.trans (slice.inside.trans kept), by simpa using result⟩
  | succ steps ih =>
    obtain ⟨rest, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : free ≠ 0)
    obtain ⟨next, digit, ready, _, _, full, _, paid⟩ := state.advance long many 0 rest
    rw [ite_eq_left rfl, full rfl] at paid
    obtain ⟨points, number, kept, result⟩ := ih ready (free := rest) (by omega) (by omega)
    have := state.1
    have := ready.1
    exact ⟨points, by omega, kept, by rw [Nat.succ_mul, Nat.succ_eq_add_one rest]; omega⟩

theorem SlicedState.start_right (state : SlicedState length (2 * pairs) base)
    (long : 3 ≤ length) (free digit : ℕ) (small : digit ≤ length - 2) :
    ∃ next, RightState length pairs 0 next ∧
      paddedCard next free (pairs + 2) + digit = paddedCard base (free + 1) (pairs + 2) := by
  obtain ⟨next, ⟨ready, slices⟩, paid⟩ :=
    state.advance long (length - 2 - digit) free (pairs + 2)
  rw [BlockState, show (2 * pairs + 1) / 2 = pairs by omega,
    show (2 * pairs + 1) % 2 = 1 by omega] at ready
  obtain ⟨_, _, edges⟩ := ready
  rw [show (2 * pairs + 1) / 2 = pairs by omega,
    show (2 * pairs + 1) % 2 = 1 by omega, ite_eq_right (by decide)] at slices
  refine ⟨mirror length next, ⟨by rw [edges.flip.count]; omega, slices, _, edges.right⟩, ?_⟩
  have cost : debit (row length (2 * pairs)) free (pairs + 2) (length - 2 - digit) = digit := by
    rw [debit, fastPad_last, row, show 2 * pairs / 2 = pairs by omega,
      show 2 * pairs % 2 = 0 by omega, depth, ite_eq_left (by omega),
      show pairs + 2 - pairs = 2 by omega]
    · simp; omega
    intro degree early
    rw [row, depth, ite_eq_right (by omega), Nat.zero_sub]
  rw [cost] at paid
  rwa [paddedCard, series_mirror, ← paddedCard]

def SlicedTail (length order stop free room : ℕ) : Prop :=
  ∀ base, SlicedState length stop base → ∀ amount < room,
    ∃ points : Points, points.card = length + stop + free ∧ block length ⊆ points ∧
      (sums order points).card + amount = paddedCard base free order

theorem tail_digits (long : 3 ≤ length) (many : 2 ≤ pairs)
    (state : SlicedState length (2 * pairs) base)
    (size : width + 2 = length + free) (count : steps + spare + 3 = free)
    (enough : 1 ≤ spare) (fits : amount ≤ 3 * length - 4 + spare) :
    ∃ points : Points, points.card = length + 2 * pairs + free ∧ block length ⊆ points ∧
      (sums (pairs + 2) points).card + (steps * width + amount) =
        paddedCard base free (pairs + 2) := by
  let budget := if amount < length then amount else amount - length
  let first := min budget (length - 2)
  let second := min (budget - first) (length - 1)
  obtain ⟨one, ready, paid⟩ := state.start_right long (steps + spare + 2) first (min_le_right ..)
  obtain ⟨two, digit, later, low, high, _, _, paid'⟩ :=
    ready.advance long many (length - second) (steps + spare + 1)
  have small : second ≤ length - 1 := min_le_right ..
  rw [ite_eq_right (by omega), add_zero, show digit = second by omega] at paid'
  rw [← count, ← paid, ← paid']
  by_cases tiny : amount < length
  · obtain ⟨points, number, kept, result⟩ := later.finish long many (steps := steps)
      (free := steps + spare + 1) (spare := spare + 1) (width := width) (by omega)
      (by omega) (amount := 0) (by omega)
    have := later.1
    have total : first + second = amount := by
      unfold second first budget
      rw [ite_eq_left tiny]
      omega
    exact ⟨points, by omega, kept, by omega⟩
  obtain ⟨three, last, final, start, stop, _, _, paid''⟩ := later.advance long many 1 (steps + spare)
  rw [ite_eq_right (by decide), add_zero] at paid''
  have rest : first + second + last ≤ amount ∧ amount ≤ first + second + last + spare := by
    unfold second first budget
    rw [ite_eq_right tiny]
    omega
  obtain ⟨points, number, kept, result⟩ := final.finish long many (steps := steps)
    (free := steps + spare) (spare := spare) (width := width) rfl (by omega)
    (amount := amount - (first + second + last)) (by omega)
  have := final.1
  exact ⟨points, by omega, kept, by omega⟩

theorem long_tail (long : 3 ≤ length) (many : 2 ≤ pairs) (enough : 2 * length ≤ free + 2) :
    SlicedTail length (pairs + 2) (2 * pairs) free
      ((2 * length - 6) * (length + free - 2)) := by
  intro base state amount fits
  let width := length + free - 2
  have positive : 0 < width := by unfold width; omega
  have few : amount / width < 2 * length - 6 := (Nat.div_lt_iff_lt_mul positive).mpr fits
  have small := Nat.mod_lt amount positive
  have count := Nat.div_add_mod amount width
  rw [Nat.mul_comm] at count
  rw [← count]
  apply tail_digits long many state (spare := free - amount / width - 3)
  · unfold width; omega
  · omega
  · omega
  · unfold width at *; omega

end RestrictedSums.Chain
