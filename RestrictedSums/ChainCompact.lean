module

public import RestrictedSums.ChainPair

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Polynomial

def compactPoints := joinGroups five [] 1 1024 1048576 1073741824
def compactCore := compactPoints.toFinset

theorem compact_distinct : compactPoints.Nodup := by decide

theorem compact_size : compactCore.card = 5 :=
  (List.toFinset_card_of_nodup compact_distinct).trans rfl

theorem compact_independent : Independent compactCore :=
  packed_independent (pack_small (by unfold SmallGroup; decide) (by unfold SmallGroup; decide))
    compact_distinct independent.2 rfl

def compactTable : List Entry := [
  (4, -2, -2044, 1), (4, -2, -2047, 2), (4, -2, -2058, 3),
  (3, 1, 1035, 1), (3, 1, 1033, 2), (3, 1, 1023, 3), (3, 1, 1027, 4)]

theorem compact_checked : checkEntries compactPoints compactTable = true := by decide +kernel

theorem compact_entry {width digit : ℕ} {value : ℤ}
    (member : (width, balanceFor width, value, digit) ∈ compactTable) :
    Available compactCore width digit := by
  have verified := valid_of_check compact_checked member
  simp only [Valid] at verified
  exact .inr ⟨value, widths_pattern (balance := balanceFor width) (value := value)
    compact_distinct verified⟩

theorem compact_four {digit : ℕ} (bound : digit ≤ 3) : Available compactCore 4 digit := by
  rcases (show digit = 0 ∨ digit = 1 ∨ digit = 2 ∨ digit = 3 by omega) with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact compact_entry (value := -2044) (by decide)
  · exact compact_entry (value := -2047) (by decide)
  · exact compact_entry (value := -2058) (by decide)

theorem compact_three {digit : ℕ} (bound : digit ≤ 4) : Available compactCore 3 digit := by
  rcases (show digit = 0 ∨ digit = 1 ∨ digit = 2 ∨ digit = 3 ∨ digit = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact compact_entry (value := 1035) (by decide)
  · exact compact_entry (value := 1033) (by decide)
  · exact compact_entry (value := 1023) (by decide)
  · exact compact_entry (value := 1027) (by decide)

theorem compact_steps {size count degree digit : ℕ} {loss : ℕ[X]}
    (ready : Ready compactCore size count loss)
    (stage : count + 5 = 2 * degree) (space : 2 * degree + 2 ≤ size) (small : digit ≤ 7) :
    Ready compactCore size (count + 2) (loss + term size degree digit) := by
  have first := ready.step (degree := degree) (by rw [compact_size]; omega) (by omega)
    (by omega) (by omega) (by rw [compact_size]; decide)
    (compact_four (show min digit 3 ≤ 3 from min_le_right ..))
  have second := first.step (degree := degree) (by rw [compact_size]; omega) (by omega)
    (by omega) (by omega) (by rw [compact_size]; decide)
    (compact_three (show digit - 3 ≤ 4 by omega))
  rw [add_assoc loss, ← term_add, show min digit 3 + (digit - 3) = digit by omega] at second
  exact second

theorem compact_starter : Starter 10 7 := by
  refine ⟨by decide, ?_⟩
  intro third fourth first second
  have start := (Ready.seed compact_independent
    (size := 10) (by rw [compact_size]; decide)).free (by rw [compact_size]; decide)
  have next := compact_steps (degree := 3) start (by decide) (by decide) first
  rw [zero_add (term 10 3 third)] at next
  obtain ⟨_, _, _, built⟩ := compact_steps (degree := 4) next (by decide) (by decide) second
  exact built.finish

end RestrictedSums.Chain
