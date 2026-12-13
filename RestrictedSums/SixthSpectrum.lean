module

public import RestrictedSums.LongBlock

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {size length free used steps goal : ℕ}

def sixthRoom (used free : ℕ) :=
  if 20 ≤ free ∧ used + free ≤ 55 then 59 * (used + free - 10) + 45 else 1

theorem sixth_finish (used free : ℕ) : Finish 6 used free (sixthRoom used free) := by
  unfold sixthRoom
  split
  · next enough =>
    intro base count amount fits
    rw [← count] at fits ⊢
    exact sixth_interval base enough.1 (by omega) (by omega)
  · exact free_finish 6 used free

def longSteps (size length : ℕ) :=
  if length + 26 ≤ size then 6 else min 10 (size - length)

def longCheck (size length : ℕ) : Bool :=
  let steps := longSteps size length
  let free := size - (length + steps)
  let room := sixthRoom (length + steps) free
  decide (length + steps ≤ size ∧
    ceiling size length ≤ ceiling size (length + 1) + capacity length 6 free room 0 steps)

theorem long_sound (long : 3 ≤ length) (checked : longCheck size length = true)
    (above : ceiling size (length + 1) < goal) (below : goal ≤ ceiling size length) :
    Witness size length goal := by
  let steps := longSteps size length
  let free := size - (length + steps)
  simp only [longCheck, decide_eq_true_eq] at checked
  have count : length + steps + free = size := Nat.add_sub_of_le checked.1
  have fits : ceiling size length - goal <
      capacity length 6 free (sixthRoom (length + steps) free) 0 steps := by
    unfold free steps
    omega
  obtain ⟨points, amount, kept, equation⟩ := block_interval long (sixth_finish _ _) fits
  rw [show steps + free = size - length by omega, ← ceiling_eq] at equation
  exact ⟨points, amount.trans count, kept, by omega⟩

set_option maxHeartbeats 4000000 in
theorem long_checked_45 : (List.range' 15 30).all (longCheck 45) = true := by
  decide +kernel

theorem sixth_band_45 (small : length < 45)
    (above : ceiling 45 (length + 1) < goal) (below : goal ≤ ceiling 45 length) :
    Witness 45 length goal := by
  by_cases short : length ≤ 14
  · exact band_45 short above below
  exact long_sound (by omega)
    (List.all_eq_true.mp long_checked_45 length (List.mem_range'_1.mpr (by omega))) above below

def SixthBands (size : ℕ) : Prop :=
  ∀ {length goal}, length < size → ceiling size (length + 1) < goal →
    goal ≤ ceiling size length → Witness size length goal

theorem SixthBands.spectrum (bands : SixthBands size) (enough : 6 ≤ size)
    (within : length ≤ size) (start : ℤ) :
    (∃ points : Points, points.card = size ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums 6 points).card = goal ∧ (sums (size - 6) points).card = goal) ↔
      6 * (size - 6) + 1 ≤ goal ∧ goal ≤ blockCap 6 (size - length) length := by
  apply spectrum_of_interval enough within
  intro low high
  refine exists_of_bands enough ?_ (Nat.add_sub_of_le within) low high
  intro index remaining target count above below
  apply bands (by omega)
  · rwa [ceiling_eq, show size - (index + 1) = remaining by omega]
  · rwa [ceiling_eq, show size - index = remaining + 1 by omega]

theorem sixth_spectrum_45 (within : length ≤ 45) (start : ℤ) :
    (∃ points : Points, points.card = 45 ∧ Icc start (start + length - 1) ⊆ points ∧
      (sums 6 points).card = goal ∧ (sums 39 points).card = goal) ↔
      235 ≤ goal ∧ goal ≤ blockCap 6 (45 - length) length :=
  SixthBands.spectrum (size := 45) sixth_band_45 (by decide) within start

theorem full_45 :
    (∃ points : Points, points.card = 45 ∧ block 3 ⊆ points ∧
      (sums 6 points).card = goal ∧ (sums 39 points).card = goal) ↔
      235 ≤ goal ∧ goal ≤ 8145060 := by
  have result := sixth_spectrum_45 (length := 3) (goal := goal) (by decide) 0
  rw [← ceiling_eq, show ceiling 45 3 = 8145060 by decide +kernel, zero_add] at result
  exact result

end RestrictedSums.Chain
