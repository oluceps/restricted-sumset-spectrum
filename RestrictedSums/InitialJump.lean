module

public import RestrictedSums.WideBlock

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length free order : ℕ} {base : Points}

def runValue (length degree : ℕ) := if degree + 2 < length then 1 else 0

def runFour (length : ℕ) :=
  pascal (pascal (pascal (pascal (runValue length))))

theorem run_four_end (outside : length + 1 < order) (long : 3 ≤ length) :
    runFour length order = 0 := by
  obtain ⟨index, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ order by omega)
  rw [Nat.add_comm]
  simp only [runFour, pascal, runValue]
  split_ifs <;> omega

theorem run_four_long (long : 7 ≤ length) (degree : ℕ) :
    runFour length degree ≤ blockValue (length + 1) degree := by
  by_cases outside : length + 1 < degree
  · rw [run_four_end outside (by omega)]
    omega
  rw [blockValue, ite_eq_left (by omega)]
  by_cases inside : 3 ≤ degree ∧ degree + 2 ≤ length
  · have large : 16 ≤ degree * (length + 1 - degree) + 1 := by
      let rest := length + 1 - degree
      have sum : degree + rest = length + 1 := by unfold rest; omega
      have both := Nat.zero_le ((degree - 3) * (rest - 3))
      have first : degree - 3 + 3 = degree := by omega
      have second : rest - 3 + 3 = rest := by omega
      change 16 ≤ degree * rest + 1
      nlinarith
    apply le_trans _ large
    have bound (values : ℕ → ℕ) (limit : ℕ) (small : ∀ index, values index ≤ limit)
        (index : ℕ) : pascal values index ≤ limit + limit := by
      cases index with
      | zero => exact (small 0).trans (Nat.le_add_right ..)
      | succ index => exact Nat.add_le_add (small _) (small _)
    have unit (index : ℕ) : runValue length index ≤ 1 := by unfold runValue; split <;> omega
    exact bound _ 8 (bound _ 4 (bound _ 2 (bound _ 1 unit))) degree
  by_cases early : degree ≤ 2
  · rcases (show degree = 0 ∨ degree = 1 ∨ degree = 2 by omega) with rfl | rfl | rfl <;>
      simp only [runFour, pascal, runValue] <;> split_ifs <;> omega
  obtain ⟨index, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ degree by omega)
  rw [Nat.add_comm 4 index]
  rcases (show length + 1 - (index + 4) = 0 ∨ length + 1 - (index + 4) = 1 ∨
    length + 1 - (index + 4) = 2 by omega) with last | last | last <;>
    rw [last] <;> simp only [runFour, pascal, runValue] <;> split_ifs <;> omega

theorem run_four_short (long : 3 ≤ length) (short : length ≤ 6) (degree : ℕ) :
    2 * runFour length degree ≤ 3 * blockValue (length + 1) degree := by
  by_cases outside : length + 1 < degree
  · rw [run_four_end outside long, mul_zero]
    omega
  have checked : (List.range' 3 4).all (fun width => (List.range 8).all fun index =>
      decide (2 * runFour width index ≤ 3 * blockValue (width + 1) index)) = true := by
    decide +kernel
  have row := List.all_eq_true.mp checked length (List.mem_range'_1.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row degree (List.mem_range.mpr (by omega)))

def startRoom (length free order : ℕ) := fastPad (runValue length) free (order - 2)

theorem start_positive (long : 3 ≤ length) (enough : order ≤ free) :
    0 < startRoom length free order := by
  rw [startRoom, fastPad_sum]
  have lower := single_le_sum (f := fun index => runValue length index * free.choose (order - 2 - index))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < order - 2 + 1))
  rw [runValue, ite_eq_left (by omega), one_mul] at lower
  exact lt_of_lt_of_le (Nat.choose_pos (by omega)) lower

theorem jump_start (large : 2 ≤ order) (length free : ℕ) :
    jump (row length 0) free order ≤ startRoom length free order := by
  change fastPad (flag length 0 0) free order ≤ _
  rw [show order = order - 2 + 1 + 1 by omega, fastPad_drop (by simp [flag, depth]),
    fastPad_drop (by simp [flag, depth]), startRoom,
    show order - 2 + 1 + 1 - 2 = order - 2 by omega]
  apply fastPad_mono
  intro degree
  rw [runValue]
  split
  · exact min_le_right ..
  · by_contra! positive
    have := flag_support 0 positive
    omega

theorem start_bound (long : 3 ≤ length) (enough : 4 ≤ free) (number : base.card = length + 1)
    (order : ℕ) :
    let weight := paddedCard base (free - 4) (order - 2)
    (7 ≤ length → startRoom length free order ≤ weight) ∧
      2 * startRoom length free order ≤ 3 * weight := by
  have counts (degree : ℕ) : blockValue (length + 1) degree ≤ (sums degree base).card := by
    rw [blockValue]
    split
    · have bound := lower_bound degree base (by omega)
      rwa [number] at bound
    · omega
  have expand : startRoom length free order = fastPad (runFour length) (free - 4) (order - 2) := by
    unfold startRoom
    conv_lhs => rw [show free = free - 4 + 1 + 1 + 1 + 1 by omega, fastPad_shift,
      fastPad_shift, fastPad_shift, fastPad_shift]
    rfl
  dsimp only
  rw [expand, ← fastPad_eq (base := base) (values := fun degree => (sums degree base).card)
    (fun _ => rfl)]
  by_cases wide : 7 ≤ length
  · have bound := fastPad_mono (fun degree => (run_four_long wide degree).trans (counts degree))
      (free - 4) (order - 2)
    exact ⟨fun _ => bound, by omega⟩
  refine ⟨by omega, ?_⟩
  rw [fastPad_sum, fastPad_sum, mul_sum, mul_sum]
  refine sum_le_sum fun degree _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ ((run_four_short long (by omega) degree).trans
    (Nat.mul_le_mul_left _ (counts degree)))

end RestrictedSums.Chain
