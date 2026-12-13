module

public import RestrictedSums.BlockJumps

@[expose] public section

namespace RestrictedSums.Chain

open Finset

def window (row : ℤ → ℤ) : ℕ → ℤ
  | 0 => row 0
  | radius + 1 => window row radius + row (radius + 1) + row (-(radius + 1 : ℤ))

def smooth (row : ℤ → ℤ) (index : ℤ) := row (index - 1) + 2 * row index + row (index + 1)

theorem window_smooth (row : ℤ → ℤ) (radius : ℕ) :
    window (smooth row) (radius + 1) =
      window row radius + 2 * window row (radius + 1) + window row (radius + 2) := by
  induction radius with
  | zero =>
    simp only [window, smooth, Nat.cast_zero, Nat.cast_one]
    norm_num
    ring
  | succ radius ih =>
    rw [window, ih, smooth, smooth]
    push_cast
    rw [show (radius : ℤ) + 1 + 1 - 1 = radius + 1 by omega,
      show -((radius : ℤ) + 1 + 1) - 1 = -(radius + 1 + 1 + 1 : ℤ) by omega,
      show -((radius : ℤ) + 1 + 1) + 1 = -(radius + 1 : ℤ) by omega]
    simp only [window, Nat.cast_succ]
    omega

theorem window_stable {row : ℤ → ℤ} (positive : ∀ radius, 0 ≤ window row radius)
    (radius : ℕ) : 0 ≤ window (smooth row) radius := by
  cases radius with
  | zero =>
    have first := positive 0
    have next := positive 1
    norm_num [window, smooth] at first next ⊢
    omega
  | succ radius =>
    rw [window_smooth]
    have := positive radius
    have := positive (radius + 1)
    have := positive (radius + 2)
    omega

def windowCheck (row : ℤ → ℤ) (limit : ℕ) :=
  (List.range (limit + 1)).all fun radius => decide (0 ≤ window row radius)

theorem windowCheck_sound {row : ℤ → ℤ} {limit : ℕ}
    (support : ∀ index : ℤ, (limit : ℤ) < |index| → row index = 0)
    (checked : windowCheck row limit = true) (radius : ℕ) : 0 ≤ window row radius := by
  induction radius with
  | zero => exact of_decide_eq_true (List.all_eq_true.mp checked 0 (List.mem_range.mpr (by omega)))
  | succ radius ih =>
    by_cases within : radius + 1 ≤ limit
    · exact of_decide_eq_true (List.all_eq_true.mp checked _ (List.mem_range.mpr (by omega)))
    rw [window, support _ (by rw [abs_of_nonneg (by omega)]; omega),
      support _ (by rw [abs_of_nonpos (by omega)]; omega), add_zero, add_zero]
    exact ih

def signedPad (values : ℕ → ℕ) (free : ℕ) (degree : ℤ) : ℤ :=
  if degree < 0 then 0 else fastPad values free degree.toNat

theorem signedPad_step (values : ℕ → ℕ) (free : ℕ) (degree : ℤ) :
    signedPad values (free + 1) degree =
      signedPad values free degree + signedPad values free (degree - 1) := by
  by_cases negative : degree < 0
  · simp [signedPad, negative, show degree - 1 < 0 by omega]
  by_cases zero : degree = 0
  · subst degree
    simp [signedPad, fastPad_profile]
  simp only [signedPad, ite_eq_right negative, ite_eq_right (show ¬degree - 1 < 0 by omega),
    fastPad_profile]
  conv_lhs => rw [show degree.toNat = (degree - 1).toNat + 1 by omega, profile_succ_succ]
  rw [show (degree - 1).toNat + 1 = degree.toNat by omega]

theorem signedPad_pair (values : ℕ → ℕ) (free : ℕ) (degree : ℤ) :
    signedPad values (free + 2) (degree + 1) =
      signedPad values free (degree - 1) + 2 * signedPad values free degree +
        signedPad values free (degree + 1) := by
  rw [signedPad_step, add_sub_cancel_right, signedPad_step, signedPad_step]
  rw [add_sub_cancel_right]
  ring

theorem signedPad_end {values : ℕ → ℕ} {last : ℕ} (support : ∀ index > last, values index = 0)
    (free : ℕ) (degree : ℤ) (outside : degree < 0 ∨ (last : ℤ) + free < degree) :
    signedPad values free degree = 0 := by
  rw [signedPad]
  split
  · rfl
  rw [fastPad_sum, sum_eq_zero, Nat.cast_zero]
  intro index _
  by_cases large : last < index
  · rw [support index large, zero_mul]
  rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]

end RestrictedSums.Chain
