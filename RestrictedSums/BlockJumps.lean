module

public import RestrictedSums.BlockSchedule

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length above degree free order : ℕ}

theorem fastPad_profile (values : ℕ → ℕ) (free order : ℕ) :
    (fastPad values free order : ℤ) = profile free (fun index => values index) order := by
  rw [fastPad_sum, profile, ← sum_flip (fun index =>
    (free.choose index : ℤ) * (values (order - index) : ℤ)), Nat.cast_sum]
  refine sum_congr rfl fun index member => ?_
  rw [Nat.sub_sub_self (mem_range_succ_iff.mp member), Nat.cast_mul, mul_comm]

def pascal (values : ℕ → ℕ) : ℕ → ℕ
  | 0 => values 0
  | degree + 1 => values (degree + 1) + values degree

theorem fastPad_shift (values : ℕ → ℕ) (free order : ℕ) :
    fastPad values (free + 1) order = fastPad (pascal values) free order := by
  apply Int.ofNat_inj.mp
  rw [fastPad_profile, fastPad_profile]
  exact (profile_shift (n := order) (f := fun index => (values index : ℤ))
    (g := fun index => (pascal values index : ℤ)) rfl (fun _ _ => Nat.cast_add ..)
    free le_rfl).symm

theorem fastPad_mono {first second : ℕ → ℕ} (bound : ∀ degree, first degree ≤ second degree)
    (free order : ℕ) : fastPad first free order ≤ fastPad second free order := by
  rw [fastPad_sum, fastPad_sum]
  exact sum_le_sum fun degree _ => Nat.mul_le_mul_right _ (bound degree)

theorem fastPad_add (first second : ℕ → ℕ) (free order : ℕ) :
    fastPad (fun degree => first degree + second degree) free order =
      fastPad first free order + fastPad second free order := by
  simp only [fastPad_sum, add_mul, sum_add_distrib]

theorem fastPad_zero (values : ℕ → ℕ) (order : ℕ) : fastPad values 0 order = values order := by
  apply Int.ofNat_inj.mp
  rw [fastPad_profile, profile_zero]

def spike (index weight degree : ℕ) := if degree = index then weight else 0

theorem fastPad_spike (index weight free order : ℕ) :
    fastPad (spike index weight) free order =
      if index ≤ order then weight * free.choose (order - index) else 0 := by
  simp only [fastPad_sum, spike, ite_mul, zero_mul, sum_ite_eq', mem_range_succ_iff]

def flag (length above side degree : ℕ) := min (depth length above side degree) 1

theorem flag_support (side : ℕ) (positive : 0 < flag length above side degree) :
    above + 2 ≤ degree ∧ degree ≤ above + length ∧ (side = 0 → degree < above + length) := by
  unfold flag depth at positive
  split at positive
  · next within =>
    refine ⟨within.1, within.2, ?_⟩
    rintro rfl
    by_contra outside
    rw [Nat.sub_eq_zero_of_le (show length ≤ degree - above by omega), mul_zero] at positive
    omega
  · omega

theorem jump_after_A (length above free order : ℕ) :
    jump (depth length above 0) (free + 1) order ≤ fastPad (depth length above 1) free order := by
  rw [jump, fastPad_shift]
  apply fastPad_mono
  change ∀ degree, pascal (flag length above 0) degree ≤ _
  intro degree
  cases degree with
  | zero => simp [pascal, flag, depth]
  | succ degree =>
    rw [pascal]
    have current := flag_support (length := length) (above := above) (degree := degree + 1) 0
    have previous := flag_support (length := length) (above := above) (degree := degree) 0
    have first : flag length above 0 (degree + 1) ≤ 1 := min_le_right ..
    have second : flag length above 0 degree ≤ 1 := min_le_right ..
    rw [depth]
    split
    · by_cases middle : above + 2 ≤ degree ∧ degree + 1 < above + length
      · have positive := Nat.mul_pos (show 0 < degree + 1 - above - 1 - 1 by omega)
          (show 0 < length - (degree + 1 - above) by omega)
        omega
      · omega
    · omega

theorem depth_A_lower (within : above + 2 ≤ degree ∧ degree < above + length) :
    length - 2 ≤ depth length above 0 degree := by
  rw [depth, ite_eq_left (by omega), Nat.sub_zero, add_zero]
  let left := degree - above - 1
  let right := length - (degree - above)
  have first : 1 ≤ left := by unfold left; omega
  have last : 1 ≤ right := by unfold right; omega
  have count : length - 2 + 1 = left + right := by unfold left right; omega
  change length - 2 ≤ left * right
  nlinarith

theorem after_B_coeff (long : 4 ≤ length) (above degree : ℕ) :
    pascal (flag length above 1) degree + spike (above + 3) (length - 4) degree ≤
      depth length (above + 1) 0 degree +
        spike (above + 2) 1 degree + spike (above + length + 1) 1 degree := by
  cases degree with
  | zero => simp [pascal, flag, depth, spike]
  | succ degree =>
    rw [pascal]
    have current := flag_support (length := length) (above := above) (degree := degree + 1) 1
    have previous := flag_support (length := length) (above := above) (degree := degree) 1
    have first : flag length above 1 (degree + 1) ≤ 1 := min_le_right ..
    have second : flag length above 1 degree ≤ 1 := min_le_right ..
    have middle := depth_A_lower (length := length) (above := above + 1) (degree := degree + 1)
    unfold spike
    split_ifs <;> omega

theorem left_weight (long : 4 ≤ length)
    (near : length + 2 * above + 3 + free + 5 ≤ 2 * order + 2 * length)
    (short : length = 4 → length + 2 * above + 3 + free ≤ 2 * order + 2) :
    fastPad (spike (above + 2) 1) free order ≤
      fastPad (spike (above + 3) (length - 4)) free order +
        fastPad (spike (above + 3) 1) free order + 1 := by
  rw [fastPad_spike, fastPad_spike, fastPad_spike]
  by_cases small : order ≤ above + 2
  · rw [Nat.sub_eq_zero_of_le small, Nat.choose_zero_right]
    split <;> omega
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    one_mul, ← add_mul]
  let index := order - (above + 3)
  rw [show order - (above + 2) = index + 1 by unfold index; omega]
  by_cases edge : order = above + 3
  · rw [show index = 0 by unfold index; omega, Nat.choose_one_right,
      edge, Nat.sub_self, Nat.choose_zero_right, mul_one]
    omega
  have bound : free - index ≤ (length - 4 + 1) * (index + 1) := by
    by_cases four : length = 4
    · rw [four, show 4 - 4 + 1 = 1 by decide, one_mul]
      unfold index
      omega
    have first : free - index ≤ index + (length - 4 + 1) + 1 := by unfold index; omega
    have second := Nat.mul_le_mul_right index (show 2 ≤ length - 4 + 1 by omega)
    have positive : 0 < index := by unfold index; omega
    rw [Nat.mul_add, Nat.mul_one]
    omega
  apply Nat.le_add_right_of_le
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos index)
  rw [Nat.choose_succ_right_eq, Nat.mul_comm (length - 4 + 1), Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ bound

theorem right_weight (long : 4 ≤ length)
    (half : 2 * order ≤ length + 2 * above + 3 + free) :
    fastPad (spike (above + length + 1) 1) free order ≤
      fastPad (spike (above + length) 1) free order := by
  rw [fastPad_spike, fastPad_spike]
  by_cases small : order < above + length + 1
  · rw [ite_eq_right (by omega)]
    exact Nat.zero_le _
  rw [ite_eq_left (by omega), ite_eq_left (by omega), one_mul, one_mul,
    show order - (above + length) = order - (above + length + 1) + 1 by omega]
  exact Nat.choose_le_succ_of_lt_half_left (by omega)

theorem endpoints (long : 4 ≤ length) (above free order : ℕ) :
    fastPad (spike (above + 3) 1) free order + fastPad (spike (above + length) 1) free order ≤
      jump (depth length (above + 1) 0) free order := by
  rw [← fastPad_add, jump]
  apply fastPad_mono
  intro degree
  have middle := depth_A_lower (length := length) (above := above + 1) (degree := degree)
  unfold spike
  split_ifs <;> omega

theorem middle_four (index : ℕ) :
    let width := 2 * (index + 3)
    width.choose (index + 3) + width.choose index ≤
      width.choose (index + 2) + width.choose (index + 1) := by
  let width := 2 * (index + 3)
  have left := Nat.choose_succ_right_eq width (index + 2)
  have middle := Nat.choose_succ_right_eq width (index + 1)
  have right := Nat.choose_succ_right_eq width index
  rw [show width - (index + 2) = index + 4 by unfold width; omega] at left
  rw [show width - (index + 1) = index + 5 by unfold width; omega] at middle
  rw [show width - index = index + 6 by unfold width; omega] at right
  have first := congrArg (· * ((index + 2) * (index + 6))) left
  have second := congrArg (· * (index + 6)) middle
  have third := congrArg (· * ((index + 2) * (index + 3))) right
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (index + 2) * (index + 3) * (index + 6) by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  change (width.choose (index + 3) + width.choose index) * _ ≤
    (width.choose (index + 2) + width.choose (index + 1)) * _
  linarith only [first, second, third,
    Nat.zero_le ((4 * index * index + 14 * index) * width.choose (index + 1))]

theorem four_edges (total : 4 + 2 * above + 3 + free = 2 * order + 3) :
    fastPad (spike (above + 2) 1) free order + fastPad (spike (above + 4 + 1) 1) free order ≤
      fastPad (spike (above + 3) 1) free order + fastPad (spike (above + 4) 1) free order + 1 := by
  simp only [fastPad_spike, one_mul]
  by_cases early : order < above + 5
  · rcases (show order = above + 2 ∨ order = above + 3 ∨ order = above + 4 by omega) with
      rfl | rfl | rfl
    · rw [show free = 0 by omega]
      simp
    · rw [show free = 2 by omega]
      simp
    · rw [show free = 4 by omega]
      simp
      decide
  set index := order - (above + 4 + 1)
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), show order - (above + 2) = index + 3 by omega,
    show order - (above + 3) = index + 2 by omega, show order - (above + 4) = index + 1 by omega,
    show free = 2 * (index + 3) by omega]
  exact (middle_four index).trans (Nat.le_succ _)

theorem jump_after_B (long : 4 ≤ length)
    (half : 2 * order ≤ length + 2 * above + 3 + free)
    (near : length + 2 * above + 3 + free + 5 ≤ 2 * order + 2 * length) :
    jump (depth length above 1) (free + 1) order ≤
      fastPad (depth length (above + 1) 0) free order +
        jump (depth length (above + 1) 0) free order + 1 := by
  rw [jump, fastPad_shift]
  have bound := fastPad_mono (first := fun degree => _)
    (fun degree => after_B_coeff long above degree) free order
  simp only [fastPad_add] at bound
  have extra := endpoints long above free order
  change fastPad (pascal (flag length above 1)) free order ≤ _
  by_cases short : length = 4 → length + 2 * above + 3 + free ≤ 2 * order + 2
  · have first := left_weight long near short
    have last := right_weight long half
    omega
  · obtain rfl : length = 4 := by omega
    have both := four_edges (above := above) (free := free) (order := order) (by omega)
    omega

theorem jump_penultimate (long : 4 ≤ length) (above order : ℕ) :
    jump (depth length above 1) 1 order ≤
      fastPad (depth length (above + 1) 0) 0 order + 1 := by
  rw [jump, fastPad_shift, fastPad_zero, fastPad_zero]
  have bound := after_B_coeff long above order
  unfold spike at bound
  change pascal (flag length above 1) order ≤ _
  split_ifs at bound <;> omega

end RestrictedSums.Chain
