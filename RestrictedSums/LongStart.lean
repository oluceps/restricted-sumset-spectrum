module

public import RestrictedSums.LongTail

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length free above rank order room step : ℕ}

def trimmed (length above : ℕ) := fun degree => depth length above 1 degree - 1

theorem SlicedTail.prepend (long : 3 ≤ length) (positive : 0 < room)
    (later : SlicedTail length order (step + 1) free room)
    {values : ℕ → ℕ} (offset : ℕ) (same : ∀ degree, values degree = row length step degree - offset)
    (space : jump values free order ≤ room) :
    SlicedTail length order step (free + 1) (fastPad values free order + room) := by
  intro base state amount fits
  obtain ⟨shift, rest, enough, rfl⟩ := split_debit values free order space positive fits
  obtain ⟨next, ready, cost⟩ := state.advance long (offset + shift) free order
  have equal : debit values free order shift = debit (row length step) free order (offset + shift) := by
    simp only [debit, same, Nat.sub_sub]
  obtain ⟨points, size, kept, result⟩ := later next ready rest enough
  exact ⟨points, by omega, kept, by rw [equal]; omega⟩

theorem SlicedTail.first (long : 3 ≤ length) (positive : 0 < room)
    (later : SlicedTail length order (2 * above + 1) free room)
    (space : jump (depth length above 0) free order ≤ room) :
    SlicedTail length order (2 * above) (free + 1) (fastPad (depth length above 0) free order + room) :=
  later.prepend long positive 0 (by
    intro degree
    rw [row, show 2 * above / 2 = above by omega, show 2 * above % 2 = 0 by omega, Nat.sub_zero])
    space

theorem SlicedTail.second (long : 3 ≤ length) (positive : 0 < room)
    (later : SlicedTail length order (2 * (above + 1)) free room)
    (space : jump (trimmed length above) free order ≤ room) :
    SlicedTail length order (2 * above + 1) (free + 1)
      (fastPad (trimmed length above) free order + room) := by
  rw [show 2 * (above + 1) = 2 * above + 1 + 1 by omega] at later
  exact later.prepend long positive 1 (by
    intro degree
    rw [row, show (2 * above + 1) / 2 = above by omega,
      show (2 * above + 1) % 2 = 1 by omega]; rfl) space

theorem SlicedTail.pair (long : 3 ≤ length) (positive : 0 < room)
    (later : SlicedTail length order (2 * (above + 1)) free room)
    (space : jump (depth length above 1) free order ≤ room) :
    SlicedTail length order (2 * above) (free + 2)
      (fastPad (depth length above 0) (free + 1) order +
        (fastPad (depth length above 1) free order + room)) := by
  rw [show 2 * (above + 1) = 2 * above + 1 + 1 by omega] at later
  have second := later.prepend long positive 0 (by
    intro degree
    rw [row, show (2 * above + 1) / 2 = above by omega,
      show (2 * above + 1) % 2 = 1 by omega, Nat.sub_zero]) space
  exact second.first long (by omega) ((jump_after_A ..).trans (by omega))

theorem fastPad_skip {values : ℕ → ℕ} {start : ℕ}
    (zero : ∀ degree < start, values degree = 0) (free rank : ℕ) :
    fastPad values free (start + rank) =
      ∑ index ∈ range (rank + 1), values (start + index) * free.choose (rank - index) := by
  rw [fastPad_sum, Nat.add_assoc, sum_range_add, sum_eq_zero, zero_add]
  · simp only [Nat.add_sub_add_left]
  intro degree member
  rw [zero degree (mem_range.mp member), zero_mul]

def tailRoom (length free : ℕ) := (2 * length - 6) * (length + free - 2)

def firstRoom (length free : ℕ) :=
  (length - 2) * (free + 1) + 2 * (length - 3) + (free + (length - 2) + tailRoom length free)

def secondRoom (length free : ℕ) :=
  (length - 2) * (free + 3).choose 2 + 2 * (length - 3) * (free + 3) + 3 * (length - 4) +
    ((free + 2).choose 2 + (length - 2) * (free + 2) + (2 * length - 7) + firstRoom length free)

def thirdPeak (length free : ℕ) :=
  (length - 3) * (free + 4).choose 2 + 2 * (length - 4) * (free + 4) + 3 * (length - 5)

theorem start_slack (long : 8 ≤ length) (enough : 2 * length ≤ free + 2)
    (near : free + 15 ≤ 6 * length) :
    free + 1 ≤ tailRoom length free ∧
    (free + 3).choose 2 + 1 ≤ firstRoom length free ∧
    (free + 6).choose 3 + (free + 6) ≤ thirdPeak length free + secondRoom length free := by
  have twice (index : ℕ) :
      (index + 1).choose 2 * 2 = (index + 1) * index := by
    simpa only [Nat.choose_one_right, Nat.add_sub_cancel] using Nat.choose_succ_right_eq (index + 1) 1
  have triple : (free + 6).choose 3 * 6 = (free + 6) * (free + 5) * (free + 4) := by
    have eq := Nat.choose_succ_right_eq (free + 6) 2
    rw [show free + 6 - 2 = free + 4 by omega] at eq
    linarith only [eq, congrArg (· * (free + 4)) (twice (free + 5))]
  let extra := length - 8
  let rest := free + 2 - 2 * length
  have len : length = extra + 8 := by unfold extra; omega
  have num : free = 2 * extra + 14 + rest := by unfold rest; omega
  let gap := 6 * length - 15 - free
  have upper : gap + free = 6 * extra + 33 := by unfold gap; omega
  have factor : 10 ≤ 2 * length - 6 := by omega
  refine ⟨le_trans (b := 10 * (length + free - 2)) (by omega) (Nat.mul_le_mul_right _ factor), ?_⟩
  unfold secondRoom thirdPeak firstRoom tailRoom
  rw [show 2 * length - 6 = 2 * extra + 10 by omega,
    show length + free - 2 = extra + 6 + free by omega,
    show length - 2 = extra + 6 by omega, show length - 3 = extra + 5 by omega,
    show length - 4 = extra + 4 by omega, show length - 5 = extra + 3 by omega,
    show 2 * length - 7 = 2 * extra + 9 by omega]
  have first := twice (free + 1)
  have second := twice (free + 2)
  have third := twice (free + 3)
  have diff : gap + rest = 4 * extra + 19 := by omega
  rw [num] at first second third triple ⊢
  constructor
  · have pay := congrArg (· * (3 * (2 * extra + rest) + 54)) diff
    linarith only [second, pay, Nat.zero_le
      (12 * extra ^ 2 + 84 * extra + 72 + gap * (3 * (2 * extra + rest) + 54))]
  · let weight := (2 * extra + rest) ^ 2 + 68 * extra + 40 * rest + 390
    have pay := congrArg (· * weight) diff
    have credit := Nat.zero_le (84 * extra ^ 2 + 594 * extra + 396 + gap * weight)
    unfold weight at pay credit
    linarith only [first, triple, pay, credit, congrArg (· * (extra + 6)) second,
      congrArg (· * (extra + 5)) third]

theorem first_pair_values (long : 8 ≤ length) (above free : ℕ) :
    jump (depth length above 1) free (above + 2 + 1) = free + 1 ∧
    fastPad (depth length above 0) (free + 1) (above + 2 + 1) +
      (fastPad (depth length above 1) free (above + 2 + 1) + tailRoom length free) =
      firstRoom length free := by
  rw [jump, fastPad_skip (start := above + 2) (by
    intro degree early; simp [depth, show ¬ above + 2 ≤ degree by omega]),
    fastPad_skip (start := above + 2) (by
      intro degree early; simp [depth, show ¬ above + 2 ≤ degree by omega]),
    fastPad_skip (start := above + 2) (by
      intro degree early; simp [depth, show ¬ above + 2 ≤ degree by omega])]
  simp (disch := omega) [sum_range_succ, depth, firstRoom, ite_eq_left,
    Nat.add_assoc, Nat.reduceAdd]
  omega

theorem second_pair_values (long : 8 ≤ length) (above free : ℕ) :
    jump (depth length above 1) (free + 2) (above + 2 + 2) = (free + 3).choose 2 + 1 ∧
    fastPad (depth length above 0) (free + 3) (above + 2 + 2) +
      (fastPad (depth length above 1) (free + 2) (above + 2 + 2) + firstRoom length free) =
      secondRoom length free := by
  rw [jump, fastPad_skip (start := above + 2) (by
    intro degree early; simp [depth, show ¬ above + 2 ≤ degree by omega]),
    fastPad_skip (start := above + 2) (by
      intro degree early; simp [depth, show ¬ above + 2 ≤ degree by omega]),
    fastPad_skip (start := above + 2) (by
      intro degree early; simp [depth, show ¬ above + 2 ≤ degree by omega])]
  have pascal := Nat.choose_succ_succ' (free + 2) 1
  rw [Nat.choose_one_right, show 1 + 1 = 2 by decide, show free + 2 + 1 = free + 3 by omega] at pascal
  simp (disch := omega) [sum_range_succ, depth, secondRoom, ite_eq_left,
    Nat.add_assoc, Nat.reduceAdd, show length - 3 + 1 = length - 2 by omega]
  omega

theorem third_pair_values (long : 8 ≤ length) (above free : ℕ) :
    jump (depth length above 0) (free + 5) (above + 2 + 3) = (free + 6).choose 3 + (free + 6) ∧
    fastPad (trimmed length above) (free + 4) (above + 2 + 3) = thirdPeak length free := by
  rw [jump, fastPad_skip (start := above + 2) (by
    intro degree early; simp [depth, show ¬ above + 2 ≤ degree by omega]),
    fastPad_skip (start := above + 2) (by
      intro degree early; simp [trimmed, depth, show ¬ above + 2 ≤ degree by omega])]
  have pascal := Nat.choose_succ_succ' (free + 5) 2
  rw [show 2 + 1 = 3 by decide, show free + 5 + 1 = free + 6 by omega] at pascal
  simp (disch := omega) [sum_range_succ, depth, trimmed, thirdPeak, ite_eq_left,
    Nat.add_assoc, Nat.reduceAdd]
  omega

theorem trimmed_support {degree : ℕ} (positive : 0 < min (trimmed length above degree) 1) :
    above + 3 ≤ degree ∧ degree < above + length := by
  unfold trimmed depth at positive
  split at positive
  · by_contra outside
    by_cases small : degree < above + 3
    · rw [show degree - above - 1 - 1 = 0 by omega, zero_mul] at positive
      omega
    rw [show length - (degree - above) = 0 by omega, mul_zero] at positive
    omega
  · omega

theorem trimmed_jump (long : 4 ≤ length) (above free order : ℕ) :
    jump (trimmed length above) (free + 1) order ≤
      fastPad (depth length (above + 1) 0) free order := by
  rw [jump, fastPad_shift]
  apply fastPad_mono
  intro degree
  cases degree with
  | zero => simp [pascal, trimmed, depth]
  | succ degree =>
    rw [pascal]
    have first := trimmed_support (length := length) (above := above) (degree := degree + 1)
    have second := trimmed_support (length := length) (above := above) (degree := degree)
    have lower := depth_A_lower (length := length) (above := above + 1) (degree := degree + 1)
    omega

theorem first_round (long : 8 ≤ length) (enough : 2 * length ≤ free + 2)
    (near : free + 15 ≤ 6 * length) (many : 1 ≤ above) :
    SlicedTail length (above + 2 + 1) (2 * above) (free + 2) (firstRoom length free) := by
  have finish := long_tail (length := length) (pairs := above + 1) (by omega) (by omega) enough
  rw [show above + 1 + 2 = above + 2 + 1 by omega, ← tailRoom] at finish
  obtain ⟨jumpEq, total⟩ := first_pair_values long above free
  have bound := (start_slack long enough near).1
  rw [← total]
  exact finish.pair (by omega) (by omega) (by omega)

theorem second_round (long : 8 ≤ length) (enough : 2 * length ≤ free + 2)
    (near : free + 15 ≤ 6 * length) (above : ℕ) :
    SlicedTail length (above + 2 + 2) (2 * above) (free + 4) (secondRoom length free) := by
  have finish := first_round (above := above + 1) long enough near (by omega)
  rw [show above + 1 + 2 + 1 = above + 2 + 2 by omega] at finish
  obtain ⟨jumpEq, total⟩ := second_pair_values long above free
  have bound := (start_slack long enough near).2.1
  rw [← total]
  exact finish.pair (by omega) (by omega) (by omega)

theorem third_round (long : 8 ≤ length) (enough : 2 * length ≤ free + 2)
    (near : free + 15 ≤ 6 * length) (above : ℕ) :
    ∃ room, fastPad (depth length above 0) (free + 5) (above + 2 + 3) < room ∧
      SlicedTail length (above + 2 + 3) (2 * above) (free + 6) room := by
  have finish := second_round long enough near (above + 1)
  rw [show above + 1 + 2 + 2 = above + 2 + 3 by omega] at finish
  obtain ⟨jumpEq, peak⟩ := third_pair_values long above free
  have bound := (start_slack long enough near).2.2
  have prev := (start_slack long enough near).2.1
  have next := trimmed_jump (length := length) (by omega) above (free + 3) (above + 2 + 3)
  rw [show free + 3 + 1 = free + 4 by omega] at next
  have total := (second_pair_values long (above + 1) free).2
  rw [show above + 1 + 2 + 2 = above + 2 + 3 by omega] at total
  have positive : 0 < secondRoom length free := by unfold secondRoom; omega
  have mid := finish.second (above := above) (by omega) positive (by omega)
  have last := mid.first (by omega) (by omega) (by
    rw [show free + 4 + 1 = free + 5 by omega]
    omega)
  rw [show free + 4 + 1 = free + 5 by omega] at last
  exact ⟨_, by omega, last⟩

end RestrictedSums.Chain
