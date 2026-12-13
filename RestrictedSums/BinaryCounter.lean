module

public import RestrictedSums.ChainEncoding

@[expose] public section

namespace RestrictedSums.Chain.Binary

variable {points : List ℤ} {balance value marker : ℤ}

theorem outside (far : radius points < |value|) : widths points balance value = [] := by
  rw [← scan_widths, ← scan_empty points]
  apply scan_congr
  intro count shift fits
  unfold target
  split
  · next same => exact (far.not_ge (same.2 ▸ fits.2)).elim
  · rfl

def triple (points : List ℤ) (marker : ℤ) :=
  marker :: 4 * marker :: (7 * marker + 1) :: points

theorem triple_idle (large : radius points + |value| + 1 < marker) :
    widths (triple points marker) balance value = widths points balance value := by
  have sign := abs_nonneg value
  have lower := neg_le_abs value
  have upper := le_abs_self value
  have nonneg : 0 ≤ radius points := List.sum_nonneg (by simp)
  simp (disch := rw [abs_eq_max_neg]; omega) only [triple, widths, outside, List.map_nil,
    List.append_nil]

theorem triple_live (large : radius points + |value| + 1 < marker) :
    widths (triple points marker) balance (3 * marker + value) =
      (widths points balance (value - 1)).map (fun width => width + 2) ++
      (widths points balance value).map (fun width => width + 2) := by
  have sign := abs_nonneg value
  have lower := neg_le_abs value
  have upper := le_abs_self value
  have nonneg : 0 ≤ radius points := List.sum_nonneg (by simp)
  simp (disch := rw [abs_eq_max_neg]; omega) only [triple, widths, outside, List.map_nil,
    List.append_nil, List.nil_append, List.map_map, Function.comp_def]
  congr 3 <;> omega

def twice (points : List ℤ) := points.map (fun item => 2 * item)

theorem twice_widths (points : List ℤ) (balance value : ℤ) :
    widths (twice points) balance (2 * value) = widths points balance value := by
  induction points generalizing balance value with
  | nil => simp [twice, widths]
  | cons item rest ih =>
    change widths (2 * item :: twice rest) _ _ = _
    rw [widths, widths, ← mul_sub, ← mul_add, ih, ih, ih]

theorem twice_odd (points : List ℤ) (balance value : ℤ) :
    widths (twice points) balance (2 * value + 1) = [] := by
  induction points generalizing balance value with
  | nil => simp [twice, widths, show 2 * value + 1 ≠ 0 by omega]
  | cons item rest ih =>
    change widths (2 * item :: twice rest) _ _ = _
    rw [widths, show 2 * value + 1 - 2 * item = 2 * (value - item) + 1 by omega,
      show 2 * value + 1 + 2 * item = 2 * (value + item) + 1 by omega, ih, ih, ih]
    rfl

theorem zero_mem (points : List ℤ) : 0 ∈ widths points 0 0 := by
  induction points with
  | nil => decide
  | cons item rest ih => rw [widths]; exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem single_mem {item : ℤ} (member : item ∈ points) : 1 ∈ widths points 1 item := by
  induction points with
  | nil => contradiction
  | cons head rest ih =>
    rw [widths]
    apply List.mem_append_left
    rcases List.mem_cons.mp member with rfl | mem
    · simp only [sub_self]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨0, zero_mem _, rfl⟩)
    exact List.mem_append_left _ (ih mem)

theorem nodup (unique : widths points 0 0 = [0]) : points.Nodup := by
  induction points with
  | nil => exact List.nodup_nil
  | cons item rest ih =>
    rw [widths] at unique
    have len := congrArg List.length unique
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
      zero_add] at len
    have positive := List.length_pos_of_mem (zero_mem rest)
    have right : widths rest 1 item = [] := List.length_eq_zero_iff.mp (by omega)
    refine List.nodup_cons.mpr ⟨fun mem => ?_, ih ?_⟩
    · have := single_mem mem
      rw [right] at this
      contradiction
    have left : widths rest (0 - 1) (0 - item) = [] := List.length_eq_zero_iff.mp (by omega)
    rw [left] at unique
    simpa [right] using unique

def Counter (bits : ℕ) (points : List ℤ) : Prop :=
  points.length = 6 * bits ∧ widths points 0 0 = [0] ∧
  (∃ anchor : ℤ, ∀ index : ℕ, index ≤ 2 ^ bits →
    widths points 0 (anchor + index) = List.replicate index (4 * bits)) ∧
  ∀ active : ℕ, active ≤ bits → ∀ digit : ℕ, 0 < digit → digit ≤ 2 ^ active →
    ∃ value : ℤ, widths points 0 value = List.replicate digit (4 * active)

theorem add_bit (points : List ℤ) (bound : ℤ) :
    ∃ next : List ℤ, ∃ shift : ℤ, next.length = points.length + 6 ∧
      (∀ value : ℤ, |value| ≤ radius points → widths next 0 value = widths points 0 value) ∧
      ∀ value : ℤ, |value| ≤ bound → widths next 0 (shift + value) =
        (widths points 0 (value - 2)).map (· + 4) ++
        (widths points 0 (value - 1)).map (· + 4) ++
        ((widths points 0 (value - 1)).map (· + 4) ++ (widths points 0 value).map (· + 4)) := by
  let first := 2 * radius points + |bound| + 4
  let mid := triple points first
  let second := radius mid + radius points + 3 * first + |bound| + 4
  have nonneg : 0 ≤ radius points := List.sum_nonneg (by simp)
  have positive : 0 < first := by unfold first; have := abs_nonneg bound; omega
  refine ⟨triple mid second, 3 * second + 3 * first, by simp [mid, triple], ?_, ?_⟩
  · intro value small
    have := abs_nonneg bound
    rw [triple_idle (by unfold second; omega), show mid = triple points first by rfl,
      triple_idle (by unfold first; omega)]
  intro value small
  have lower := neg_le_abs value
  have upper := le_abs_self value
  have boundLe := le_abs_self bound
  rw [add_assoc, triple_live (by unfold second; rw [abs_eq_max_neg]; omega),
    show mid = triple points first by rfl, add_sub_assoc,
    triple_live (by unfold first; rw [abs_eq_max_neg]; omega),
    triple_live (by unfold first; omega), show value - 1 - 1 = value - 2 by omega]
  simp only [List.map_append, List.map_map, Function.comp_def]

theorem construct (bits : ℕ) : ∃ points, Counter bits points := by
  induction bits with
  | zero =>
    refine ⟨[], rfl, rfl, ⟨-1, ?_⟩, ?_⟩
    · intro index small
      rcases (show index = 0 ∨ index = 1 by norm_num at small; omega) with rfl | rfl <;> decide
    intro active le digit positive small
    have : active = 0 := by omega
    subst active
    have : digit = 1 := by norm_num at small; omega
    subst digit
    exact ⟨0, rfl⟩
  | succ bits ih =>
    obtain ⟨points, count, unique, ⟨anchor, run⟩, shorter⟩ := ih
    obtain ⟨next, shift, length, idle, live⟩ :=
      add_bit (twice points) (|2 * anchor + 1| + (↑(2 ^ (bits + 1) : ℕ) : ℤ))
    have full (index : ℕ) (small : index ≤ 2 ^ (bits + 1)) :
        widths next 0 (shift + (2 * anchor + 1) + index) =
          List.replicate index (4 * (bits + 1)) := by
      rw [add_assoc, live _ (by rw [abs_eq_max_neg, abs_eq_max_neg]; omega)]
      rw [pow_succ] at small
      let half := index / 2
      have lower := run half (by unfold half; omega)
      by_cases even : index = 2 * half
      · rw [show 2 * anchor + 1 + index - 2 = 2 * (anchor + half - 1) + 1 by omega,
          show 2 * anchor + 1 + index - 1 = 2 * (anchor + half) by omega,
          show 2 * anchor + 1 + index = 2 * (anchor + half) + 1 by omega,
          twice_odd, twice_odd, twice_widths, lower]
        simp only [List.map_nil, List.nil_append, List.append_nil, List.map_replicate,
          ← List.replicate_add, show half + half = index by omega, Nat.mul_succ]
      · have odd : index = 2 * half + 1 := by unfold half at *; omega
        rw [show 2 * anchor + 1 + index - 2 = 2 * (anchor + half) by omega,
          show 2 * anchor + 1 + index - 1 = 2 * (anchor + half) + 1 by omega,
          show 2 * anchor + 1 + index = 2 * (anchor + ↑(half + 1)) by omega,
          twice_odd, twice_widths, twice_widths, lower, run _ (by omega)]
        simp only [List.map_nil, List.nil_append, List.append_nil, List.map_replicate,
          ← List.replicate_add, show half + (half + 1) = index by omega, Nat.mul_succ]
    refine ⟨next, ?_, ?_, ⟨_, full⟩, ?_⟩
    · rw [length, twice, List.length_map, count, Nat.mul_succ]
    · rw [idle 0 (by rw [abs_zero]; exact List.sum_nonneg (by simp))]
      simpa using (twice_widths points 0 0).trans unique
    intro active fits digit positive small
    by_cases last : active = bits + 1
    · subst active
      exact ⟨_, full digit small⟩
    obtain ⟨value, matchEq⟩ := shorter active (by omega) digit positive small
    have scaled := (twice_widths points 0 value).trans matchEq
    have box := valid_box (entry := (4 * active, 0, 2 * value, digit)) scaled positive.ne'
    exact ⟨_, (idle _ box.2).trans scaled⟩

end RestrictedSums.Chain.Binary
