module

public import RestrictedSums.ChainWords
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

abbrev Leaf := ℤ → ℤ → List ℕ

def scan : List ℤ → Leaf → List ℕ
  | [], leaf => leaf 0 0
  | point :: rest, leaf =>
      scan rest leaf ++
      (scan rest fun count value => leaf (count + 1) (value + point)).map Nat.succ ++
      (scan rest fun count value => leaf (count - 1) (value - point)).map Nat.succ

def radius (points : List ℤ) : ℤ := (points.map fun point => |point|).sum

def InBox (points : List ℤ) (count value : ℤ) : Prop :=
  |count| ≤ (points.length : ℤ) ∧ |value| ≤ radius points

theorem scan_congr {points : List ℤ} {first second : Leaf}
    (same : ∀ count value, InBox points count value → first count value = second count value) :
    scan points first = scan points second := by
  induction points generalizing first second with
  | nil => exact same 0 0 (by simp [InBox, radius])
  | cons point rest ih =>
    rw [scan, scan]
    congr 1
    · congr 1
      · apply ih
        intro count value fits
        apply same
        simp only [InBox, radius, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
          Nat.cast_one, abs_eq_max_neg] at fits ⊢
        omega
      · apply congrArg (List.map Nat.succ)
        apply ih
        intro count value fits
        apply same
        simp only [InBox, radius, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
          Nat.cast_one, abs_eq_max_neg] at fits ⊢
        omega
    · apply congrArg (List.map Nat.succ)
      apply ih
      intro count value fits
      apply same
      simp only [InBox, radius, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, abs_eq_max_neg] at fits ⊢
      omega

theorem scan_empty (points : List ℤ) : scan points (fun _ _ => []) = [] := by
  induction points with
  | nil => rfl
  | cons point rest ih => simp [scan, ih]

theorem scan_affine (points tail : List ℤ) (scale offset : ℤ) (leaf : Leaf) :
    scan (points.map (fun item => scale * item + offset) ++ tail) leaf =
      scan points fun count value => scan tail fun other shift =>
        leaf (count + other) (scale * value + offset * count + shift) := by
  induction points generalizing leaf with
  | nil => simp [scan]
  | cons point rest ih =>
    simp only [List.map_cons, List.cons_append, scan, ih]
    congr 1
    · congr 1
      apply congrArg (List.map Nat.succ)
      apply congrArg (scan rest)
      funext count value
      apply congrArg (scan tail)
      funext other shift
      congr 1 <;> ring
    · apply congrArg (List.map Nat.succ)
      apply congrArg (scan rest)
      funext count value
      apply congrArg (scan tail)
      funext other shift
      congr 1 <;> ring

def target (balance value : ℤ) (result : List ℕ) : Leaf :=
  fun count shift => if count = balance ∧ shift = value then result else []

theorem scan_target (points : List ℤ) (balance value : ℤ) (result : List ℕ) :
    scan points (target balance value result) =
      (widths points balance value).flatMap fun width => result.map (width + ·) := by
  induction points generalizing balance value with
  | nil =>
    simp only [scan, target, widths, eq_comm (a := (0 : ℤ))]
    split <;> simp
  | cons point rest ih =>
    have plus : (fun count shift => target balance value result (count + 1) (shift + point)) =
        target (balance - 1) (value - point) result := by
      funext count shift
      unfold target
      split_ifs <;> first | rfl | omega
    have minus : (fun count shift => target balance value result (count - 1) (shift - point)) =
        target (balance + 1) (value + point) result := by
      funext count shift
      unfold target
      split_ifs <;> first | rfl | omega
    rw [scan, plus, minus, widths, ih, ih, ih]
    simp only [List.flatMap_append, List.flatMap_map, List.map_flatMap, List.map_map,
      Function.comp_def, Nat.succ_add]

theorem scan_widths (points : List ℤ) (balance value : ℤ) :
    scan points (target balance value [0]) = widths points balance value := by
  rw [scan_target]
  simp

theorem valid_box {points : List ℤ} {entry : Entry} (checked : Valid points entry)
    (positive : entry.2.2.2 ≠ 0) : InBox points entry.2.1 entry.2.2.1 := by
  by_contra outside
  have empty : scan points (target entry.2.1 entry.2.2.1 [0]) = scan points (fun _ _ => []) := by
    apply scan_congr
    intro count shift fits
    unfold target
    split
    · next equal =>
        rw [equal.1, equal.2] at fits
        exact (outside fits).elim
    · rfl
  rw [scan_widths, scan_empty, show widths points _ _ = _ from checked] at empty
  exact positive (by simpa using congrArg List.length empty)

def encode (scale offset : ℤ) (entry : Entry) := scale * entry.2.2.1 + offset * entry.2.1

def Packed (first second : List ℤ) (scale offset factor shift : ℤ) : Prop :=
  ∀ left value right other next actual last final,
    InBox first left value → InBox second right other →
    InBox first next actual → InBox second last final →
    scale * value + offset * left + (factor * other + shift * right) =
      scale * actual + offset * next + (factor * final + shift * last) →
    left = next ∧ value = actual ∧ right = last ∧ other = final

def joinGroups (first second : List ℤ) (scale offset factor shift : ℤ) :=
  first.map (fun item => scale * item + offset) ++
    second.map (fun item => factor * item + shift)

variable {first second : List ℤ} {scale offset factor shift : ℤ}

theorem packed_widths (packed : Packed first second scale offset factor shift)
    {left right : Entry} (checked : Valid first left) (verified : Valid second right)
    (positive : left.2.2.2 ≠ 0) (nonzero : right.2.2.2 ≠ 0) (balance : ℤ) :
    widths (joinGroups first second scale offset factor shift) balance
        (encode scale offset left + encode factor shift right) =
      if balance = left.2.1 + right.2.1 then
        List.replicate (left.2.2.2 * right.2.2.2) (left.1 + right.1) else [] := by
  let query := target balance (encode scale offset left + encode factor shift right) [0]
  let inner : Leaf := fun count value => scan second fun other actual =>
    query (count + other) (scale * value + offset * count + (factor * actual + shift * other))
  have rewriteScan :
      widths (joinGroups first second scale offset factor shift) balance
        (encode scale offset left + encode factor shift right) = scan first inner := by
    rw [← scan_widths, joinGroups, scan_affine]
    apply congrArg (scan first)
    funext count value
    rw [← List.append_nil (second.map _), scan_affine]
    simp only [scan, add_zero, inner, query]
  rw [rewriteScan]
  have firstBox := valid_box checked positive
  have secondBox := valid_box verified nonzero
  let result := if balance = left.2.1 + right.2.1 then [0] else ([] : List ℕ)
  have split : scan first inner = scan first (target left.2.1 left.2.2.1
      (scan second (target right.2.1 right.2.2.1 result))) := by
    apply scan_congr
    intro count value fits
    unfold inner
    have eq (other actual : ℤ) (bounded : InBox second other actual) :
        query (count + other) (scale * value + offset * count + (factor * actual + shift * other)) =
        if count = left.2.1 ∧ value = left.2.2.1 then
          target right.2.1 right.2.2.1 result other actual else [] := by
      have iff : scale * value + offset * count + (factor * actual + shift * other) =
            encode scale offset left + encode factor shift right ↔
          count = left.2.1 ∧ value = left.2.2.1 ∧ other = right.2.1 ∧ actual = right.2.2.1 :=
        ⟨packed _ _ _ _ _ _ _ _ fits bounded firstBox secondBox,
          fun ⟨same, val, different, num⟩ => by rw [same, val, different, num]; rfl⟩
      simp only [query, target, iff, result]
      split_ifs <;> first | rfl | omega
    rw [target]
    split
    · next same =>
        apply scan_congr
        intro other actual bounded
        simpa only [ite_eq_left same] using eq other actual bounded
    · next different =>
        rw [← scan_empty second]
        apply scan_congr
        intro other actual bounded
        simpa only [ite_eq_right different] using eq other actual bounded
  rw [split, scan_target, scan_target]
  unfold Valid at checked verified
  rw [checked, verified]
  by_cases same : balance = left.2.1 + right.2.1
  · simp [result, same, List.flatMap_replicate, List.flatten_replicate_replicate]
  · simp [result, same]

theorem packed_independent (packed : Packed first second scale offset factor shift)
    (distinct : (joinGroups first second scale offset factor shift).Nodup)
    (left : widths first 0 0 = [0]) (right : widths second 0 0 = [0]) :
    Independent (joinGroups first second scale offset factor shift).toFinset := by
  apply independent_of_zero
  intro balance pair mem
  have result := packed_widths packed (left := (0, 0, 0, 1)) (right := (0, 0, 0, 1))
    left right (by decide) (by decide) balance
  simp only [encode, mul_zero, add_zero, mul_one] at result
  split at result
  · exact (widths_pattern distinct result).support pair mem
  · have empty := (widths_pattern distinct (width := 0) (digit := 0) result).count
    exact (Finset.card_ne_zero_of_mem mem empty).elim

theorem packed_pattern (packed : Packed first second scale offset factor shift)
    (distinct : (joinGroups first second scale offset factor shift).Nodup)
    {left right : Entry} (checked : Valid first left) (verified : Valid second right)
    {width : ℕ} (compatible : Compatible width left right) :
    Available (joinGroups first second scale offset factor shift).toFinset width
      (left.2.2.2 * right.2.2.2) := by
  by_cases zero : left.2.2.2 * right.2.2.2 = 0
  · exact .inl zero
  have result := packed_widths packed checked verified (left_ne_zero_of_mul zero)
    (right_ne_zero_of_mul zero) (balanceFor width)
  rw [ite_eq_left compatible.2.symm, compatible.1] at result
  exact .inr ⟨_, widths_pattern distinct result⟩

def SmallGroup (points : List ℤ) := points.length ≤ 64 ∧ radius points ≤ 64

theorem pack_small (small : SmallGroup first) (short : SmallGroup second) :
    Packed first second 1 1024 1048576 1073741824 := by
  intro left value right other next actual last final firstFit secondFit thirdFit fourthFit same
  simp only [InBox, abs_le] at firstFit secondFit thirdFit fourthFit
  obtain ⟨firstSize, firstRad⟩ := small
  obtain ⟨secondSize, secondRad⟩ := short
  have upper : other + 1024 * right = final + 1024 * last := by omega
  exact ⟨by omega, by omega, by omega, by omega⟩

def boundaryPoints := joinGroups seven five 1 1024 1048576 1073741824

def boundaryCore := boundaryPoints.toFinset

theorem boundary_distinct : boundaryPoints.Nodup := by decide

theorem boundary_size : boundaryCore.card = 12 :=
  (List.toFinset_card_of_nodup boundary_distinct).trans rfl

theorem boundary_packed : Packed seven five 1 1024 1048576 1073741824 :=
  pack_small (by unfold SmallGroup; decide) (by unfold SmallGroup; decide)

theorem boundary_independent : Independent boundaryCore :=
  packed_independent boundary_packed boundary_distinct independent.1 independent.2

theorem Digit.available {width digit : ℕ} (ok : Digit width digit) :
    Available boundaryCore width digit := by
  rcases ok with zero | ⟨left, right, checked, verified, compatible, rfl⟩
  · exact .inl zero
  · exact packed_pattern boundary_packed boundary_distinct checked verified compatible

end RestrictedSums.Chain
