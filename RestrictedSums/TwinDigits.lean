module

public import RestrictedSums.BinaryPacking

@[expose] public section

namespace RestrictedSums.Chain.Twin

def second : List ℤ := [0, 2, 4, 7, 12, 18, 29, 51]

def leftExtra : List Entry := [
  (4, 0, -93, 1), (4, 2, -15, 2), (5, -3, -125, 1), (5, -3, -115, 2),
  (5, -3, -111, 3), (5, -3, -61, 4), (5, -3, -89, 6), (6, -2, -123, 1),
  (6, -2, -118, 2), (6, 0, -107, 1), (6, 0, -85, 4), (7, -5, -136, 1),
  (7, -5, -134, 2), (7, -3, -122, 2), (7, -3, 20, 3)]

def leftEntries := octetTable ++ Binary.extraEntries ++ leftExtra

def rightEntries : List Entry := [
  (0, 0, 0, 1), (1, -1, -51, 1), (1, 1, 51, 1), (2, 2, 80, 1),
  (3, -3, -98, 1), (3, 3, 16, 1), (5, -3, -52, 7), (5, -1, -38, 12),
  (5, 1, -50, 3), (5, 1, 74, 4), (5, 1, -28, 8), (5, 1, 42, 11),
  (5, 1, 38, 12), (5, 3, -38, 1), (5, 3, 94, 3), (5, 3, 42, 5),
  (5, 3, 52, 7), (6, -4, -46, 5), (6, -2, -89, 5), (6, 4, 93, 3), (6, 4, 46, 5)]

set_option maxHeartbeats 12000000 in
theorem extra_checked : checkEntries octet leftExtra = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem right_checked : checkEntries second rightEntries = true := by decide +kernel

theorem left_checked : checkEntries octet leftEntries = true := by
  simp only [leftEntries, checkEntries, List.all_append, Bool.and_eq_true]
  exact ⟨⟨octet_checked, Binary.extra_checked⟩, extra_checked⟩

def products (leftTable rightTable : List Entry) (width : ℕ) : List ℕ :=
  0 :: (leftTable.flatMap fun left =>
    (rightTable.filter fun right =>
      left.1 + right.1 == width && left.2.1 + right.2.1 == balanceFor width).map
      fun right => left.2.2.2 * right.2.2.2).eraseDups

def Group (length : ℕ) (table : ℕ → List ℕ) (core : Points) :=
  core.card = length ∧ Independent core ∧
    ∀ width digit, digit ∈ table width → Available core width digit

theorem group {firstPoints secondPoints : List ℤ} {leftTable rightTable : List Entry}
    (leftCheck : checkEntries firstPoints leftTable = true)
    (rightCheck : checkEntries secondPoints rightTable = true)
    (leftZero : (0, 0, 0, 1) ∈ leftTable) (rightZero : (0, 0, 0, 1) ∈ rightTable) :
    ∃ core, Group (firstPoints.length + secondPoints.length) (products leftTable rightTable) core := by
  obtain ⟨offset, factor, shift, packed⟩ := Binary.pack firstPoints secondPoints
  have left := valid_of_check leftCheck leftZero
  have right := valid_of_check rightCheck rightZero
  have distinct := Binary.nodup (Binary.packed_zero packed left right)
  refine ⟨_, ?_, packed_independent packed distinct left right, ?_⟩
  · rw [List.toFinset_card_of_nodup distinct, joinGroups, List.length_append,
      List.length_map, List.length_map]
  intro width digit member
  rcases List.mem_cons.mp member with zero | rest
  · exact .inl zero
  obtain ⟨first, mem, more⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp rest)
  obtain ⟨last, chosen, rfl⟩ := List.mem_map.mp more
  obtain ⟨other, eq⟩ := List.mem_filter.mp chosen
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at eq
  exact packed_pattern packed distinct (valid_of_check leftCheck mem)
    (valid_of_check rightCheck other) eq

def options := products leftEntries rightEntries

def Supply := Group 16 options

theorem supply : ∃ core, Supply core := group left_checked right_checked (by decide) (by decide)

def test (width limit : ℕ) := (List.range (limit + 1)).all fun digit =>
  (options width).contains digit

def early (width : ℕ) := if width = 4 then 6 else if width ≤ 8 then 8 else 12

theorem initial_checked : (List.range 9).all (fun index =>
    test (index + 4) (early (index + 4))) = true := by decide +kernel

def sumsOf (first last : List ℕ) :=
  first.flatMap fun digit => last.map (digit + ·)

def covers (values : List ℕ) (limit : ℕ) :=
  (List.range (limit + 1)).all (fun digit => values.contains digit)

def verify (width pair triple : ℕ) :=
  let two := sumsOf (options width) (options (width - 1))
  covers two pair && covers (sumsOf two.eraseDups (options (width - 2))) triple

set_option maxHeartbeats 4000000 in
theorem tail_checked : verify 13 48 90 = true ∧ verify 11 100 180 = true := by
  decide +kernel

variable {core : Points} {width digit limit pair triple : ℕ} {values : List ℕ}

theorem initial (good : Supply core) (low : 4 ≤ width) (high : width ≤ 12)
    (bound : digit ≤ early width) : Available core width digit := by
  have found := List.all_eq_true.mp initial_checked (width - 4) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel low] at found
  exact good.2.2 _ _ (List.contains_iff_mem.mp
    (List.all_eq_true.mp found digit (List.mem_range.mpr (by omega))))

theorem covered (checked : covers values limit = true) (bound : digit ≤ limit) :
    digit ∈ values :=
  List.contains_iff_mem.mp (List.all_eq_true.mp checked digit (List.mem_range.mpr (by omega)))

theorem split {first last : List ℕ} (mem : digit ∈ sumsOf first last) :
    ∃ left ∈ first, ∃ right ∈ last, left + right = digit := by
  obtain ⟨left, member, rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨right, other, eq⟩ := List.mem_map.mp rest
  exact ⟨_, member, _, other, eq⟩

theorem two (good : Supply core) (checked : verify width pair triple = true)
    (bound : digit ≤ pair) :
    ∃ left right, Available core width left ∧ Available core (width - 1) right ∧
      left + right = digit := by
  simp only [verify, Bool.and_eq_true] at checked
  obtain ⟨_, first, _, last, eq⟩ := split (covered checked.1 bound)
  exact ⟨_, _, good.2.2 _ _ first, good.2.2 _ _ last, eq⟩

theorem three (good : Supply core) (checked : verify width pair triple = true)
    (bound : digit ≤ triple) :
    ∃ left middle right, Available core width left ∧ Available core (width - 1) middle ∧
      Available core (width - 2) right ∧ left + middle + right = digit := by
  simp only [verify, Bool.and_eq_true] at checked
  obtain ⟨_, both, _, last, rfl⟩ := split (covered checked.2 bound)
  obtain ⟨_, first, _, next, rfl⟩ := split (List.mem_eraseDups.mp both)
  exact ⟨_, _, _, good.2.2 _ _ first, good.2.2 _ _ next, good.2.2 _ _ last, rfl⟩

end RestrictedSums.Chain.Twin
