module

public import RestrictedSums.CompactMasks
public import RestrictedSums.OctetBand

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

variable {length order excess remaining goal top bottom : ℕ}

def octetSeeds : ℕ → List (List ℕ)
  | 3 => [[], [4, 8, 13, 18]]
  | 4 => [[], [8, 12, 16], [5], [5, 9, 15], [6, 8]]
  | 5 => [[], [8, 13, 22], [7, 12], [9, 12], [6, 11], [8, 10]]
  | 6 => [[], [10, 16], [9], [9, 15], [8], [8, 14], [7], [7, 13]]
  | 7 => [[], [12, 19], [11], [11, 18], [10], [10, 17], [9], [9, 16], [8], [8, 15]]
  | 8 => [[], [14], [13], [12], [11], [10], [9]]
  | _ => []

def octetBase (length : ℕ) (outer : List ℕ) : Points :=
  block length ∪ (outer.map Int.ofNat).toFinset

theorem octetBase_nonneg (length : ℕ) (outer : List ℕ) :
    ∀ item ∈ octetBase length outer, 0 ≤ item := by
  intro item member
  rcases mem_union.mp member with inside | outside
  · exact (mem_Icc.mp inside).1
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp outside)
  exact Int.natCast_nonneg _

def seedCover (length order excess bottom : ℕ) : List (List ℕ) → ℕ → Bool
  | [], top => decide (top ≤ bottom)
  | outer :: rest, top =>
    let base := octetBase length outer
    let free := 2 * order + (excess - base.card)
    let upper := seedPad base free order
    let room := 6 * seedPad base (free - 6) (order - 3) +
      14 * seedPad base (free - 8) (order - 4) + 14 * seedPad base (free - 10) (order - 5)
    decide (base.card ≤ 9 ∧ base.card + 4 ≤ excess ∧ top ≤ upper) &&
      seedCover length order excess bottom rest (upper - room)

theorem seedCover_sound {seeds : List (List ℕ)} (large : 5 ≤ order) (high : excess ≤ 23)
    (checked : seedCover length order excess bottom seeds top = true)
    (above : bottom < goal) (below : goal ≤ top) :
    ∃ points : Points, points.card = 2 * order + excess ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  induction seeds generalizing top with
  | nil =>
    rw [seedCover, decide_eq_true_eq] at checked
    omega
  | cons outer rest ih =>
    rw [seedCover, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨few, space, upper⟩, later⟩ := checked
    let base := octetBase length outer
    let extra := excess - base.card
    let free := 2 * order + extra
    by_cases earlier : goal ≤ seedPad base free order -
      (6 * seedPad base (free - 6) (order - 3) + 14 * seedPad base (free - 8) (order - 4) +
        14 * seedPad base (free - 10) (order - 5))
    · exact ih later earlier
    unfold free at earlier
    have count : base.card + extra = excess := by unfold extra base; omega
    have fits (degree : ℕ) (within : degree ≤ order) :
        seedPad base (2 * order + extra - 2 * degree) (order - degree) =
          compactWeight base extra (order - degree) := by
      rw [seedPad_eq, compactWeight,
        show 2 * order + extra - 2 * degree = 2 * (order - degree) + extra by omega]
    have first := fits 3 (by omega)
    have next := fits 4 (by omega)
    have last := fits 5 large
    norm_num only [Nat.reduceMul] at first next last
    rw [first, next, last, seedPad_eq] at earlier
    rw [seedPad_eq] at upper
    obtain ⟨points, inside, number, result⟩ := octet_interval (base := base) (extra := extra)
      (amount := paddedCard base (2 * order + extra) order - goal)
      (octetBase_nonneg length outer) few (by unfold extra base; omega) (by omega) large
      (by omega)
    refine ⟨points, by omega, subset_union_left.trans inside, ?_⟩
    unfold extra base at *
    omega

def seedBand (order excess length : ℕ) :=
  let remaining := 2 * order + excess - (length + 1)
  seedCover length order excess (fastPad (blockValue (length + 1)) remaining order)
    (octetSeeds length) (fastPad (blockValue length) (remaining + 1) order)

set_option maxHeartbeats 12000000 in
theorem seed_bands_checked :
    (List.range' 15 9).all (fun excess => (List.range' 3 6).all (seedBand 5 excess)) = true ∧
    (List.range' 19 5).all (fun excess => (List.range' 3 6).all (seedBand 6 excess)) = true := by
  decide +kernel

theorem octet_short_band (long : 3 ≤ length) (short : length ≤ 8)
    (large : 5 ≤ order) (early : order < octetStart excess) (high : excess ≤ 23)
    (count : length + (remaining + 1) = 2 * order + excess)
    (above : blockCap order remaining (length + 1) < goal)
    (below : goal ≤ blockCap order (remaining + 1) length) :
    ∃ points : Points, points.card = length + (remaining + 1) ∧ block length ⊆ points ∧
      (sums order points).card = goal := by
  have checked : seedBand order excess length = true := by
    unfold octetStart at early
    rcases (show order = 5 ∨ order = 6 by split_ifs at early <;> omega) with rfl | rfl
    · have check := List.all_eq_true.mp seed_bands_checked.1 excess
        (List.mem_range'_1.mpr (by split_ifs at early <;> omega))
      exact List.all_eq_true.mp check length (List.mem_range'_1.mpr (by omega))
    · have check := List.all_eq_true.mp seed_bands_checked.2 excess
        (List.mem_range'_1.mpr (by split_ifs at early <;> omega))
      exact List.all_eq_true.mp check length (List.mem_range'_1.mpr (by omega))
  simp only [seedBand, show 2 * order + excess - (length + 1) = remaining by omega,
    fastPad_eq (blockValue_eq _), block_padded] at checked
  rw [count]
  exact seedCover_sound large high checked above below

end RestrictedSums.Chain
