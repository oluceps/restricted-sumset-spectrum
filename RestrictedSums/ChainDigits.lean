module

public import RestrictedSums.ChainSchedule
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

@[expose] public section

namespace RestrictedSums.Chain

def widths : List ℤ → ℤ → ℤ → List ℕ
  | [], balance, value => if balance = 0 ∧ value = 0 then [0] else []
  | point :: rest, balance, value =>
      widths rest balance value ++
      (widths rest (balance - 1) (value - point)).map Nat.succ ++
      (widths rest (balance + 1) (value + point)).map Nat.succ

def seven : List ℤ := [0, 1, 2, 4, 7, 13, 24]
def five : List ℤ := seven.take 5

abbrev Entry := ℕ × ℤ × ℤ × ℕ

def Valid (points : List ℤ) (entry : Entry) : Prop :=
  widths points entry.2.1 entry.2.2.1 = List.replicate entry.2.2.2 entry.1

def checkEntries (points : List ℤ) (table : List Entry) : Bool :=
  table.all fun entry =>
    widths points entry.2.1 entry.2.2.1 == List.replicate entry.2.2.2 entry.1

theorem valid_of_check {points : List ℤ} {table : List Entry}
    (checked : checkEntries points table = true) {entry : Entry} (mem : entry ∈ table) :
    Valid points entry := by
  exact eq_of_beq (List.all_eq_true.mp checked entry mem)

def sevenEntries : List Entry := [
    (0, 0, 0, 1), (1, -1, -24, 1), (2, 2, 37, 1), (3, -1, 22, 1),
    (4, -2, -12, 6), (4, 0, -36, 1), (4, 2, 0, 3), (4, 2, 12, 6),
    (5, -3, -42, 4), (5, -1, -40, 2), (5, -1, -38, 3), (5, -1, -34, 5),
    (5, -1, -32, 6), (5, -1, 14, 7), (5, 1, -14, 7), (5, 1, 34, 5)]

def fiveEntries : List Entry := [
    (0, 0, 0, 1), (1, -1, -7, 1), (2, 2, 1, 1), (3, -1, -11, 1),
    (3, -1, -9, 2), (3, -1, -5, 4), (3, -1, 1, 3), (3, 1, 3, 4),
    (5, -1, -12, 1), (3, 1, 9, 2), (3, 1, -1, 3)]

set_option maxHeartbeats 2000000 in
theorem seven_checked : checkEntries seven sevenEntries = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem five_checked : checkEntries five fiveEntries = true := by decide +kernel

theorem independent : widths seven 0 0 = [0] ∧ widths five 0 0 = [0] :=
  ⟨valid_of_check seven_checked (entry := (0, 0, 0, 1)) (by exact List.mem_cons_self),
   valid_of_check five_checked (entry := (0, 0, 0, 1)) (by exact List.mem_cons_self)⟩

def balanceFor (width : ℕ) : ℤ := if width % 2 = 0 then -2 else 1

def Compatible (width : ℕ) (left right : Entry) : Prop :=
  left.1 + right.1 = width ∧ left.2.1 + right.2.1 = balanceFor width

def Digit (width digit : ℕ) : Prop :=
  digit = 0 ∨ ∃ left right : Entry, Valid seven left ∧ Valid five right ∧
    Compatible width left right ∧ digit = left.2.2.2 * right.2.2.2

def choices (width : ℕ) : List ℕ :=
  0 :: sevenEntries.flatMap fun left =>
    (fiveEntries.filter fun right =>
      left.1 + right.1 == width && left.2.1 + right.2.1 == balanceFor width).map
      fun right => left.2.2.2 * right.2.2.2

theorem choices_valid {width digit : ℕ} (mem : digit ∈ choices width) : Digit width digit := by
  rcases List.mem_cons.mp mem with zero | rest
  · exact .inl zero
  obtain ⟨left, first, other⟩ := List.mem_flatMap.mp rest
  obtain ⟨right, selected, equal⟩ := List.mem_map.mp other
  obtain ⟨second, matchPair⟩ := List.mem_filter.mp selected
  rw [Bool.and_eq_true] at matchPair
  obtain ⟨size, balance⟩ := matchPair
  exact .inr ⟨left, right, valid_of_check seven_checked first, valid_of_check five_checked second,
    ⟨eq_of_beq size, eq_of_beq balance⟩, equal.symm⟩

inductive DigitSum : List ℕ → ℕ → Prop
  | zero : DigitSum [] 0
  | add {width digit total : ℕ} {rest : List ℕ}
      (head : Digit width digit) (tail : DigitSum rest total) :
      DigitSum (width :: rest) (digit + total)

def possible : List ℕ → ℕ → Bool
  | [], total => total == 0
  | width :: rest, total =>
    (choices width).any fun digit => decide (digit ≤ total) && possible rest (total - digit)

theorem possible_sound {steps : List ℕ} {total : ℕ} (test : possible steps total = true) :
    DigitSum steps total := by
  induction steps generalizing total with
  | nil =>
    rw [possible, beq_iff_eq] at test
    rw [test]
    exact .zero
  | cons width rest ih =>
    rw [possible, List.any_eq_true] at test
    obtain ⟨digit, member, test⟩ := test
    rw [Bool.and_eq_true, decide_eq_true_eq] at test
    have result := DigitSum.add (choices_valid member) (ih test.2)
    rwa [Nat.add_sub_of_le test.1] at result

def fixed (steps : List ℕ) (limit : ℕ) (value : ℕ) (positive : 0 < value) : Move where
  digits := ((List.range (limit + 1)).filter (possible steps)).toFinset
  weight := fun _ => value
  base := value
  rate := 0
  exactWeight := true
  base_pos := by exact_mod_cast positive
  rate_nonneg := le_rfl

theorem fixed_control {steps : List ℕ} {limit value : ℕ} {positive : 0 < value}
    {rest : List Move} {history : List ℕ}
    (tail : ∀ digit, Controlled rest (digit :: history) 0) :
    Controlled (fixed steps limit value positive :: rest) history 0 := by
  refine .step le_rfl (by simp [fixed]) (fun _ => rfl) ?_
  intro digit _
  simpa [fixed] using tail digit

theorem fixed_spaced {steps : List ℕ} {limit value : ℕ} {positive : 0 < value}
    {room : ℚ} (checked : (List.range (limit + 1)).all (possible steps) = true)
    (fits : (value : ℚ) ≤ room) :
    Spaced (fixed steps limit value positive) room limit := by
  refine Spaced.initial ?_ fits
  intro digit bound
  have mem := List.mem_range.mpr (show digit < limit + 1 by omega)
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem, List.all_eq_true.mp checked digit mem⟩)

theorem fixed_valid {steps : List ℕ} {limit value digit : ℕ} {positive : 0 < value}
    (member : digit ∈ (fixed steps limit value positive).digits) : DigitSum steps digit := by
  exact possible_sound (List.mem_filter.mp (List.mem_toFinset.mp member)).2

set_option maxHeartbeats 2000000 in
theorem fifth_checked : (List.range (59 + 1)).all (possible [8, 7, 6]) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem sixth_checked : (List.range (44 + 1)).all (possible [7, 6, 5, 4]) = true := by
  decide +kernel

def fifth : Move := fixed [8, 7, 6] 59 35 (by decide)
def sixth : Move := fixed [7, 6, 5, 4] 44 1 (by decide)

theorem boundary_plan : Plan 1 [fifth, sixth] 2110 0 0 := by
  have last : Plan 1 [sixth] (1 + 44 * (1 * 1)) 0 0 := by
    simpa [Move.floorFactor, fixed, sixth] using
      (Plan.step (alpha := 1) .done
        (fixed_spaced (positive := show 0 < 1 by decide) sixth_checked (by norm_num))
        (by simp [fixed]))
  have result := Plan.step last
    (fixed_spaced (positive := show 0 < 35 by decide) fifth_checked (by norm_num))
    (by simp [fixed])
  norm_num [Move.floorFactor, fixed, fifth] at result ⊢
  exact result

theorem boundary_digits {amount : ℕ} (bound : amount ≤ 2109) :
    ∃ high low : ℕ, DigitSum [8, 7, 6] high ∧ DigitSum [7, 6, 5, 4] low ∧
      amount = 35 * high + low := by
  have control : Controlled [fifth, sixth] [] 0 :=
    fixed_control fun _ => fixed_control fun _ => .done _ _
  have fits : (amount : ℚ) < 2110 := by exact_mod_cast (show amount < 2110 by omega)
  have result := boundary_plan.complete (by norm_num) control (by norm_num) fits
  cases result with
  | @step _ _ _ high _ highMem tail =>
    cases tail with
    | @step _ _ _ low _ lowMem final =>
      cases final
      exact ⟨high, low, fixed_valid highMem, fixed_valid lowMem,
        by simp [fifth, sixth, fixed, Nat.mul_comm]⟩

end RestrictedSums.Chain
