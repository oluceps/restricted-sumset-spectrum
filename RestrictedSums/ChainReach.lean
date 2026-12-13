module

public import RestrictedSums.ChainProduct
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Polynomial

variable {layout : Layout}

def Slot.limit (slot : Slot layout) : ℕ := slot.digits.sup id

theorem Slot.loss_split (slot : Slot layout) {digit : ℕ} (mem : digit ∈ slot.digits) :
    slot.loss slot.limit = slot.loss (slot.limit - digit) + slot.loss digit := by
  have bound : digit ≤ slot.limit := Finset.le_sup (f := id) mem
  funext branch
  by_cases same : branch = slot.branch
  · simp only [loss, Pi.add_apply, ite_eq_left same]
    rw [← add_mul, ← map_add, Nat.sub_add_cancel bound]
  · simp [loss, same]

def reserve : List (Slot layout) → Factors
  | [] => 0
  | slot :: rest => slot.loss slot.limit + reserve rest

abbrev Accumulator := List ℕ → Factors

def Slot.advance (slot : Slot layout) (acc : Accumulator) : Accumulator :=
  fun digits => acc digits.tail + slot.loss (slot.limit - digits.headD 0)

theorem Slot.release (slot : Slot layout) (acc : Accumulator) (rest : List (Slot layout))
    (digits : List ℕ) {digit : ℕ} (mem : digit ∈ slot.digits) :
    acc digits + reserve (slot :: rest) =
      slot.advance acc (digit :: digits) + reserve rest + slot.loss digit := by
  rw [reserve, slot.loss_split mem]
  simp only [advance, List.tail_cons, List.headD_cons]
  ac_rfl

def Slot.move (slot : Slot layout) (state : Accumulator) : Move where
  digits := slot.digits
  weight := fun digits => slot.weight (state digits)
  base := layout.nominal slot.degree
  rate := slot.rate
  exactWeight := slot.precise
  base_pos := by exact_mod_cast slot.positive
  rate_nonneg := slot.nonneg

def program : List (Slot layout) → Accumulator → List Move
  | [], _ => []
  | slot :: rest, acc =>
    slot.move (fun digits => acc digits + reserve (slot :: rest)) ::
      program rest (slot.advance acc)

theorem program_control {slots : List (Slot layout)} (safe : slots.Pairwise Slot.Safe)
    (acc : Accumulator) (digits : List ℕ) (history : History layout)
    (past : ∀ earlier ∈ history, ∀ later ∈ slots, earlier.1.Safe later)
    (full : layout.free = acc digits + reserve slots + debits history) :
    Controlled (program slots acc) digits (damage history) := by
  induction slots generalizing acc digits history with
  | nil => exact .done _ _
  | cons slot rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp safe
    obtain ⟨upper, lower, precise⟩ := slot.weight_control history full
      (fun entry mem => past entry mem slot List.mem_cons_self)
    rw [program]
    refine .step upper lower precise ?_
    intro digit mem
    apply ih tail (slot.advance acc) (digit :: digits) ((slot, digit) :: history)
    · intro entry inside later member
      rcases List.mem_cons.mp inside with rfl | old
      · exact head later member
      · exact past entry old later (List.mem_cons_of_mem _ member)
    · rw [full, slot.release acc rest digits mem, debits, add_assoc]

inductive Selected : List (Slot layout) → History layout → Prop
  | nil : Selected [] []
  | cons {slot : Slot layout} {rest : List (Slot layout)} {digit : ℕ}
      {history : History layout} (mem : digit ∈ slot.digits) (tail : Selected rest history) :
      Selected (slot :: rest) ((slot, digit) :: history)

theorem program_value {slots : List (Slot layout)} {acc : Accumulator} {digits : List ℕ}
    {amount : ℕ} (run : Realizes (program slots acc) digits amount) :
    ∃ history state, Selected slots history ∧
      acc digits + reserve slots = state + debits history ∧
      layout.value (acc digits + reserve slots) = layout.value state + amount := by
  induction slots generalizing acc digits amount with
  | nil =>
    rw [program] at run
    cases run
    exact ⟨[], acc digits, .nil, rfl, by simp [reserve]⟩
  | cons slot rest ih =>
    rw [program] at run
    cases run with
    | @step _ _ _ digit amount mem tail =>
      obtain ⟨history, state, chosen, full, result⟩ := ih tail
      have release := slot.release acc rest digits (digit := digit) mem
      refine ⟨(slot, digit) :: history, state, .cons mem chosen, ?_, ?_⟩
      · rw [release, full, debits]
        ac_rfl
      · change layout.value (acc digits + reserve (slot :: rest)) =
          layout.value state + (digit * slot.weight (acc digits + reserve (slot :: rest)) + amount)
        rw [release, slot.value_add, slot.own_weight, result]
        ac_rfl

def Reachable (slots : List (Slot layout)) (amount : ℕ) : Prop :=
  ∃ history state, Selected slots history ∧ layout.free = state + debits history ∧
    layout.nominal 0 = layout.value state + amount

theorem reachable_of_plan {slots : List (Slot layout)} {floor : Factors}
    (saturated : layout.free = floor + reserve slots) (safe : slots.Pairwise Slot.Safe)
    {alpha room risk : ℚ} (plan : Plan alpha (program slots (fun _ => floor)) room 0 risk)
    (positive : 0 < alpha) (budget : alpha ^ 2 + 2 * risk ≤ 1)
    {amount : ℕ} (fits : (amount : ℚ) < room) : Reachable slots amount := by
  have control := program_control safe (fun _ => floor) [] []
    (by simp) (by simpa [debits] using saturated)
  obtain ⟨history, state, chosen, full, result⟩ :=
    program_value (plan.complete positive control budget fits)
  exact ⟨history, state, chosen, saturated.trans full,
    (free_value layout).symm.trans (congrArg layout.value saturated |>.trans result)⟩

def Slot.nominalMove (slot : Slot layout) : Move := slot.move fun _ => layout.free

theorem Spaced.reweight {slot : Slot layout} {room : ℚ} {top : ℕ}
    (spacing : Spaced slot.nominalMove room top) (state : Accumulator) :
    Spaced (slot.move state) room top := by
  induction spacing with
  | zero mem => exact .zero mem
  | step _ mem ordered gap ih => exact .step ih mem ordered gap

theorem Plan.reweight {alpha room slope risk : ℚ} {moves : List Move}
    (plan : Plan alpha moves room slope risk) {slots : List (Slot layout)}
    (same : moves = slots.map Slot.nominalMove) (acc : Accumulator) :
    Plan alpha (program slots acc) room slope risk := by
  induction plan generalizing slots acc with
  | done =>
    cases slots with
    | nil => exact .done
    | cons => contradiction
  | openStage _ fits sign ih => exact .openStage (ih same acc) fits sign
  | closeStage _ fits sign ih => exact .closeStage (ih same acc) fits sign
  | step _ spacing charge ih =>
    cases slots with
    | nil => contradiction
    | cons slot rest =>
      obtain ⟨rfl, tail⟩ := List.cons.inj same
      rw [program]
      exact .step (ih tail (slot.advance acc)) (spacing.reweight _) charge

theorem Spaced.nonempty {move : Move} {room : ℚ} {top : ℕ}
    (spacing : Spaced move room top) : move.digits.Nonempty := by
  cases spacing with
  | zero mem => exact ⟨_, mem⟩
  | step _ mem _ _ => exact ⟨_, mem⟩

theorem Plan.digits_nonempty {alpha room slope risk : ℚ} {moves : List Move}
    (plan : Plan alpha moves room slope risk) : ∀ move ∈ moves, move.digits.Nonempty := by
  induction plan with
  | done => simp
  | openStage _ _ _ ih | closeStage _ _ _ ih => exact ih
  | step _ spacing _ ih =>
    intro move mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact spacing.nonempty
    · exact ih _ later

theorem select_maxima (slots : List (Slot layout))
    (nonempty : ∀ slot ∈ slots, slot.digits.Nonempty) :
    ∃ history, Selected slots history ∧ debits history = reserve slots := by
  induction slots with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons slot rest ih =>
    obtain ⟨history, picked, full⟩ := ih fun entry mem =>
      nonempty entry (List.mem_cons_of_mem _ mem)
    have limit : slot.limit ∈ slot.digits := by
      obtain ⟨digit, mem, equal⟩ :=
        Finset.exists_mem_eq_sup slot.digits (nonempty slot List.mem_cons_self) id
      exact (show slot.limit = digit from equal).symm ▸ mem
    exact ⟨(slot, slot.limit) :: history, .cons limit picked, by rw [debits, reserve, full]⟩

end RestrictedSums.Chain
