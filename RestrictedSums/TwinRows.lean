module

public import RestrictedSums.TwinDigits
public import RestrictedSums.BinaryRows

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Twin

open Polynomial

def stop (order : ℕ) := if order ≤ 21 then 12 else 10
def pairTop (order : ℕ) := if order ≤ 21 then 48 else 100
def lastTop (order : ℕ) := if order ≤ 21 then 90 else 180
def need (order : ℕ) := 2 * order + (17 - stop order)
def width (order degree : ℕ) := min degree (stop order) + 1

def digits (order degree : ℕ) :=
  if degree < stop order then early (degree + 1)
  else if degree = order then lastTop order else pairTop order

def Stage (core : Points) (order size degree : ℕ) (loss : ℕ[X]) :=
  ∃ count, Ready core size count loss ∧
    (degree ≤ order → 0 < count ∧ count + width order degree + 1 = 2 * degree)

variable {order size degree digit : ℕ} {core : Points} {loss : ℕ[X]}

theorem checked (order : ℕ) :
    verify (stop order + 1) (pairTop order) (lastTop order) = true := by
  unfold stop pairTop lastTop
  split
  · exact tail_checked.1
  exact tail_checked.2

theorem growth (order degree : ℕ) (start : 4 ≤ degree) :
    digits order degree ≤ 8 * 2 ^ (degree - 4) := by
  by_cases small : degree ≤ 7
  · rw [digits, ite_eq_left (by unfold stop; split <;> omega), early, ite_eq_right (by omega),
      ite_eq_left (by omega)]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  by_cases short : degree < stop order
  · have le : digits order degree ≤ 12 := by rw [digits, ite_eq_left short]; unfold early; split_ifs <;> decide
    exact le.trans ((show 12 ≤ 8 * 2 ^ 1 by decide).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  have le : digits order degree ≤ 180 := by
    rw [digits, ite_eq_right short]
    unfold lastTop pairTop
    split_ifs <;> decide
  exact le.trans ((show 180 ≤ 8 * 2 ^ 5 by decide).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold stop at short; split at short <;> omega))))

theorem advance (good : Supply core) (large : 17 ≤ order) (room : need order ≤ size)
    (started : 3 ≤ degree) (le : degree ≤ order) (prior : Stage core order size degree loss)
    (bound : digit ≤ digits order degree) :
    Stage core order size (degree + 1) (loss + term size degree digit) := by
  obtain ⟨count, ready, before⟩ := prior
  obtain ⟨positive, stage⟩ := before le
  have length := good.1
  have range : 10 ≤ stop order ∧ stop order ≤ 12 := by unfold stop; split <;> omega
  unfold need at room
  unfold width at stage
  by_cases earlyStep : degree < stop order
  · rw [digits, ite_eq_left earlyStep] at bound
    rw [min_eq_left earlyStep.le] at stage
    have next := ready.step (degree := degree) (by omega) positive (by omega) stage
      (by omega) (initial good (by omega) (by omega) bound)
    exact ⟨_, next, fun _ => by unfold width; omega⟩
  rw [min_eq_right (by omega)] at stage
  rw [digits, ite_eq_right earlyStep] at bound
  by_cases last : degree = order
  · rw [ite_eq_left last] at bound
    obtain ⟨left, middle, right, first, second, third, rfl⟩ := three good (checked order) bound
    have one := ready.step (degree := degree) (by omega) positive (by omega) stage (by omega) first
    have both := one.step (degree := degree) (by omega) (by omega) (by omega) (by omega) (by omega) second
    have final := both.step (degree := degree) (by omega) (by omega) (by omega) (by omega) (by omega) third
    rw [term_add, term_add, ← add_assoc, ← add_assoc]
    exact ⟨_, final, fun _ => by omega⟩
  rw [ite_eq_right last] at bound
  obtain ⟨left, right, first, second, rfl⟩ := two good (checked order) bound
  have one := ready.step (degree := degree) (by omega) positive (by omega) stage (by omega) first
  have both := one.step (degree := degree) (by omega) (by omega) (by omega) (by omega) (by omega) second
  rw [term_add, ← add_assoc]
  exact ⟨_, both, fun _ => by unfold width; omega⟩

def model (good : Supply core) (large : 17 ≤ order) :
    Binary.Template order (need order) (digits order) where
  state := Stage core order
  space := by unfold need; omega
  first := by unfold digits stop; split <;> exact le_rfl
  growth := fun degree started _ => growth order degree started
  start := by
    intro size room
    have := good.1
    unfold need at room
    exact ⟨1, (Ready.seed good.2.1 (by omega)).free (by omega),
      fun _ => by unfold width stop; split <;> omega⟩
  next := fun _ _ room started le _ _ => advance good large room started le
  finish := by
    rintro _ _ ⟨_, ⟨_, points, _, built⟩, _⟩
    exact ⟨points, built⟩

end RestrictedSums.Chain.Twin
