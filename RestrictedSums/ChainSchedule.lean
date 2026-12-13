module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace RestrictedSums.Chain

structure Move where
  digits : Finset ℕ
  weight : List ℕ → ℕ
  base : ℚ
  rate : ℚ
  exactWeight : Bool
  base_pos : 0 < base
  rate_nonneg : 0 ≤ rate

def Move.floorFactor (move : Move) (alpha : ℚ) : ℚ :=
  if move.exactWeight then 1 else alpha

inductive Spaced (move : Move) (room : ℚ) : ℕ → Prop
  | zero (mem : 0 ∈ move.digits) : Spaced move room 0
  | step {prev next : ℕ} (earlier : Spaced move room prev)
      (mem : next ∈ move.digits) (ordered : prev ≤ next)
      (gap : (next : ℚ) * move.base ≤ prev * move.base + room) :
      Spaced move room next

inductive Controlled : List Move → List ℕ → ℚ → Prop
  | done (history : List ℕ) (damage : ℚ) : Controlled [] history damage
  | step {move : Move} {rest : List Move} {history : List ℕ} {damage : ℚ}
      (upper : (move.weight history : ℚ) ≤ move.base)
      (lower : (1 - damage) * move.base ≤ (move.weight history : ℚ))
      (precise : move.exactWeight = true → (move.weight history : ℚ) = move.base)
      (tail : ∀ digit ∈ move.digits,
        Controlled rest (digit :: history) (damage + digit * move.rate)) :
      Controlled (move :: rest) history damage

inductive Realizes : List Move → List ℕ → ℕ → Prop
  | done (history : List ℕ) : Realizes [] history 0
  | step {move : Move} {rest : List Move} {history : List ℕ} {digit amount : ℕ}
      (mem : digit ∈ move.digits)
      (tail : Realizes rest (digit :: history) amount) :
      Realizes (move :: rest) history (digit * move.weight history + amount)

inductive Plan (alpha : ℚ) : List Move → ℚ → ℚ → ℚ → Prop
  | done : Plan alpha [] 1 0 0
  | openStage {rest : List Move} {room future base slope : ℚ}
      (tail : Plan alpha rest room 0 future)
      (fits : base ≤ room) (nonneg : 0 ≤ slope) :
      Plan alpha rest base slope future
  | closeStage {rest : List Move} {room slope future target : ℚ}
      (tail : Plan alpha rest room slope future)
      (fits : target ≤ room) (nonneg : 0 ≤ target) :
      Plan alpha rest target 0 (future + target * slope)
  | step {move : Move} {rest : List Move} {room slope future : ℚ} {top : ℕ}
      (tail : Plan alpha rest room slope future)
      (digits : Spaced move room top)
      (charge : move.base * slope = move.rate) :
      Plan alpha (move :: rest) (room + top * (move.floorFactor alpha * move.base)) slope future

theorem Plan.nonneg {alpha room slope future : ℚ} {moves : List Move}
    (plan : Plan alpha moves room slope future) : 0 ≤ slope ∧ 0 ≤ future := by
  induction plan with
  | done => exact ⟨le_rfl, le_rfl⟩
  | openStage _ _ sign prev => exact ⟨sign, prev.2⟩
  | closeStage _ _ sign prev => exact ⟨le_rfl, add_nonneg prev.2 (mul_nonneg sign prev.1)⟩
  | step _ _ _ prev => exact prev

theorem Spaced.choose {move : Move} {room : ℚ} {top weight amount : ℕ}
    (digits : Spaced move room top) (upper : (weight : ℚ) ≤ move.base)
    (fits : (amount : ℚ) < room + (top : ℚ) * weight) :
    ∃ digit ∈ move.digits, digit * weight ≤ amount ∧
      (amount : ℚ) < room + (digit : ℚ) * weight := by
  induction digits with
  | zero mem => exact ⟨0, mem, by simp, fits⟩
  | @step prev next _ mem ordered gap ih =>
    by_cases accept : next * weight ≤ amount
    · exact ⟨next, mem, accept, fits⟩
    apply ih
    have bigger : (amount : ℚ) < (next : ℚ) * weight := by
      exact_mod_cast Nat.lt_of_not_ge accept
    have stepBound := mul_le_mul_of_nonneg_left upper
      (sub_nonneg.mpr (show (prev : ℚ) ≤ next by exact_mod_cast ordered))
    linarith

theorem credit_step {alpha remaining cost future change : ℚ}
    (positive : 0 < alpha) (intact : 0 ≤ remaining)
    (reserve : 0 ≤ future) (affordable : remaining * change ≤ cost)
    (budget : alpha ^ 2 + 2 * (cost + future) ≤ remaining ^ 2) :
    0 ≤ remaining - change ∧
      alpha ^ 2 + 2 * future ≤ (remaining - change) ^ 2 := by
  have pos : 0 < remaining := by
    rcases intact.eq_or_lt with zero | pos
    · rw [← zero] at budget affordable
      nlinarith
    · exact pos
  constructor
  · apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ pos
    nlinarith
  · nlinarith [sq_nonneg change]

theorem Plan.sound {alpha room slope future : ℚ} {moves : List Move}
    (plan : Plan alpha moves room slope future) (positive : 0 < alpha)
    {history : List ℕ} {damage : ℚ} {amount : ℕ}
    (control : Controlled moves history damage)
    (fits : (amount : ℚ) < room)
    (intact : 0 ≤ 1 - damage)
    (budget : alpha ^ 2 + 2 * ((amount : ℚ) * slope + future) ≤ (1 - damage) ^ 2) :
    Realizes moves history amount := by
  induction plan generalizing history damage amount with
  | done =>
    have zero : amount < 1 := by exact_mod_cast fits
    rw [show amount = 0 by omega]
    exact .done _
  | @openStage rest room future base slope _ bound sign ih =>
    apply ih control (fits.trans_le bound) intact
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) amount) sign
    linarith
  | @closeStage rest room slope future target tail bound _ ih =>
    apply ih control (fits.trans_le bound) intact
    have := mul_le_mul_of_nonneg_right fits.le tail.nonneg.1
    linarith
  | @step move rest room slope future top tail digits charge ih =>
    cases control with
    | step upper lower precise next =>
      have damageBound : alpha ≤ 1 - damage := by
        have sign := mul_nonneg (Nat.cast_nonneg (α := ℚ) amount) tail.nonneg.1
        nlinarith [tail.nonneg.2]
      have minimum : alpha * move.base ≤ (move.weight history : ℚ) :=
        (mul_le_mul_of_nonneg_right damageBound move.base_pos.le).trans lower
      have best : move.floorFactor alpha * move.base ≤ (move.weight history : ℚ) := by
        unfold Move.floorFactor
        split
        · rename_i fixed
          rw [one_mul, precise fixed]
        · exact minimum
      obtain ⟨digit, member, affordable, left⟩ := digits.choose upper
        (fits.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left best (Nat.cast_nonneg top))))
      have sub : ((amount - digit * move.weight history : ℕ) : ℚ) =
          amount - (digit : ℚ) * move.weight history := by
        rw [Nat.cast_sub affordable, Nat.cast_mul]
      have chargeBound : (1 - damage) * (digit * move.rate) ≤
          (digit : ℚ) * move.weight history * slope := by
        rw [← charge]
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α := ℚ) digit)) tail.nonneg.1
        linarith
      have reserve := add_nonneg (mul_nonneg
        (Nat.cast_nonneg (α := ℚ) (amount - digit * move.weight history)) tail.nonneg.1)
        tail.nonneg.2
      have credit := credit_step positive intact reserve chargeBound (by rw [sub]; linarith)
      rw [sub_sub] at credit
      have finish := ih (next digit member) (by rw [sub]; linarith) credit.1 credit.2
      have result := Realizes.step (move := move) member finish
      rwa [Nat.add_sub_of_le affordable] at result

theorem Plan.complete {alpha room risk : ℚ} {moves : List Move}
    (plan : Plan alpha moves room 0 risk) (positive : 0 < alpha)
    (control : Controlled moves [] 0) (budget : alpha ^ 2 + 2 * risk ≤ 1)
    {amount : ℕ} (fits : (amount : ℚ) < room) :
    Realizes moves [] amount := by
  exact plan.sound positive control fits (by simp) (by simpa using budget)

theorem Plan.complete_linear {alpha room risk : ℚ} {moves : List Move}
    (plan : Plan alpha moves room 0 risk) (positive : 0 < alpha)
    (control : Controlled moves [] 0) (budget : risk ≤ alpha * (1 - alpha))
    {amount : ℕ} (fits : (amount : ℚ) < room) :
    Realizes moves [] amount :=
  plan.complete positive control (by nlinarith [sq_nonneg (1 - alpha)]) fits

theorem Spaced.initial {move : Move} {room : ℚ} {top : ℕ}
    (included : ∀ digit ≤ top, digit ∈ move.digits) (fits : move.base ≤ room) :
    Spaced move room top := by
  induction top with
  | zero => exact .zero (included 0 le_rfl)
  | succ top ih =>
    refine .step (ih fun digit bound => included digit (by omega))
      (included _ le_rfl) (Nat.le_succ _) ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add le_rfl fits

end RestrictedSums.Chain
