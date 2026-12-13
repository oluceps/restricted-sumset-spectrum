/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import RestrictedSums.Decision
public import Mathlib.Computability.TuringMachine.Computable

/-!
# The promise problem in a Turing machine model

Under the promise of Problem 5 every instance is a yes-instance in a group of unbounded
exponent, so the constant answer `true` is correct on all promised inputs, whatever their
encoding. `promiseMachine` is a two-stack machine in Mathlib's `FinTM2` model that computes this
constant answer. Mathlib's model requires every stack except the output stack to be empty when
the machine halts, so the machine must pop its whole input. It halts after `n + 1` steps on an
input of length `n`, which is linear time rather than constant time. Each step of the model runs
the statement block of one label. Here the block pops one symbol without inspecting it and then
either jumps back or pushes `true` and halts.
-/

@[expose] public section

namespace RestrictedSums.Decision

open Turing

/-- A two-stack machine that pops its input stack until it is empty, then pushes `true` onto the
output stack and halts. Stack `false` holds the input and stack `true` the output. -/
def promiseMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := TM2.Stmt.pop false (fun _ symbol => symbol.isSome)
    (TM2.Stmt.branch id (TM2.Stmt.goto fun _ => ())
      (TM2.Stmt.push true (fun _ => true) TM2.Stmt.halt))

/-- The configuration about to pop the remaining input `rest`, with an empty output stack. -/
def promiseCfg (rest : List Bool) (state : Bool) : promiseMachine.Cfg :=
  (⟨some (), state, fun k => cond k [] rest⟩ : TM2.Cfg (fun _ : Bool => Bool) Unit Bool)

/-- The machine starts by popping the whole input. -/
theorem promiseMachine_init (input : List Bool) :
    initList promiseMachine input = promiseCfg input false := by
  simp only [initList, promiseCfg]
  congr 1
  funext k
  cases k <;> rfl

/-- One step pops one input symbol. -/
theorem promiseMachine_step_cons (symbol : Bool) (rest : List Bool) (state : Bool) :
    promiseMachine.step (promiseCfg (symbol :: rest) state) = some (promiseCfg rest true) := by
  simp only [FinTM2.step, promiseCfg, promiseMachine, TM2.step, TM2.stepAux, Bool.cond_false,
    List.head?_cons, List.tail_cons, Option.isSome_some, id, Bool.cond_true]
  refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_)
  funext k
  cases k <;> rfl

/-- On an empty input stack the machine outputs `[true]` and halts. -/
theorem promiseMachine_step_nil (state : Bool) :
    promiseMachine.step (promiseCfg [] state) = some (haltList promiseMachine [true]) := by
  simp only [FinTM2.step, promiseCfg, promiseMachine, TM2.step, TM2.stepAux, haltList, Bool.cond_false,
    List.head?_nil, List.tail_nil, Option.isSome_none, id]
  refine congrArg some (congrArg (TM2.Cfg.mk _ _) ?_)
  funext k
  cases k <;> rfl

/-- From the configuration with remaining input `rest`, the machine halts with output `[true]`
after `rest.length + 1` steps. -/
theorem promiseMachine_run (rest : List Bool) (state : Bool) :
    (flip bind promiseMachine.step)^[rest.length + 1] (some (promiseCfg rest state)) =
      some (haltList promiseMachine [true]) := by
  induction rest generalizing state with
  | nil => exact promiseMachine_step_nil state
  | cons symbol rest ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind promiseMachine.step)^[rest.length + 1]
      (promiseMachine.step (promiseCfg (symbol :: rest) state)) = _
    rw [promiseMachine_step_cons]
    exact ih true

/-- `promiseMachine` computes the constant answer `true` on every binary input of length `n` in
at most `n + 1` steps. -/
noncomputable def promiseDecider :
    TM2ComputableInPolyTime (fun input : List Bool => input) Computability.encodeBool
      (fun _ => true) where
  tm := promiseMachine
  inputAlphabet := Equiv.refl (promiseMachine.Γ promiseMachine.k₀)
  outputAlphabet := Equiv.refl (promiseMachine.Γ promiseMachine.k₁)
  time := Polynomial.X + 1
  outputsFun input :=
    { steps := input.length + 1
      evals_in_steps := by
        have start : initList promiseMachine
            (List.map (Equiv.refl (promiseMachine.Γ promiseMachine.k₀)).invFun input) =
              promiseCfg input false := by
          rw [← promiseMachine_init]
          congr 1
          exact List.map_id input
        exact (congrArg (fun c => (flip bind promiseMachine.step)^[input.length + 1] (some c))
          start).trans (promiseMachine_run input false)
      steps_le_m := by simp }

variable {group : Type*} [AddCommGroup group]

/-- In a group of unbounded exponent every admissible instance of Problem 5 is a yes-instance,
and a Turing machine that pops its input without inspecting it and answers `true` halts within
`n + 1` steps on binary inputs of length `n`. -/
theorem promise_linear_time (unbounded : UnboundedExponent group) :
    (∃ decider : TM2ComputableInPolyTime (fun input : List Bool => input)
        Computability.encodeBool (fun _ => true),
      ∀ length, decider.time.eval length = length + 1) ∧
      ∀ order size goal, Admissible order size goal → Attainable group order size goal :=
  ⟨⟨promiseDecider, fun length => by simp [promiseDecider]⟩,
    fun _ _ _ valid => promised unbounded valid⟩

end RestrictedSums.Decision
