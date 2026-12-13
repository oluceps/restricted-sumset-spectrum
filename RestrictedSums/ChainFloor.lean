module

public import RestrictedSums.ChainConstruction

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Polynomial Finset

variable {layout : Layout} {denom pay room amount : ℕ} {slots : List (Slot layout)}

theorem Slot.weight_mono (slot : Slot layout) (state extra : Factors) :
    slot.weight state ≤ slot.weight (state + extra) := by
  obtain ⟨more, eq⟩ := expand_product (layout.branches.erase slot.branch) state extra
  rw [weight, weight, eq, mul_add, coeff_add]
  exact Nat.le_add_right ..

inductive Run (denom pay : ℕ) : List (Slot layout) → ℕ → Prop
  | done : Run denom pay [] denom
  | shrink {slots : List (Slot layout)} {room smaller : ℕ}
      (run : Run denom pay slots room) (le : smaller ≤ room) : Run denom pay slots smaller
  | step {slot : Slot layout} {rest : List (Slot layout)} {room top : ℕ}
      (tail : Run denom pay rest room)
      (digits : ∀ digit ≤ top, digit ∈ slot.digits)
      (gap : denom * layout.nominal slot.degree ≤ room) :
      Run denom pay (slot :: rest) (room + top * (pay * layout.nominal slot.degree))

theorem Run.nonempty (run : Run denom pay slots room) :
    ∀ slot ∈ slots, slot.digits.Nonempty := by
  induction run with
  | done => simp
  | shrink _ _ ih => exact ih
  | step _ digits _ ih =>
    intro slot mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨0, digits 0 (Nat.zero_le _)⟩
    exact ih _ later

theorem spend_scaled {top weight : ℕ} (gap : denom * weight ≤ room)
    (fits : denom * amount < room + top * (denom * weight)) :
    ∃ digit rest, digit ≤ top ∧ denom * rest < room ∧ amount = digit * weight + rest := by
  by_cases zero : denom = 0
  · subst denom
    simp only [zero_mul, mul_zero, add_zero] at fits
    exact ⟨0, amount, Nat.zero_le _, by simpa using fits, by simp⟩
  have den := Nat.pos_of_ne_zero zero
  by_cases full : top * weight ≤ amount
  · refine ⟨top, amount - top * weight, le_rfl, ?_, by omega⟩
    have scaled := Nat.mul_le_mul_left denom full
    rw [mul_left_comm] at scaled
    rw [Nat.mul_sub, mul_left_comm]
    omega
  have positive : 0 < weight := by by_contra! zero; rw [show weight = 0 by omega, mul_zero] at full; omega
  have small := (Nat.div_lt_iff_lt_mul positive).mpr (lt_of_not_ge full)
  exact ⟨amount / weight, amount % weight, small.le,
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt amount positive) den).trans_le gap,
    by rw [mul_comm, Nat.div_add_mod]⟩

theorem Run.realize (run : Run denom pay slots room) {floor : Factors}
    (safe : ∀ slot ∈ slots, pay * layout.nominal slot.degree ≤ denom * slot.weight floor)
    (extra : Factors) (below : ∃ more, layout.free = floor + extra + reserve slots + more)
    (fits : denom * amount < room) :
    ∃ history state, Selected slots history ∧ floor + extra + reserve slots = state + debits history ∧
      layout.value (floor + extra + reserve slots) = layout.value state + amount := by
  induction run generalizing amount extra with
  | done =>
    have zero : amount = 0 := by
      by_contra! pos
      have := Nat.mul_le_mul_left denom (show 1 ≤ amount by omega)
      omega
    exact ⟨[], _, .nil, by rw [debits, add_zero], by rw [zero, add_zero]⟩
  | shrink _ le ih => exact ih safe extra below (fits.trans_le le)
  | @step slot rest room top _ digits gap ih =>
    let current := floor + extra + reserve (slot :: rest)
    have lower := (safe slot List.mem_cons_self).trans (Nat.mul_le_mul_left denom
      ((slot.weight_mono floor extra).trans (slot.weight_mono _ (reserve (slot :: rest)))))
    obtain ⟨more, equal⟩ := below
    have upper : slot.weight current ≤ layout.nominal slot.degree := by
      rw [← slot.free_weight, equal]
      exact slot.weight_mono ..
    obtain ⟨digit, left, bound, small, rfl⟩ := spend_scaled
      ((Nat.mul_le_mul_left denom upper).trans gap)
      (fits.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left top lower) room))
    have mem := digits digit bound
    let updated := extra + slot.loss (slot.limit - digit)
    have release : current = floor + updated + reserve rest + slot.loss digit := by
      unfold current updated
      rw [reserve, slot.loss_split mem]
      ac_rfl
    obtain ⟨history, state, picked, full, value⟩ := ih
      (fun _ later => safe _ (List.mem_cons_of_mem _ later)) updated
      ⟨slot.loss digit + more, by rw [equal, ← add_assoc, ← release]⟩ small
    refine ⟨(slot, digit) :: history, state, .cons mem picked, ?_, ?_⟩
    · change current = _
      rw [release, full, debits]; ac_rfl
    · change layout.value current = layout.value state + (digit * slot.weight current + left)
      rw [release, slot.value_add, slot.own_weight, value]
      ac_rfl

theorem Run.integer_set (run : Run denom pay slots room) (build : LocalSeries slots)
    {base : Points} (fixed : layout.core = series base)
    (safe : ∀ history, Selected slots history → ∀ slot ∈ slots,
      pay * layout.nominal slot.degree + denom * slot.overlap history ≤
        denom * layout.nominal slot.degree)
    (fits : denom * amount < room) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + layout.size ∧
      (sums layout.order points).card + amount = layout.nominal 0 := by
  obtain ⟨floor, eq⟩ := build.saturate run.nonempty
  obtain ⟨maxima, selected, full⟩ := select_maxima slots run.nonempty
  have lower (slot : Slot layout) (mem : slot ∈ slots) :
      pay * layout.nominal slot.degree ≤ denom * slot.weight floor := by
    have bound := (slot.weight_bounds maxima (state := floor) (by rwa [full])).2
    have both := (safe maxima selected slot mem).trans (Nat.mul_le_mul_left denom bound)
    rw [mul_add] at both
    omega
  obtain ⟨history, state, chosen, same, value⟩ := run.realize lower 0
    ⟨0, by simpa using eq⟩ fits
  rw [add_zero, ← eq] at same value
  rw [free_value] at value
  have reachable : Reachable slots amount := ⟨_, _, chosen, same, value⟩
  exact reachable.integer_set build fixed

end RestrictedSums.Chain
