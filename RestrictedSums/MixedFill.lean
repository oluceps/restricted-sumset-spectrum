module

public import RestrictedSums.MixedCheck
public import RestrictedSums.MixedRows

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Mixed

variable {order excess heads tails : ℕ}

theorem fill (large : 7 ≤ order) (far : 33 ≤ excess)
    (accepted : check order excess heads tails = true) :
    GapFilling order excess (max 11 ((excess + 25) / 7)) := by
  have constraints := accepted
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at constraints
  obtain ⟨⟨⟨many, room⟩, risk_le⟩, _⟩ := constraints
  intro base _ few
  let extra := excess - base.card
  have totalSize : base.card + extra = excess := by unfold extra; omega
  have budget : spare excess ≤ extra := by unfold spare extra; omega
  have slots : 2 * order + excess - base.card = 2 * order + extra := by omega
  obtain ⟨layout, fixed, rfl, size, placed⟩ :=
    arrange base many (room.trans (Nat.add_le_add_left budget _))
  have last : layout.nominal layout.order = 1 := by
    rw [Binary.nominal fixed size le_rfl, Nat.sub_self, compactWeight, paddedCard,
      coeff_padded_zero]
  have positive (index : ℕ) (le : index ≤ layout.order) : 0 < layout.nominal index := by
    induction le using Nat.decreasingInduction with
    | self => omega
    | of_succ index _ ih =>
      exact lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 2 * 1) ih)
        (layout.fall fixed le_rfl (by omega) index)
  obtain ⟨core, good⟩ := supply
  let program := rows good placed fixed large size (by omega) totalSize accepted positive
  dsimp only
  intro amount small
  have bound : amount < layout.nominal (program.start - 1) := by
    change amount < layout.nominal 2
    rw [Binary.nominal fixed size (by omega), compactWeight]
    rwa [slots, show 2 * layout.order + extra - 4 = 2 * (layout.order - 2) + extra by omega] at small
  have safe (test : ℕ) (start : program.start ≤ test) (_le : test ≤ layout.order) :
      program.pay * layout.nominal test + program.denom * (program.factor *
        program.tax test (layout.order + 1 - program.start)) ≤ program.denom * layout.nominal test := by
    have tax := risk_bound program fixed large (excess := excess) (by omega) test start
    have paid : program.pay + risk layout.order excess program.charge = scale :=
      Nat.sub_add_cancel risk_le
    change program.pay * layout.nominal test + scale * (1 * program.tax test
      (layout.order + 1 - 3)) ≤ scale * layout.nominal test
    rw [one_mul]
    exact (Nat.add_le_add_left tax _).trans_eq (by rw [← add_mul, paid])
  obtain ⟨points, kept, count, result⟩ := program.integer_set fixed last safe
    (by decide : 0 < scale) bound
  rw [Binary.nominal fixed size (Nat.zero_le _), Nat.sub_zero, compactWeight] at result
  exact ⟨points, kept, by omega, by rwa [slots]⟩

theorem filling (large : 7 ≤ order) (small : order ≤ 16)
    (mem : excess ∈ Sparse.exceptions order) :
    GapFilling order excess (max 11 ((excess + 25) / 7)) := by
  obtain ⟨_, _, accepted⟩ := schedule large small mem
  exact fill large (Sparse.mem_exceptions.mp mem).1 accepted

end RestrictedSums.Chain.Mixed
