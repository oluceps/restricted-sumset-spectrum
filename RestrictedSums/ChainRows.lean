module

public import RestrictedSums.ChainFloor

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Polynomial Finset

structure Rows (layout : Layout) where
  start : ℕ
  denom : ℕ
  pay : ℕ
  digits : ℕ → ℕ
  active : ℕ → Finset ℕ
  factor : ℕ
  charge : ℕ → ℕ
  state : ℕ → ℕ → ℕ[X] → Prop
  first : 1 ≤ start
  within : start ≤ layout.order
  seed : ∀ branch ∈ layout.branches, state start branch 0
  finish : ∀ branch ∈ layout.branches, ∀ loss, state (layout.order + 1) branch loss →
    ∃ points : Points, points.card = layout.width branch ∧ layout.free branch = series points + loss
  sub : ∀ degree, active degree ⊆ layout.branches
  idle : ∀ degree, start ≤ degree → degree ≤ layout.order →
    ∀ branch ∈ layout.branches, branch ∉ active degree → ∀ loss, state degree branch loss →
      state (degree + 1) branch loss
  advance : ∀ degree, start ≤ degree → degree ≤ layout.order →
    ∀ branch ∈ active degree, ∀ loss digit, state degree branch loss → digit ≤ digits degree →
    state (degree + 1) branch (loss + term (layout.width branch) degree digit)
  space : ∀ degree, start ≤ degree → degree ≤ layout.order →
    ∀ branch ∈ active degree, 2 * degree ≤ layout.width branch
  cost : ∀ degree, start ≤ degree → degree ≤ layout.order → ∀ branch ∈ layout.branches,
    ((active degree).erase branch).card * digits degree ≤ factor * charge degree
  positive : ∀ degree, start ≤ degree → degree ≤ layout.order → 0 < layout.nominal degree
  capacity : ∀ degree, start ≤ degree → degree ≤ layout.order →
    denom * layout.nominal (degree - 1) ≤
      denom * layout.nominal degree + (active degree).card * (digits degree * (pay * layout.nominal degree))

namespace Rows

variable {layout : Layout} (rows : Rows layout)

def tax (test : ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 => rows.charge (layout.order - count) *
      layout.nominal (test + (layout.order - count)) + tax test count

def Route (condition : ℕ → ℕ[X] → Prop) (room : ℕ) (cost : Slot layout → ℕ) : Prop :=
  ∃ slots : List (Slot layout), Run rows.denom rows.pay slots room ∧
    (∀ slot ∈ slots, rows.start ≤ slot.degree ∧ slot.degree ≤ layout.order) ∧
    (∀ history, Selected slots history →
      (∀ test : Slot layout, test.overlap history ≤ cost test) ∧
      ∀ branch ∈ layout.branches, ∀ loss, condition branch loss →
        ∃ points : Points, points.card = layout.width branch ∧
          layout.free branch = series points + (loss + debits history branch))

def Complete (degree count : ℕ) : Prop :=
  rows.Route (rows.state degree) (rows.denom * layout.nominal (degree - 1))
    (fun test => rows.factor * rows.tax test.degree count)

def Partial (degree count : ℕ) (remaining : Finset ℕ) : Prop :=
  rows.Route (fun branch => rows.state (if branch ∈ remaining then degree else degree + 1) branch)
    (rows.denom * layout.nominal degree +
      remaining.card * (rows.digits degree * (rows.pay * layout.nominal degree)))
    (fun test => (remaining.erase test.branch).card *
      (rows.digits degree * layout.nominal (test.degree + degree)) +
      rows.factor * rows.tax test.degree count)

theorem partial_row {degree count : ℕ} (started : rows.start ≤ degree)
    (le : degree ≤ layout.order) (tail : rows.Complete (degree + 1) count)
    (remaining : Finset ℕ) (sub : remaining ⊆ rows.active degree) :
    rows.Partial degree count remaining := by
  induction remaining using Finset.induction_on with
  | empty => simpa [Partial, Complete] using tail
  | @insert branch rest fresh ih =>
    have member := sub (mem_insert_self branch rest)
    obtain ⟨slots, run, within, guarantee⟩ := ih ((subset_insert ..).trans sub)
    let slot : Slot layout := {
      branch := branch
      degree := degree
      digits := range (rows.digits degree + 1)
      rate := 0
      precise := false
      member := rows.sub _ member
      fits := rows.space _ started le _ member
      positive := rows.positive _ started le
      nonneg := le_rfl }
    refine ⟨slot :: slots, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, Nat.succ_mul, ← add_assoc]
      exact .step run (fun _ bound => mem_range.mpr (Nat.lt_succ_of_le bound))
        (Nat.le_add_right ..)
    · intro current mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨started, le⟩
      exact within _ later
    intro history picked
    cases picked with
    | @cons _ _ digit earlier mem choice =>
      obtain ⟨cost, build⟩ := guarantee earlier choice
      have bound : digit ≤ rows.digits degree := Nat.le_of_lt_succ (mem_range.mp mem)
      constructor
      · intro test
        dsimp only
        rw [Slot.overlap]
        by_cases same : branch = test.branch
        · rw [Slot.cross, ite_eq_left (show slot.branch = test.branch from same),
            mul_zero, zero_add, ← same, erase_insert fresh]
          simpa only [← same, erase_eq_of_notMem fresh] using cost test
        rw [test.free_cross slot (show slot.branch ≠ test.branch from same),
          erase_insert_of_ne same,
          card_insert_of_notMem (fun used => fresh (mem_erase.mp used).2), Nat.succ_mul]
        have here := Nat.mul_le_mul_right (layout.nominal (test.degree + degree)) bound
        rw [add_comm (_ * _) (rows.digits _ * _), add_assoc]
        exact Nat.add_le_add here (cost test)
      · intro current inside loss prior
        by_cases same : current = branch
        · subst current
          simp only [mem_insert_self, ite_true] at prior
          have next := rows.advance _ started le _ member _ _ prior bound
          have result := build branch (rows.sub _ member) _ (by simpa only [ite_eq_right fresh] using next :
            rows.state (if branch ∈ rest then degree else degree + 1) branch
              (loss + term (layout.width branch) degree digit))
          simpa only [debits, Pi.add_apply, Slot.loss, slot, ite_true, Slot.mark, term,
            ← mul_assoc, add_assoc] using result
        simp only [mem_insert, same, false_or] at prior
        simpa only [debits, Pi.add_apply, Slot.loss, slot, ite_eq_right same, zero_add] using
          build current inside loss prior

theorem complete (last : layout.nominal layout.order = 1) (count degree : ℕ)
    (started : rows.start ≤ degree) (total : degree + count = layout.order + 1) :
    rows.Complete degree count := by
  induction count generalizing degree with
  | zero =>
    rw [show degree = layout.order + 1 by omega]
    refine ⟨[], ?_, by simp, ?_⟩
    · rw [Nat.add_sub_cancel, last, mul_one]
      exact .done
    intro history picked
    cases picked
    exact ⟨fun _ => Nat.zero_le _, fun branch member loss prior => by
      simpa [debits] using rows.finish branch member loss prior⟩
  | succ count ih =>
    have le : degree ≤ layout.order := by omega
    obtain ⟨slots, run, within, guarantee⟩ := rows.partial_row started le
      (ih (degree + 1) (by omega) (by omega)) (rows.active degree) Subset.rfl
    refine ⟨slots, .shrink run (rows.capacity degree started le), within, ?_⟩
    intro history picked
    obtain ⟨cost, build⟩ := guarantee history picked
    constructor
    · intro test
      dsimp only
      rw [tax, show layout.order - count = degree by omega, mul_add]
      refine (cost test).trans (Nat.add_le_add_right ?_ _)
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (rows.cost degree started le _ test.member)
    intro branch member loss prior
    apply build branch member
    split
    · exact prior
    · next inactive => exact rows.idle degree started le branch member inactive loss prior

theorem integer_set {base : Points} (fixed : layout.core = series base)
    (last : layout.nominal layout.order = 1)
    (budget : ∀ test, rows.start ≤ test → test ≤ layout.order →
      rows.pay * layout.nominal test + rows.denom * (rows.factor *
        rows.tax test (layout.order + 1 - rows.start)) ≤ rows.denom * layout.nominal test)
    {amount : ℕ} (positive : 0 < rows.denom)
    (fits : amount < layout.nominal (rows.start - 1)) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + layout.size ∧
      (sums layout.order points).card + amount = layout.nominal 0 := by
  obtain ⟨slots, run, within, guarantee⟩ := rows.complete last (layout.order + 1 - rows.start)
    rows.start le_rfl (Nat.add_sub_of_le (by have := rows.within; omega))
  have build : LocalSeries slots := by
    intro history selected branch member
    simpa only [zero_add] using (guarantee history selected).2 branch member 0 (rows.seed _ member)
  refine run.integer_set build fixed ?_ (Nat.mul_lt_mul_of_pos_left fits positive)
  intro history selected test member
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((guarantee history selected).1 test)) _).trans
    (budget test.degree (within test member).1 (within test member).2)

end Rows
end RestrictedSums.Chain
