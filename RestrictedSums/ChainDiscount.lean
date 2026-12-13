module

public import RestrictedSums.ChainRows

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {layout : Layout} {base : Points} {copies degree : ℕ}

theorem Layout.fall (fixed : layout.core = series base) (many : 1 ≤ copies)
    (enough : 2 * copies * layout.order ≤ layout.size) (degree : ℕ) :
    2 * copies * layout.nominal (degree + 1) ≤ layout.nominal degree := by
  by_cases le : degree + 1 ≤ layout.order
  · let left := layout.order - (degree + 1)
    let free := layout.size - 2 * (degree + 1)
    have slots : 2 * layout.order ≤ layout.size := by nlinarith
    have count : free + 2 = layout.size - 2 * degree := by unfold free; omega
    have index : left + 1 = layout.order - degree := by unfold left; omega
    have select := next_weight base free left
    have step : (free + 2) * layout.nominal (degree + 1) ≤ (left + 1) * layout.nominal degree := by
      have next := layout.nominal_padded fixed le
      have now := layout.nominal_padded fixed (show degree ≤ layout.order by omega)
      rw [← count, ← index] at now
      change (layout.nominal (degree + 1) : ℤ) = padded base free left at next
      rw [← next, ← now] at select
      exact_mod_cast select
    have space : 2 * copies * (left + 1) ≤ free + 2 := by
      rw [count, index]
      have gap := Nat.sub_add_cancel (show degree ≤ layout.order by omega)
      have scaled := congrArg (2 * copies * ·) gap
      rw [mul_add] at scaled
      have := Nat.mul_le_mul_right degree (show 2 ≤ 2 * copies by omega)
      omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos left)
    rw [← mul_assoc, mul_comm (left + 1)]
    exact (Nat.mul_le_mul_right _ space).trans step
  rw [Layout.nominal_zero (by omega), mul_zero]
  exact Nat.zero_le _

namespace Rows

variable (rows : Rows layout)

theorem tax_tail (small : ∀ degree, 4 ≤ degree → degree ≤ layout.order →
    rows.charge degree ≤ 8 * 2 ^ (degree - 4))
    (fall : ∀ index, 4 * layout.nominal (index + 1) ≤ layout.nominal index)
    (test count degree : ℕ) (start : 4 ≤ degree) (total : degree + count = layout.order + 1) :
    rows.tax test count ≤ 16 * 2 ^ (degree - 4) * layout.nominal (test + degree) := by
  induction count generalizing degree with
  | zero => exact Nat.zero_le _
  | succ count ih =>
    have prev := ih (degree + 1) (by omega) (by omega)
    rw [show degree + 1 - 4 = degree - 4 + 1 by omega, pow_succ,
      ← add_assoc test degree] at prev
    rw [tax, show layout.order - count = degree by omega]
    have bound := Nat.mul_le_mul_right (layout.nominal (test + degree))
      (small degree start (by omega))
    have next := Nat.mul_le_mul_left (8 * 2 ^ (degree - 4)) (fall (test + degree))
    linarith

def Discount (copies denom pay : ℕ) : Prop :=
  (copies = 1 ∧ pay = denom) ∨
    (2 ≤ copies ∧ pay + 1 = denom ∧ denom * ((copies - 1) * 10) ≤
      2 * copies * (2 * copies * (2 * copies)))

theorem ordinary {copies : ℕ} (many : 1 ≤ copies) :
    Discount copies 6 (if copies = 1 then 6 else 5) := by
  by_cases single : copies = 1
  · exact .inl ⟨single, ite_eq_left single⟩
  have two : 2 ≤ copies := by omega
  refine .inr ⟨two, by rw [ite_eq_right single], ?_⟩
  have square : 4 * (copies - 1) ≤ copies * copies := by
    nlinarith [Nat.sub_add_cancel many]
  have := Nat.mul_le_mul_right (copies * copies) two
  nlinarith

theorem sparse {copies : ℕ} (many : 12 ≤ copies) : Discount copies 100 99 := by
  refine .inr ⟨by omega, rfl, ?_⟩
  have square := Nat.mul_le_mul many many
  nlinarith [Nat.mul_le_mul_left copies square, Nat.sub_add_cancel (show 1 ≤ copies by omega)]

theorem discount (fixed : layout.core = series base) (mult : rows.factor = layout.branches.card - 1)
    (start : rows.start = 3) (rate : Discount layout.branches.card rows.denom rows.pay)
    (first : rows.charge 3 ≤ 6)
    (small : ∀ degree, 4 ≤ degree → degree ≤ layout.order →
      rows.charge degree ≤ 8 * 2 ^ (degree - 4))
    (many : 1 ≤ layout.branches.card)
    (enough : 2 * layout.branches.card * layout.order ≤ layout.size)
    (test : ℕ) :
    rows.pay * layout.nominal test + rows.denom * (rows.factor *
      rows.tax test (layout.order + 1 - rows.start)) ≤ rows.denom * layout.nominal test := by
  rw [start, mult]
  rcases rate with ⟨single, full⟩ | ⟨two, eqPay, cubic⟩
  · simp [single, full]
  generalize eq : layout.branches.card = copies at *
  have fall := layout.fall fixed many enough
  have slow (index : ℕ) : 4 * layout.nominal (index + 1) ≤ layout.nominal index :=
    (Nat.mul_le_mul_right _ (show 4 ≤ 2 * copies by omega)).trans (fall index)
  have large := rows.within
  rw [start] at large
  have bound : rows.tax test (layout.order + 1 - 3) ≤ 10 * layout.nominal (test + 3) := by
    have tail := rows.tax_tail small slow test (layout.order - 3) 4 le_rfl (by omega)
    rw [Nat.sub_self, pow_zero, mul_one] at tail
    rw [show layout.order + 1 - 3 = layout.order - 3 + 1 by omega, tax,
      show layout.order - (layout.order - 3) = 3 by omega]
    have step := slow (test + 3)
    rw [show test + 3 + 1 = test + 4 by omega] at step
    have := Nat.mul_le_mul_right (layout.nominal (test + 3)) first
    omega
  have paid : rows.denom * ((copies - 1) * rows.tax test (layout.order + 1 - 3)) ≤ layout.nominal test := by
    calc
      _ ≤ rows.denom * ((copies - 1) * (10 * layout.nominal (test + 3))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
      _ = rows.denom * ((copies - 1) * 10) * layout.nominal (test + 3) := by ac_rfl
      _ ≤ _ := (Nat.mul_le_mul_right _ cubic).trans (by
        rw [mul_assoc (2 * copies), mul_assoc (2 * copies)]
        exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (fall (test + 2))).trans
          (fall (test + 1)))).trans (fall test))
  exact (Nat.add_le_add_left paid _).trans_eq (by rw [← eqPay, Nat.add_mul, one_mul])

end Rows
end RestrictedSums.Chain
