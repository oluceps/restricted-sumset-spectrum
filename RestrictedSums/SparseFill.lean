module

public import RestrictedSums.SparseRows
public import RestrictedSums.BinaryFill

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Sparse

variable {order excess copies extra : ℕ} {base : Points}

theorem choose_copies (far : 11 * rate order < excess) :
    ∃ copies : ℕ, 12 ≤ copies ∧ excess ≤ copies * rate order ∧
      (copies - 1) * rate order < excess := by
  have existsCount : ∃ count : ℕ, excess ≤ count * rate order :=
    ⟨excess, Nat.le_mul_of_pos_right _ (by unfold rate; omega)⟩
  let copies := Nat.find existsCount
  have bound : excess ≤ copies * rate order := Nat.find_spec existsCount
  have many : 12 ≤ copies := by
    by_contra! small
    exact far.not_ge (bound.trans (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨copies, many, bound, lt_of_not_ge (Nat.find_min existsCount
    (show copies - 1 < copies by omega))⟩

theorem positions (large : 7 ≤ order) (far : 11 * rate order < excess)
    (available : excess ≤ extra + max 11 ((excess + 25) / 7))
    (many : 12 ≤ copies) (lower : (copies - 1) * rate order < excess) :
    copies * need order ≤ 2 * order + extra := by
  unfold rate at far lower
  rw [need]
  split
  · next eq =>
      subst order
      rw [show max 28 (3 * 7 + 6) = 28 by decide] at lower
      omega
  rw [max_eq_right (by omega)] at lower
  have expand := congrArg (· * order) (Nat.sub_add_cancel (show 1 ≤ copies by omega))
  rw [add_mul, one_mul] at expand
  have spare : 6 * excess ≤ 7 * extra + 25 := by omega
  nlinarith [Nat.mul_le_mul_left (copies - 1) large,
    Nat.mul_le_mul_left order many, Nat.sub_add_cancel (show 1 ≤ copies by omega)]

theorem grow {rank digit : ℕ} (many : 12 ≤ copies) (bound : excess ≤ copies * rate order)
    (checked : 100 * (12 * rate order + 4 * rank + 2) ≤
      (rank + 1) * (100 + 12 * (digit * 99))) :
    100 * (excess + 4 * rank + 2) ≤ (rank + 1) * (100 + copies * (digit * 99)) := by
  have next := Nat.mul_le_mul_left copies checked
  have offset := Nat.mul_le_mul_left (300 * rank + 100) many
  linarith

theorem budget_step {rank denom pay digit : ℕ}
    (few : base.card ≤ extra) (total : base.card + extra = excess)
    (check : denom * (excess + 4 * rank + 2) ≤ (rank + 1) * (denom + copies * (digit * pay))) :
    denom * compactWeight base extra (rank + 1) ≤
      denom * compactWeight base extra rank + copies * (digit * (pay * compactWeight base extra rank)) := by
  have ratio := ratio_four_scaled few rank
  rw [total] at ratio
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos rank)
  rw [Nat.succ_eq_add_one, mul_left_comm]
  exact (Nat.mul_le_mul_left denom ratio).trans (by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ check).trans_eq (by ring))

theorem fill_scaled {den pay : ℕ} (large : 7 ≤ order) (small : order ≤ 16) (far : 33 ≤ excess)
    (many : 1 ≤ copies) (pos : 0 < den) (discount : Rows.Discount copies den pay)
    (room : copies * need order ≤ 2 * order + excess - max 11 ((excess + 25) / 7))
    (capacity : ∀ degree, 3 ≤ degree → degree ≤ order →
      den * (excess + 4 * (order - degree) + 2) ≤
        (order - degree + 1) * (den + copies * (digits order degree * pay))) :
    GapFilling order excess (max 11 ((excess + 25) / 7)) := by
  intro base _ fixed
  let extra := excess - base.card
  have total : base.card + extra = excess := by unfold extra; omega
  have slots : 2 * order + excess - base.card = 2 * order + extra := by omega
  have budget : Binary.Budget base extra order copies den pay (digits order) :=
    fun degree start le => budget_step (by omega) total (capacity degree start le)
  obtain ⟨core, good⟩ := supply
  dsimp only
  intro amount fits
  rw [slots, show 2 * order + extra - 4 = 2 * (order - 2) + extra by omega] at fits
  obtain ⟨points, kept, number, result⟩ := (model good large small).scaled
    (amount := amount) (by omega) many (by omega) pos discount budget fits
  exact ⟨points, kept, by omega, by simpa only [slots] using result⟩

theorem filling (large : 7 ≤ order) (small : order ≤ 16) (far : 11 * rate order < excess) :
    GapFilling order excess (max 11 ((excess + 25) / 7)) := by
  have high : 33 ≤ excess := by unfold rate at far; omega
  obtain ⟨copies, many, bound, lower⟩ := choose_copies far
  have room := positions (extra := excess - max 11 ((excess + 25) / 7)) large far
    (by omega) many lower
  exact fill_scaled large small high (by omega) (by decide : 0 < 100) (Rows.sparse many)
    (by omega) (fun _ start le => grow many bound (data_at large small start le).2)

end RestrictedSums.Chain.Sparse
