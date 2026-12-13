module

public import RestrictedSums.LongBlock

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {core : Points} {size order degree count amount excess rank goal : ℕ} {loss : ℕ[X]}

def centralWeight (excess rank : ℕ) := (2 * rank + excess).choose rank

theorem central_ratio_eq (excess rank : ℕ) :
    centralWeight excess (rank + 1) * ((rank + 1) * (rank + excess + 1)) =
      (2 * rank + excess + 2) * (2 * rank + excess + 1) * centralWeight excess rank := by
  let width := 2 * rank + excess
  rw [centralWeight, centralWeight, show 2 * (rank + 1) + excess = width + 1 + 1 by
    unfold width; omega, ← Nat.mul_assoc, ← Nat.add_one_mul_choose_eq,
    show rank + excess + 1 = width + 1 - rank by unfold width; omega,
    Nat.mul_assoc, ← Nat.choose_mul_succ_eq]
  unfold width
  ring

theorem central_ratio (small : excess ≤ 6) (rank : ℕ) :
    centralWeight excess (rank + 1) ≤ 8 * centralWeight excess rank := by
  have bound : (2 * rank + excess + 2) * (2 * rank + excess + 1) ≤
      8 * ((rank + 1) * (rank + excess + 1)) := by
    nlinarith [Nat.mul_le_mul_left excess small]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos rank) (Nat.succ_pos (rank + excess)))
  rw [central_ratio_eq, Nat.mul_right_comm 8]
  exact Nat.mul_le_mul_right _ bound

theorem central_term (total : size = 2 * order + excess) (atRank : degree + rank = order)
    (digit : ℕ) : (term size degree digit).coeff order = digit * centralWeight excess rank := by
  rw [term, mul_right_comm, coeff_mul_X_pow', ite_eq_left (by omega), coeff_C_mul,
    coeff_one_add_X_pow, Nat.cast_id, centralWeight,
    show size - 2 * degree = 2 * rank + excess by omega, show order - degree = rank by omega]

theorem Ready.finish_keep (ready : Ready core size count loss) (order : ℕ) :
    ∃ points : Points, points.card = size ∧ core ⊆ points ∧
      (sums order points).card + loss.coeff order = size.choose order := by
  have enough : core.card + count ≤ size := by
    obtain ⟨_, _, state, build⟩ := ready
    rw [← state.card]
    exact build.equation.1
  obtain ⟨_, points, state, build⟩ := ready.skip (steps := size - (core.card + count)) (by omega)
  have full : points.card = size := by rw [state.card]; omega
  have equation := congrArg (fun series : ℕ[X] => series.coeff order) build.equation.2
  refine ⟨points, full, state.inside, ?_⟩
  simpa only [full, Nat.sub_self, pow_zero, mul_one, coeff_add, coeff_series,
    coeff_one_add_X_pow, Nat.cast_id] using equation.symm

theorem compact_fill (positive : 1 ≤ excess) (small : excess ≤ 6)
    (total : size = 2 * order + excess) (atRank : degree + rank = order)
    (stage : count + 5 = 2 * degree) (ready : Ready compactCore size count loss)
    (fits : amount < centralWeight excess (rank + 1)) :
    ∃ points : Points, points.card = size ∧ compactCore ⊆ points ∧
      (sums order points).card + loss.coeff order + amount = size.choose order := by
  induction rank generalizing degree count loss amount with
  | zero =>
    have final : Ready compactCore size (count + min excess 2) (loss + term size degree amount) := by
      simp only [centralWeight, zero_add, Nat.choose_one_right] at fits
      by_cases one : excess = 1
      · rw [show min excess 2 = 1 by omega]
        exact ready.step (by rw [compact_size]; omega) (by omega) (by omega) (by omega)
          (by rw [compact_size]; decide) (compact_four (by omega))
      · rw [show min excess 2 = 2 by omega]
        exact compact_steps ready stage (by omega) (by omega)
    obtain ⟨points, sizeEq, kept, result⟩ := final.finish_keep order
    rw [coeff_add, central_term total atRank, centralWeight, Nat.choose_zero_right, mul_one] at result
    exact ⟨points, sizeEq, kept, by omega⟩
  | succ rank ih =>
    have bound := central_ratio small (rank + 1)
    let weight := centralWeight excess (rank + 1)
    have enough : amount < 8 * weight := fits.trans_le bound
    have pos : 0 < weight := by omega
    have digit := (Nat.div_lt_iff_lt_mul pos).mpr enough
    have next := compact_steps ready stage (by omega) (show amount / weight ≤ 7 by omega)
    obtain ⟨points, sizeEq, kept, result⟩ := ih (degree := degree + 1) (by omega)
      (by omega) next (Nat.mod_lt amount pos)
    rw [coeff_add, central_term total atRank, ← Nat.add_assoc, Nat.add_assoc _ (_ * _),
      Nat.mul_comm (amount / weight), Nat.div_add_mod] at result
    exact ⟨points, sizeEq, kept, result⟩

theorem triple_gap (large : 2 ≤ order) (total : size = 2 * order + excess) :
    blockCap order (size - 4) 4 + centralWeight excess (order - 2) = size.choose order := by
  have gap := first_peak (length := 3) (by decide) (size - 4) order
  have first : row 3 0 = spike 2 1 := by
    funext index
    by_cases equal : index = 2
    · subst index; decide
    by_cases edge : index = 3
    · subst index; decide
    rw [row, depth, spike, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [first, fastPad_spike, ite_eq_left (by omega), one_mul,
    blockCap_of_le_three _ _ le_rfl, show 3 + (size - 4 + 1) = size by omega,
    show size - 4 = 2 * (order - 2) + excess by omega] at gap
  rw [show size - 4 = 2 * (order - 2) + excess by omega]
  exact gap

theorem compact_band (large : 3 ≤ order) (positive : 1 ≤ excess) (small : excess ≤ 6)
    (total : size = 2 * order + excess)
    (above : blockCap order (size - 4) 4 < goal) (below : goal ≤ size.choose order) :
    ∃ points : Points, points.card = size ∧ block 3 ⊆ points ∧ (sums order points).card = goal := by
  have gap := triple_gap (order := order) (by omega) total
  have start := (Ready.seed compact_independent (size := size) (by rw [compact_size]; omega)).free
    (by rw [compact_size]; omega)
  have fits : size.choose order - goal < centralWeight excess (order - 3 + 1) := by
    rw [show order - 3 + 1 = order - 2 by omega]
    omega
  obtain ⟨points, count, kept, result⟩ := compact_fill positive small total
    (degree := 3) (by omega) (by decide) start fits
  rw [coeff_zero] at result
  have inside : block 3 ⊆ compactCore.image ((-1024 : ℤ) + ·) := by decide +kernel
  refine ⟨points.image ((-1024 : ℤ) + ·),
    (card_image_of_injective _ (add_right_injective _)).trans count,
    inside.trans (image_subset_image kept), ?_⟩
  rw [sums_image_add_left, card_image_of_injective _ (add_right_injective _)]
  omega

end RestrictedSums.Chain
