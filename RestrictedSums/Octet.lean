module

public import RestrictedSums.CompactTail

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

def octet : List ℤ := [0, 2, 4, 7, 12, 18, 29, 66]
def octetPoints := joinGroups octet [] 1 1024 1048576 1073741824
def octetCore := octetPoints.toFinset

theorem octet_distinct : octetPoints.Nodup := by decide

theorem octet_size : octetCore.card = 8 :=
  (List.toFinset_card_of_nodup octet_distinct).trans rfl

theorem octet_packed : Packed octet [] 1 1024 1048576 1073741824 := by
  have size : (octet.length : ℤ) = 8 := by decide
  have bound : radius octet = 138 := by decide
  intro left value right other next actual last final firstFit secondFit thirdFit fourthFit same
  simp only [InBox, abs_le, size, bound, List.length_nil, Nat.cast_zero, show radius [] = 0 by rfl]
    at firstFit secondFit thirdFit fourthFit
  exact ⟨by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 3000000 in
theorem octet_independent : Independent octetCore :=
  packed_independent octet_packed octet_distinct (by decide +kernel) rfl

def octetTable : List Entry := [
  (4, -2, -113, 1), (4, -2, 15, 2), (4, -2, -1, 3), (4, -2, -43, 4),
  (4, -2, -17, 5), (4, -2, -23, 6),
  (5, 1, -89, 1), (5, 1, -75, 2), (5, 1, -65, 3), (5, 1, -53, 4),
  (5, 1, -49, 5), (5, 1, -43, 6), (5, 1, 79, 7), (5, 1, 53, 8)]

set_option maxHeartbeats 8000000 in
theorem octet_checked : checkEntries octet octetTable = true := by decide +kernel

theorem octet_entry {width digit : ℕ} {value : ℤ}
    (member : (width, balanceFor width, value, digit) ∈ octetTable) :
    Available octetCore width digit := by
  simpa only [Nat.mul_one, octetCore, octetPoints] using
    packed_pattern octet_packed octet_distinct (valid_of_check octet_checked member)
      (right := (0, 0, 0, 1)) (by rfl) (width := width) ⟨rfl, by simp⟩

theorem octet_four {digit : ℕ} (bound : digit ≤ 6) : Available octetCore 4 digit := by
  rcases (show digit = 0 ∨ digit = 1 ∨ digit = 2 ∨ digit = 3 ∨ digit = 4 ∨ digit = 5 ∨
    digit = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact octet_entry (value := -113) (by decide)
  · exact octet_entry (value := 15) (by decide)
  · exact octet_entry (value := -1) (by decide)
  · exact octet_entry (value := -43) (by decide)
  · exact octet_entry (value := -17) (by decide)
  · exact octet_entry (value := -23) (by decide)

theorem octet_five {digit : ℕ} (bound : digit ≤ 8) : Available octetCore 5 digit := by
  rcases (show digit = 0 ∨ digit = 1 ∨ digit = 2 ∨ digit = 3 ∨ digit = 4 ∨ digit = 5 ∨
    digit = 6 ∨ digit = 7 ∨ digit = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact octet_entry (value := -89) (by decide)
  · exact octet_entry (value := -75) (by decide)
  · exact octet_entry (value := -65) (by decide)
  · exact octet_entry (value := -53) (by decide)
  · exact octet_entry (value := -49) (by decide)
  · exact octet_entry (value := -43) (by decide)
  · exact octet_entry (value := 79) (by decide)
  · exact octet_entry (value := 53) (by decide)

variable {size count degree digit order rank extra amount : ℕ} {loss : ℕ[X]} {base : Points}

theorem octet_steps (ready : Ready octetCore size count loss) (large : 4 ≤ degree)
    (stage : count + 6 = 2 * degree) (space : 2 * degree + 4 ≤ size) (small : digit ≤ 14) :
    Ready octetCore size (count + 2) (loss + term size degree digit) := by
  have first := ready.step (degree := degree) (by rw [octet_size]; omega) (by omega)
    (by omega) (by omega) (by rw [octet_size]; decide)
    (octet_five (show min digit 8 ≤ 8 from min_le_right ..))
  have second := first.step (degree := degree) (by rw [octet_size]; omega) (by omega)
    (by omega) (by omega) (by rw [octet_size]; decide) (octet_four (show digit - 8 ≤ 6 by omega))
  rw [add_assoc loss, ← term_add, show min digit 8 + (digit - 8) = digit by omega] at second
  exact second

theorem compact_ratio_bound {factor : ℕ} (nonneg : ∀ item ∈ base, 0 ≤ item)
    (bound : base.card + extra + 5 * degree + 2 ≤ (degree + 1) * factor) :
    compactWeight base extra (degree + 1) ≤ factor * compactWeight base extra degree := by
  let free := 2 * degree + extra
  have prev := previous_weight base nonneg free degree (by unfold free; omega)
  have cost : ((base.card : ℤ) + free + 2 * ((degree : ℤ) + 1)) * (free + 1 - (degree : ℤ)) +
      ((degree : ℤ) + 1) * degree ≤ ((degree : ℤ) + 1) * (free + 1 - (degree : ℤ)) * factor := by
    have control : (base.card : ℤ) + free + 2 * ((degree : ℤ) + 1) + degree ≤
        ((degree : ℤ) + 1) * factor := by
      exact_mod_cast (show base.card + free + 2 * (degree + 1) + degree ≤
        (degree + 1) * factor by unfold free; omega)
    have enough : (degree : ℤ) + 1 ≤ free + 1 - (degree : ℤ) := by unfold free; omega
    linarith only [mul_le_mul_of_nonneg_right control (show (0 : ℤ) ≤ free + 1 - (degree : ℤ) by omega),
      mul_le_mul_of_nonneg_right enough (Int.natCast_nonneg degree)]
  have result : padded base (free + 2) (degree + 1) ≤ (factor : ℤ) * padded base free degree := by
    apply le_of_mul_le_mul_left _ (show 0 < ((degree : ℤ) + 1) * (free + 1 - (degree : ℤ))
      from mul_pos (by omega) (by unfold free; omega))
    rw [← mul_assoc]
    exact prev.trans (mul_le_mul_of_nonneg_right cost (by rw [← padded_coeff]; omega))
  rw [← padded_coeff, ← padded_coeff] at result
  unfold compactWeight paddedCard
  rw [show 2 * (degree + 1) + extra = free + 2 by unfold free; omega]
  exact_mod_cast result

theorem octet_ratio (nonneg : ∀ item ∈ base, 0 ≤ item) (small : base.card + extra ≤ 23)
    (rank : ℕ) :
    compactWeight base extra (rank + 2) ≤ 15 * compactWeight base extra (rank + 1) :=
  compact_ratio_bound nonneg (by omega)

def octetRoom (base : Points) (extra : ℕ) : ℕ → ℕ
  | 0 => extra + 10
  | rank + 1 => 14 * compactWeight base extra (rank + 1) + octetRoom base extra rank

theorem octet_space (nonneg : ∀ item ∈ base, 0 ≤ item) (few : base.card ≤ 9)
    (small : base.card + extra ≤ 23) (rank : ℕ) :
    compactWeight base extra (rank + 1) ≤ octetRoom base extra rank + 1 := by
  induction rank with
  | zero =>
    rw [compactWeight, paddedCard, coeff_padded_one, octetRoom]
    omega
  | succ rank ih =>
    rw [octetRoom, show rank + 1 + 1 = rank + 2 by omega]
    have := octet_ratio nonneg small rank
    omega

theorem octet_tail (nonneg : ∀ item ∈ base, 0 ≤ item) (few : base.card ≤ 9)
    (enough : 4 ≤ extra) (small : base.card + extra ≤ 23) (total : size = 2 * order + extra)
    (atRank : degree + rank = order) (large : 4 ≤ degree) (stage : count + 6 = 2 * degree)
    (ready : Ready octetCore size count loss) (fits : amount ≤ octetRoom base extra rank) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + size ∧
      (sums order points).card + (series base * loss).coeff order + amount =
        paddedCard base size order := by
  induction rank generalizing count degree loss amount with
  | zero =>
    rw [Nat.add_zero] at atRank
    subst degree
    rw [octetRoom] at fits
    obtain ⟨_, chain, state, built⟩ := octet_steps ready large stage (by omega)
      (show min amount 14 ≤ 14 from min_le_right ..)
    have length := state.card
    rw [octet_size] at length
    obtain ⟨both, kept, number, product⟩ := series_union base chain
    obtain ⟨points, inside, countEq, result⟩ := unit_finish (order := order)
      (used := base.card + chain.card) (free := size - chain.card) (by omega) (by omega)
      both number (amount - min amount 14) (by omega)
    have equation := congrArg (fun poly : ℕ[X] => (series base * poly).coeff order) built.equation.2
    simp only [mul_add, ← mul_assoc (series base) (series chain), ← product, coeff_add,
      coeff_term, ite_eq_left le_rfl, Nat.sub_self, coeff_padded_zero, mul_one] at equation
    refine ⟨points, kept.trans inside, by omega, ?_⟩
    unfold paddedCard at result ⊢
    rw [equation, ← result]
    omega
  | succ rank ih =>
    rw [octetRoom] at fits
    obtain ⟨digit, rest, bound, space, rfl⟩ :=
      peel_digit (octet_space nonneg few small rank) fits
    have next := octet_steps ready large stage (by omega) bound
    obtain ⟨points, kept, number, result⟩ := ih (degree := degree + 1) (by omega) (by omega)
      (by omega) next space
    rw [mul_add, coeff_add, coeff_term, ite_eq_left (by omega),
      show size - 2 * degree = 2 * (rank + 1) + extra by omega,
      show order - degree = rank + 1 by omega] at result
    refine ⟨points, kept, number, ?_⟩
    simpa only [Nat.add_assoc, compactWeight, paddedCard] using result

theorem octet_interval (nonneg : ∀ item ∈ base, 0 ≤ item) (few : base.card ≤ 9)
    (enough : 4 ≤ extra) (small : base.card + extra ≤ 23) (large : 5 ≤ order)
    (fits : amount ≤ 6 * compactWeight base extra (order - 3) +
      14 * compactWeight base extra (order - 4) + 14 * compactWeight base extra (order - 5)) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + (2 * order + extra) ∧
      (sums order points).card + amount = paddedCard base (2 * order + extra) order := by
  have tail : 14 * compactWeight base extra (order - 5) ≤ octetRoom base extra (order - 5) := by
    cases order - 5 with
    | zero =>
      rw [compactWeight, paddedCard, coeff_padded_zero, octetRoom]
      omega
    | succ rank => rw [octetRoom]; omega
  have room : amount ≤ 6 * compactWeight base extra (order - 3) + octetRoom base extra (order - 4) := by
    rw [show order - 4 = order - 5 + 1 by omega, octetRoom, show order - 5 + 1 = order - 4 by omega]
    omega
  have space := octet_space nonneg few small (order - 4)
  rw [show order - 4 + 1 = order - 3 by omega] at space
  obtain ⟨digit, rest, bound, within, rfl⟩ := peel_digit space room
  have start := (Ready.seed octet_independent (size := 2 * order + extra)
    (by rw [octet_size]; omega)).free (by rw [octet_size]; omega)
  have ready := start.step (degree := 3) (by rw [octet_size]; omega) (by decide)
    (by decide) (by decide) (by rw [octet_size]; decide) (octet_four bound)
  obtain ⟨points, kept, number, result⟩ := octet_tail (order := order) nonneg few enough small rfl
    (degree := 4) (rank := order - 4) (by omega) le_rfl (by decide) ready within
  rw [zero_add, coeff_term, ite_eq_left (by omega),
    show 2 * order + extra - 2 * 3 = 2 * (order - 3) + extra by omega] at result
  exact ⟨points, kept, number, by simpa only [Nat.add_assoc, compactWeight, paddedCard] using result⟩

end RestrictedSums.Chain
