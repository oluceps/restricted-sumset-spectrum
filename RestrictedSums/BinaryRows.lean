module

public import RestrictedSums.BinaryPacking
public import RestrictedSums.ChainDiscount

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Binary

open Finset Polynomial

variable {bits degree digit size order copies extra amount : ℕ} {core base : Points}
  {loss : ℕ[X]} {layout : Layout}

def width (bits degree : ℕ) := min (degree + 1) (4 * bits + 15)

def digits (bits degree : ℕ) :=
  if degree = 3 then 6 else if degree < 12 then 8 else 2 ^ min bits (degree / 4)

theorem growth (bits degree : ℕ) (large : 4 ≤ degree) :
    digits bits degree ≤ 8 * 2 ^ (degree - 4) := by
  rw [digits, ite_eq_right (by omega)]
  split
  · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show min bits (degree / 4) ≤ degree - 4 by omega)).trans
      (Nat.le_mul_of_pos_left _ (by decide))

theorem available (good : Supply core bits) (positive : 1 ≤ bits) (large : 3 ≤ degree)
    (small : digit ≤ digits bits degree) : Available core (width bits degree) digit := by
  by_cases early : degree < 12
  · have room : digit ≤ top (degree + 1) := by
      unfold top digits at *
      split_ifs at * <;> omega
    rw [show width bits degree = degree + 1 + 4 * 0 by unfold width; omega]
    exact good.2.2 _ _ _ (by omega) (by omega) (Nat.zero_le _) (by simpa using room)
  let active := min bits (degree / 4)
  let rest := width bits degree - 4 * active
  have shape : rest + 4 * active = width bits degree ∧ 1 ≤ rest ∧ rest ≤ 15 ∧ 0 < active := by
    unfold rest active width
    omega
  rw [← shape.1]
  apply good.2.2 _ _ _ shape.2.1 shape.2.2.1 (min_le_left ..)
  rw [ite_eq_right shape.2.2.2.ne']
  simpa only [digits, ite_eq_right (show degree ≠ 3 by omega), ite_eq_right early] using small

def need (order bits : ℕ) := max (2 * order + 2 * bits) (order + 14 + 6 * bits)

def Stage (core : Points) (bits size degree : ℕ) (loss : ℕ[X]) :=
  ∃ count, 0 < count ∧ count + width bits degree + 1 ≤ 2 * degree ∧
    Ready core size count loss

theorem seed (good : Supply core bits) (large : 3 ≤ order) (room : need order bits ≤ size) :
    Stage core bits size 3 0 := by
  have length := good.1
  unfold need at room
  exact ⟨1, by decide, by unfold width; omega,
    (Ready.seed good.2.1 (by omega)).free (by omega)⟩

theorem advance (good : Supply core bits) (positive : 1 ≤ bits)
    (large : 3 ≤ degree) (le : degree ≤ order) (room : need order bits ≤ size)
    (prior : Stage core bits size degree loss) (small : digit ≤ digits bits degree) :
    Stage core bits size (degree + 1) (loss + term size degree digit) := by
  obtain ⟨count, started, before, ready⟩ := prior
  let steps := 2 * degree - (count + width bits degree + 1)
  have equal : count + steps + width bits degree + 1 = 2 * degree := by unfold steps; omega
  have length := good.1
  have fits : core.card + (count + steps) < size := by unfold need width at *; omega
  have next := (ready.skip (steps := steps) fits.le).step fits (by omega) (by omega)
    equal (by unfold width; omega) (available good positive large small)
  exact ⟨_, by omega, by unfold width at *; omega, next⟩

def payoff (copies : ℕ) := if copies = 1 then 6 else 5

def Budget (base : Points) (extra order copies denom pay : ℕ) (caps : ℕ → ℕ) :=
  ∀ degree, 3 ≤ degree → degree ≤ order →
    denom * compactWeight base extra (order - degree + 1) ≤
      denom * compactWeight base extra (order - degree) +
      copies * (caps degree * (pay * compactWeight base extra (order - degree)))

abbrev CanPay (base : Points) (extra order copies : ℕ) :=
  Budget base extra order copies 6 (payoff copies)

abbrev Capacity (base : Points) (extra order bits copies : ℕ) :=
  CanPay base extra order copies (digits bits)

theorem split_widths {minimum : ℕ} (many : 1 ≤ copies) (room : copies * minimum ≤ size) :
    ∃ layout : Layout, layout.core = series base ∧ layout.order = order ∧
      layout.size = size ∧ layout.branches.card = copies ∧
      ∀ branch ∈ layout.branches, minimum ≤ layout.width branch := by
  let width := fun branch : ℕ =>
    minimum + if branch = 0 then size - copies * minimum else 0
  refine ⟨⟨order, series base, range copies, width⟩, rfl, rfl, ?_, card_range _,
    fun _ _ => Nat.le_add_right ..⟩
  simp only [Layout.size, width, sum_add_distrib, sum_const, card_range, smul_eq_mul,
    sum_ite_eq', mem_range, ite_eq_left (show 0 < copies from many)]
  omega

theorem nominal (fixed : layout.core = series base) (total : layout.size = 2 * layout.order + extra)
    (le : degree ≤ layout.order) :
    layout.nominal degree = compactWeight base extra (layout.order - degree) := by
  rw [Layout.nominal, fixed, mul_right_comm, coeff_mul_X_pow', ite_eq_left le,
    show layout.size - 2 * degree = 2 * (layout.order - degree) + extra by omega]
  rfl

structure Template (order minimum : ℕ) (caps : ℕ → ℕ) where
  state : ℕ → ℕ → ℕ[X] → Prop
  space : 2 * order ≤ minimum
  first : caps 3 ≤ 6
  growth : ∀ degree, 4 ≤ degree → degree ≤ order → caps degree ≤ 8 * 2 ^ (degree - 4)
  start : ∀ size, minimum ≤ size → state size 3 0
  next : ∀ size degree, minimum ≤ size → 3 ≤ degree → degree ≤ order →
    ∀ loss digit, state size degree loss → digit ≤ caps degree →
      state size (degree + 1) (loss + term size degree digit)
  finish : ∀ size loss, state size (order + 1) loss → ∃ points, Built size points loss

theorem Template.scaled {minimum denom pay : ℕ} {caps : ℕ → ℕ}
    (model : Template order minimum caps) (large : 3 ≤ order) (many : 1 ≤ copies)
    (room : copies * minimum ≤ 2 * order + extra)
    (positive : 0 < denom) (rate : Rows.Discount copies denom pay)
    (capacity : Budget base extra order copies denom pay caps)
    (fits : amount < compactWeight base extra (order - 2)) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + (2 * order + extra) ∧
      (sums order points).card + amount = paddedCard base (2 * order + extra) order := by
  obtain ⟨layout, fixed, rfl, total, rfl, space⟩ :=
    split_widths (base := base) (order := order) many room
  have enough : 2 * layout.branches.card * layout.order ≤ layout.size := by
    rw [total, mul_comm 2, mul_assoc]
    exact (Nat.mul_le_mul_left _ model.space).trans room
  have last : layout.nominal layout.order = 1 := by
    rw [nominal fixed total le_rfl, Nat.sub_self, compactWeight, paddedCard, coeff_padded_zero]
  have pos (degree : ℕ) (le : degree ≤ layout.order) : 0 < layout.nominal degree := by
    induction le using Nat.decreasingInduction with
    | self => omega
    | of_succ degree _ ih =>
      exact lt_of_lt_of_le (Nat.mul_pos (by omega) ih) (layout.fall fixed many enough degree)
  let rows : Rows layout := {
    start := 3
    denom := denom
    pay := pay
    digits := caps
    active := fun _ => layout.branches
    factor := layout.branches.card - 1
    charge := caps
    state := fun degree branch => model.state (layout.width branch) degree
    first := by decide
    within := large
    seed := fun branch member => model.start _ (space branch member)
    finish := by
      intro branch _ loss prior
      obtain ⟨_, built⟩ := model.finish _ loss prior
      exact built.finish
    sub := fun _ => Subset.rfl
    idle := fun _ _ _ _ member inactive => (inactive member).elim
    advance := fun _ started within branch member =>
      model.next _ _ (space branch member) started within
    space := fun _ _ le branch member =>
      (Nat.mul_le_mul_left _ le).trans (model.space.trans (space branch member))
    cost := fun _ _ _ _ member => by rw [card_erase_of_mem member]
    positive := fun degree _ le => pos degree le
    capacity := by
      intro degree started le
      rw [nominal fixed total le, nominal fixed total (show degree - 1 ≤ layout.order by omega),
        show layout.order - (degree - 1) = layout.order - degree + 1 by omega]
      exact capacity degree started le }
  have bound : amount < layout.nominal (rows.start - 1) := by
    rw [nominal fixed total (show rows.start - 1 ≤ layout.order by have := rows.within; omega)]
    exact fits
  have result := rows.integer_set fixed last (fun test _ _ =>
    rows.discount fixed rfl rfl rate model.first model.growth many enough test) positive bound
  rw [nominal fixed total (Nat.zero_le layout.order), total, Nat.sub_zero] at result
  exact result

theorem Template.extension {minimum : ℕ} {caps : ℕ → ℕ}
    (model : Template order minimum caps) (large : 3 ≤ order) (many : 1 ≤ copies)
    (room : copies * minimum ≤ 2 * order + extra)
    (capacity : CanPay base extra order copies caps)
    (fits : amount < compactWeight base extra (order - 2)) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + (2 * order + extra) ∧
      (sums order points).card + amount = paddedCard base (2 * order + extra) order :=
  model.scaled large many room (by decide : 0 < 6) (Rows.ordinary many) capacity fits

theorem extension (large : 3 ≤ order) (positive : 1 ≤ bits) (many : 1 ≤ copies)
    (room : copies * need order bits ≤ 2 * order + extra)
    (capacity : Capacity base extra order bits copies)
    (fits : amount < compactWeight base extra (order - 2)) :
    ∃ points : Points, base ⊆ points ∧ points.card = base.card + (2 * order + extra) ∧
      (sums order points).card + amount = paddedCard base (2 * order + extra) order := by
  obtain ⟨core, good⟩ := supply bits
  let model : Template order (need order bits) (digits bits) := {
    state := Stage core bits
    space := by unfold need; omega
    first := le_rfl
    growth := fun degree start _ => growth bits degree start
    start := fun _ => seed good large
    next := fun _ _ space started within _ _ => advance good positive started within space
    finish := by
      rintro _ _ ⟨_, _, _, _, points, _, build⟩
      exact ⟨points, build⟩ }
  exact model.extension large many room capacity fits

end RestrictedSums.Chain.Binary
