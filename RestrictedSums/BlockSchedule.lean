module

public import RestrictedSums.BlockOverlap
import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {length step steps free order room amount : ℕ} {base : Points}

def BlockState (length step : ℕ) (points : Points) : Prop :=
  ∃ upper lower, Edges length (step / 2) (step / 2 + step % 2) upper lower points

def row (length step : ℕ) := depth length (step / 2) (step % 2)

def debit (values : ℕ → ℕ) (free order shift : ℕ) :=
  fastPad (fun degree => values degree - shift) free order

def jump (values : ℕ → ℕ) (free order : ℕ) :=
  fastPad (fun degree => min (values degree) 1) free order

theorem series_mirror (length : ℕ) (points : Points) :
    series (mirror length points) = series points := by
  ext degree
  rw [coeff_series, sums_mirror, card_image_of_injective _ sub_right_injective, coeff_series]

theorem fastPad_sum (values : ℕ → ℕ) (free order : ℕ) :
    fastPad values free order =
      ∑ degree ∈ range (order + 1), values degree * free.choose (order - degree) := by
  rw [fastPad, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Nat.choose_eq_fast_choose]

theorem insertion_padded {point : ℤ} (values : ℕ → ℕ) (zero : values 0 = 0)
    (counts : ∀ degree < order,
      (sums (degree + 1) (insert point base)).card + values (degree + 1) =
        (sums (degree + 1) base).card + (sums degree base).card)
    (free : ℕ) :
    paddedCard (insert point base) free order + fastPad values free order =
      paddedCard base (free + 1) order := by
  rw [paddedCard, paddedCard, pow_succ', ← mul_assoc, fastPad_sum,
    coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_add_distrib]
  refine sum_congr rfl fun degree member => ?_
  rw [coeff_series, coeff_one_add_X_pow, Nat.cast_id, ← add_mul]
  congr 1
  rw [mul_add, mul_one, coeff_add, coeff_series]
  cases degree with
  | zero => simp [zero, card_sums_zero]
  | succ degree =>
    rw [coeff_mul_X, coeff_series]
    exact counts degree (mem_range_succ_iff.mp member)

theorem Edges.padded_step {above side : ℕ} {upper lower : ℤ}
    (edges : Edges length above (above + side) upper lower base)
    (long : 3 ≤ length) (binary : side ≤ 1)
    (shift free order : ℕ) :
    paddedCard (insert (inserted length above side shift upper lower) base) free order +
      debit (depth length above side) free order shift = paddedCard base (free + 1) order :=
  insertion_padded (fun degree => depth length above side degree - shift)
    (by simp [depth]) (fun degree _ => edges.insertion long binary shift degree) free

theorem BlockState.advance (state : BlockState length step base) (long : 3 ≤ length)
    (shift free order : ℕ) :
    ∃ next, BlockState length (step + 1) next ∧
      paddedCard next free order + debit (row length step) free order shift =
        paddedCard base (free + 1) order := by
  obtain ⟨upper, lower, edges⟩ := state
  let point := inserted length (step / 2) (step % 2) shift upper lower
  refine ⟨mirror length (insert point base), ?_, ?_⟩
  · rw [BlockState, show (step + 1) / 2 = step / 2 + step % 2 by omega,
      show step / 2 + step % 2 + (step + 1) % 2 = step / 2 + 1 by omega]
    exact ⟨_, _, edges.advance (edges.high long shift)⟩
  rw [paddedCard, series_mirror]
  exact edges.padded_step long (by omega) shift free order

theorem debit_step (values : ℕ → ℕ) (free order shift : ℕ) :
    debit values free order shift ≤ debit values free order (shift + 1) + jump values free order := by
  simp only [debit, jump, fastPad_sum, ← sum_add_distrib]
  refine sum_le_sum fun degree _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem zero_debit (values : ℕ → ℕ) (free order : ℕ) :
    ∃ shift, debit values free order shift = 0 := by
  refine ⟨∑ degree ∈ range (order + 1), values degree, ?_⟩
  rw [debit, fastPad_sum, sum_eq_zero]
  intro degree member
  rw [Nat.sub_eq_zero_of_le (single_le_sum (f := values) (fun _ _ => Nat.zero_le _) member),
    zero_mul]

theorem split_debit (values : ℕ → ℕ) (free order : ℕ)
    (space : jump values free order ≤ room) (positive : 0 < room)
    (fits : amount < fastPad values free order + room) :
    ∃ shift rest, rest < room ∧ amount = debit values free order shift + rest := by
  have available : ∃ shift, debit values free order shift ≤ amount := by
    obtain ⟨shift, zero⟩ := zero_debit values free order
    exact ⟨shift, zero.le.trans (Nat.zero_le _)⟩
  let shift := Nat.find available
  have enough : debit values free order shift ≤ amount := Nat.find_spec available
  refine ⟨shift, amount - debit values free order shift, ?_, by omega⟩
  by_cases first : shift = 0
  · rw [first, debit]
    simpa only [Nat.sub_zero] using (show amount - fastPad values free order < room by omega)
  have previous := Nat.find_min available (show shift - 1 < shift by omega)
  have bound := debit_step values free order (shift - 1)
  rw [Nat.sub_add_cancel (by omega)] at bound
  omega

def Attains (order : ℕ) (base : Points) (free amount : ℕ) : Prop :=
  ∃ points : Points, base ⊆ points ∧ points.card = base.card + free ∧
    (sums order points).card + amount = paddedCard base free order

def Finish (order used free room : ℕ) : Prop :=
  ∀ (base : Points), base.card = used → ∀ amount < room,
    ∃ points : Points, base ⊆ points ∧ points.card = used + free ∧
      (sums order points).card + amount = paddedCard base free order

theorem free_finish (order used free : ℕ) : Finish order used free 1 := by
  intro base count amount fits
  obtain rfl : amount = 0 := by omega
  suffices extend : ∀ remaining : ℕ, ∃ points : Points, base ⊆ points ∧
      points.card = used + remaining ∧ series points = series base * (1 + X) ^ remaining by
    obtain ⟨points, kept, size, result⟩ := extend free
    exact ⟨points, kept, size, by rw [paddedCard, ← result, coeff_series, add_zero]⟩
  intro remaining
  induction remaining with
  | zero => exact ⟨base, Subset.rfl, by omega, by simp⟩
  | succ remaining ih =>
    obtain ⟨points, kept, size, result⟩ := ih
    have far : mass points < |mass points + 1| :=
      lt_of_lt_of_le (by omega : mass points < mass points + 1) (le_abs_self _)
    obtain ⟨fresh, product⟩ := free_insertion far
    exact ⟨insert _ points, kept.trans (subset_insert _ _),
      by rw [card_insert_of_notMem fresh, size]; omega,
      by rw [product, result, pow_succ, mul_assoc]⟩

def extendRoom (values : ℕ → ℕ) (free order later : ℕ) :=
  if 0 < later ∧ jump values free order ≤ later then fastPad values free order + later else 0

def capacity (length order free room : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => room
  | step, steps + 1 => extendRoom (row length step) (free + steps) order
      (capacity length order free room (step + 1) steps)

def BlockTail (length order stop free room : ℕ) : Prop :=
  ∀ base, BlockState length stop base → ∀ amount < room,
    ∃ points : Points, points.card = length + stop + free ∧ block length ⊆ points ∧
      (sums order points).card + amount = paddedCard base free order

theorem alternating_interval (state : BlockState length step base) (long : 3 ≤ length)
    (finish : BlockTail length order (step + steps) free room)
    (fits : amount < capacity length order free room step steps) :
    ∃ points : Points, points.card = length + (step + steps) + free ∧ block length ⊆ points ∧
      (sums order points).card + amount = paddedCard base (free + steps) order := by
  induction steps generalizing base amount step with
  | zero => exact finish base state amount fits
  | succ steps ih =>
    rw [capacity, extendRoom] at fits
    split at fits
    · next allowed =>
      obtain ⟨shift, rest, enough, rfl⟩ :=
        split_debit (row length step) (free + steps) order allowed.2 allowed.1 fits
      obtain ⟨next, ready, equation⟩ := state.advance long shift (free + steps) order
      rw [show step + (steps + 1) = step + 1 + steps by omega] at finish ⊢
      obtain ⟨points, size, kept, result⟩ := ih ready finish enough
      refine ⟨points, size, kept, ?_⟩
      rw [← Nat.add_assoc free steps 1, ← equation, ← result]
      omega
    · omega

theorem block_tail_interval (long : 3 ≤ length) (finish : BlockTail length order steps free room)
    (fits : amount < capacity length order free room 0 steps) :
    ∃ points : Points, points.card = length + steps + free ∧ block length ⊆ points ∧
      (sums order points).card + amount = blockCap order (steps + free) length := by
  have start : BlockState length 0 (block length) := ⟨0, 0, Edges.block length⟩
  rw [← Nat.zero_add steps] at finish
  obtain ⟨points, count, kept, result⟩ := alternating_interval start long finish fits
  rw [zero_add] at count
  refine ⟨points, count, kept, result.trans ?_⟩
  apply Int.ofNat_inj.mp
  rw [paddedCard, padded_coeff, Nat.add_comm free]
  exact profile_block order (steps + free) length

theorem block_interval (long : 3 ≤ length) (finish : Finish order (length + steps) free room)
    (fits : amount < capacity length order free room 0 steps) :
    ∃ points : Points, points.card = length + steps + free ∧ block length ⊆ points ∧
      (sums order points).card + amount = blockCap order (steps + free) length := by
  refine block_tail_interval long ?_ fits
  rintro base ⟨_, _, edges⟩ amount fits
  obtain ⟨points, kept, size, result⟩ := finish base (by rw [edges.count]; omega) amount fits
  exact ⟨points, size, edges.kept.trans kept, result⟩

end RestrictedSums.Chain
