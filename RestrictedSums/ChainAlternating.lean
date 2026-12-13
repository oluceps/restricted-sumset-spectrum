module

public import RestrictedSums.ChainConstruction
public import RestrictedSums.ChainDigits
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

variable {core old : Points} {balance value point : ℤ} {width digit : ℕ}

structure Pattern (core : Points) (balance value : ℤ) (width digit : ℕ) : Prop where
  count : (words core balance value).card = digit
  support : ∀ pair ∈ words core balance value, pair.1.card + pair.2.card = width

theorem swap_word {pair : Points × Points} (mem : pair ∈ words core balance value) :
    pair.swap ∈ words core (-balance) (-value) := by
  obtain ⟨left, right, apart, size, equal⟩ := mem_words.mp mem
  exact mem_words.mpr ⟨right, left, apart.symm, by dsimp; omega, by dsimp; omega⟩

theorem Pattern.reverse (pat : Pattern core balance value width digit) :
    Pattern core (-balance) (-value) width digit := by
  have back {pair : Points × Points} (mem : pair ∈ words core (-balance) (-value)) :
      pair.swap ∈ words core balance value := by simpa using swap_word mem
  constructor
  · rw [← pat.count]
    exact card_bij' (fun pair _ => pair.swap) (fun pair _ => pair.swap)
      (fun _ => back) (fun _ => swap_word) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro pair mem
    rw [add_comm]
    exact pat.support _ (back mem)

theorem mass_nonneg (points : Points) : 0 ≤ mass points :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem word_bound {pair : Points × Points} (mem : pair ∈ words core balance value) :
    |value| ≤ mass core := by
  obtain ⟨left, right, apart, _, equal⟩ := mem_words.mp mem
  have bound : mass pair.1 + mass pair.2 ≤ mass core := by
    rw [show mass pair.1 + mass pair.2 = mass (pair.1 ∪ pair.2) from (sum_union apart).symm]
    exact sum_le_sum_of_subset_of_nonneg (union_subset left right) fun _ _ _ => abs_nonneg _
  rw [← equal]
  exact (abs_sub ..).trans ((add_le_add (abs_sum_le_sum_abs ..)
    (abs_sum_le_sum_abs ..)).trans bound)

def Available (core : Points) (width digit : ℕ) : Prop :=
  digit = 0 ∨ ∃ value, Pattern core (balanceFor width) value width digit

theorem Available.witness (ok : Available core width digit) :
    ∃ value, -mass core ≤ value ∧ Pattern core (balanceFor width) value width digit := by
  by_cases zero : digit = 0
  · have empty : words core (balanceFor width) (mass core + 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro pair member
      have := (le_abs_self _).trans (word_bound member)
      omega
    exact ⟨mass core + 1, by have := mass_nonneg core; omega,
      by constructor <;> simp [empty, zero]⟩
  obtain ⟨value, pat⟩ := ok.resolve_left zero
  obtain ⟨pair, mem⟩ := card_pos.mp (pat.count.symm ▸ Nat.pos_of_ne_zero zero :
    0 < (words core (balanceFor width) value).card)
  have := (neg_le_abs _).trans (word_bound mem)
  exact ⟨value, by omega, pat⟩

def skew (points : Points) : ℤ :=
  ∑ item ∈ points, if 0 < item then (1 : ℤ) else -1

theorem outer_stats (large : ∀ item ∈ old \ core, 2 * mass core < |item|) (point : ℤ) :
    (outerLeft old core point).card + (outerRight old core point).card = (old \ core).card ∧
    ((outerLeft old core point).card : ℤ) - (outerRight old core point).card =
      orient point (skew (old \ core)) ∧
    total (outerLeft old core point) - total (outerRight old core point) =
      orient point (mass (old \ core)) := by
  have nonzero (item : ℤ) (mem : item ∈ old \ core) : item ≠ 0 := by
    have far := large item mem
    have nonneg := mass_nonneg core
    rintro rfl
    rw [abs_zero] at far
    omega
  unfold outerLeft outerRight total skew mass
  rw [card_filter, card_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_add_distrib]
    suffices same : ∀ item ∈ old \ core, (if 0 < orient point item then 1 else 0) +
        (if orient point item < 0 then 1 else 0) = (1 : ℕ) by
      simpa using sum_congr rfl same
    intro item mem
    have := nonzero item mem
    unfold orient
    split_ifs <;> omega
  · simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← sum_sub_distrib]
    by_cases positive : 0 ≤ point
    · simp only [orient, positive, ite_true]
      apply sum_congr rfl
      intro item mem
      have := nonzero item mem
      split_ifs <;> omega
    · simp only [orient, positive, ite_false, ← sum_neg_distrib]
      apply sum_congr rfl
      intro item mem
      have := nonzero item mem
      split_ifs <;> omega
  · by_cases positive : 0 ≤ point
    · simp only [orient, positive, ite_true]
      apply sum_congr rfl
      intro item mem
      rw [abs_eq_max_neg]
      split_ifs <;> omega
    · simp only [orient, positive, ite_false, ← sum_neg_distrib]
      apply sum_congr rfl
      intro item mem
      rw [abs_eq_max_neg]
      split_ifs <;> omega

structure Alternating (core old : Points) (count : ℕ) : Prop where
  inside : core ⊆ old
  number : (old \ core).card = count
  large : ∀ item ∈ old \ core, 2 * mass core < |item|
  heavy : 0 < count → 3 * mass core < mass (old \ core)
  parity : skew (old \ core) = ↑(count % 2)

def Ready (core : Points) (size count : ℕ) (loss : ℕ[X]) : Prop :=
  Independent core ∧ ∃ old, Alternating core old count ∧ Built size old loss

def directed (count : ℕ) (size : ℤ) := if count % 2 = 0 then size else -size

variable {count size degree : ℕ} {loss : ℕ[X]}

theorem Alternating.card (state : Alternating core old count) :
    old.card = core.card + count := by
  have bound := card_le_card state.inside
  have eq := state.number
  rw [card_sdiff_of_subset state.inside] at eq
  omega

theorem Alternating.extend (state : Alternating core old count) {magnitude : ℤ}
    (big : 2 * mass core < magnitude)
    (heavy : 3 * mass core < magnitude + mass (old \ core))
    (fresh : directed count magnitude ∉ old) :
    Alternating core (insert (directed count magnitude) old) (count + 1) := by
  have nonneg := mass_nonneg core
  have outer : directed count magnitude ∉ core := fun mem => fresh (state.inside mem)
  have new : directed count magnitude ∉ old \ core := fun mem => fresh (mem_sdiff.mp mem).1
  have absolute : |directed count magnitude| = magnitude := by
    unfold directed
    split <;> simp [abs_of_pos (show 0 < magnitude by omega)]
  refine ⟨state.inside.trans (subset_insert _ _), ?_, ?_, ?_, ?_⟩ <;>
    rw [insert_sdiff_of_notMem _ outer]
  · rw [card_insert_of_notMem new, state.number]
  · intro item mem
    rcases mem_insert.mp mem with rfl | member
    · rwa [absolute]
    · exact state.large item member
  · intro _
    unfold mass
    rw [sum_insert new, absolute]
    exact heavy
  · rw [skew, sum_insert new]
    change (if 0 < directed count magnitude then (1 : ℤ) else -1) +
      skew (old \ core) = _
    rw [state.parity, directed]
    split_ifs <;> omega

theorem Ready.seed (unique : Independent core) (fits : core.card ≤ size) :
    Ready core size 0 0 :=
  ⟨unique, core, ⟨Subset.rfl, by simp, by simp, by simp, by simp [skew]⟩,
    .seed unique fits⟩

theorem Ready.free (ready : Ready core size count loss) (space : core.card + count < size) :
    Ready core size (count + 1) loss := by
  obtain ⟨unique, old, state, built⟩ := ready
  let magnitude := mass (old \ core) + 4 * mass core + 1
  have nonneg := mass_nonneg core
  have outer := mass_nonneg (old \ core)
  have split : mass (old \ core) + mass core = mass old := sum_sdiff state.inside
  have large : 2 * mass core < magnitude := by unfold magnitude; omega
  have far : mass old < |directed count magnitude| := by
    unfold directed
    split <;> rw [show magnitude = mass (old \ core) + 4 * mass core + 1 from rfl] <;>
      rw [abs_eq_max_neg] <;> omega
  exact ⟨unique, _, state.extend large (by unfold magnitude; omega) (free_insertion far).1,
    built.free (state.card ▸ space) far⟩

theorem Ready.skip (ready : Ready core size count loss) {steps : ℕ}
    (space : core.card + (count + steps) ≤ size) : Ready core size (count + steps) loss := by
  induction steps with
  | zero => exact ready
  | succ steps ih => exact (ih (by omega)).free (by omega)

theorem Alternating.view (state : Alternating core old count) (started : 0 < count)
    (near : -mass core ≤ value) (pat : Pattern core (balanceFor width) value width digit)
    (schedule : count + width + 1 = 2 * degree) :
    ∃ view : Exterior, view.old = old ∧ view.core = core ∧
      view.point = directed count (mass (old \ core) + value) ∧
      view.first.card + view.second.card = count ∧
      Pattern view.core view.balance view.shift width digit := by
  let magnitude := mass (old \ core) + value
  let next := directed count magnitude
  have heavy := state.heavy started
  have nonneg := mass_nonneg core
  have positive : 0 < magnitude := by unfold magnitude; omega
  have absolute : |next| = magnitude := by
    unfold next directed
    split <;> simp [abs_of_pos positive]
  have extreme : Extreme old core next := extreme_of_gap state.inside state.large
    (by rw [absolute]; unfold magnitude; omega)
  obtain ⟨number, skewEq, totalEq⟩ := outer_stats state.large next
  rw [state.parity] at skewEq
  refine ⟨extreme.exterior state.inside, rfl, rfl, rfl, number.trans state.number, ?_⟩
  have sizeEq : (extreme.exterior state.inside).balance =
      1 - orient next ↑(count % 2) := by
    unfold Exterior.balance
    rw [← skewEq]
    simp only [Extreme.exterior]
    omega
  have shiftEq : (extreme.exterior state.inside).shift =
      next - orient next (mass (old \ core)) := by
    unfold Exterior.shift
    rw [← totalEq]
    simp only [Extreme.exterior]
    omega
  rw [sizeEq, shiftEq]
  by_cases even : count % 2 = 0
  · have sign : 0 ≤ next := by simp [next, directed, even, positive.le]
    have odd : width % 2 ≠ 0 := by omega
    rw [orient, orient, ite_eq_left sign, ite_eq_left sign]
    simpa [Extreme.exterior, balanceFor, odd, next, directed, even, magnitude] using pat
  · have sign : ¬ 0 ≤ next := by simp [next, directed, even, positive]
    have odd : count % 2 = 1 := by omega
    have parity : width % 2 = 0 := by omega
    rw [orient, orient, ite_eq_right sign, ite_eq_right sign, odd,
      show next - -mass (old \ core) = -value by
        simp only [next, directed, ite_eq_right even, magnitude]; omega]
    simpa [Extreme.exterior, balanceFor, parity] using pat.reverse

theorem Ready.step (ready : Ready core size count loss) (space : core.card + count < size)
    (started : 0 < count) (order : 2 ≤ degree)
    (schedule : count + width + 1 = 2 * degree) (fits : width ≤ core.card)
    (ok : Available core width digit) :
    Ready core size (count + 1) (loss + term size degree digit) := by
  obtain ⟨unique, old, state, built⟩ := ready
  obtain ⟨value, near, pat⟩ := ok.witness
  obtain ⟨view, previous, fixed, next, number, result⟩ :=
    state.view started near pat schedule
  have indep : Independent view.core := fixed.symm ▸ unique
  have positive : 0 < degree - 1 := by omega
  have balanced : view.first.card + view.second.card + width = 2 * (degree - 1) + 1 := by
    omega
  have fresh := (view.insertion indep positive result.support balanced).1
  have card := state.card
  have active := Built.active (view := view) (previous.symm ▸ built : Built size view.old loss)
    (by rw [previous, card]; omega) indep positive result.support balanced
    (by rw [previous, card]; omega)
  have counted : view.patterns.card = digit := result.count
  rw [previous, next] at fresh
  rw [previous, next, counted, Nat.sub_add_cancel (by omega : 1 ≤ degree)] at active
  have heavy := state.heavy started
  have nonneg := mass_nonneg core
  exact ⟨unique, _, state.extend (by omega) (by omega) fresh, active⟩

end RestrictedSums.Chain
