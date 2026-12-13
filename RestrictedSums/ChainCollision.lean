module

public import RestrictedSums.ChainSets
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

abbrev Points := Finset ℤ

def total (points : Points) : ℤ := ∑ point ∈ points, point

structure Match (old : Points) (point : ℤ) (left right : Points) : Prop where
  leftSub : left ⊆ old
  rightSub : right ⊆ old
  size : left.card = right.card + 1
  equal : total left = point + total right

def reduced (old : Points) (point : ℤ) : Finset (Points × Points) :=
  (old.powerset ×ˢ old.powerset).filter fun pair =>
    Disjoint pair.1 pair.2 ∧ pair.1.card = pair.2.card + 1 ∧
      total pair.1 = point + total pair.2

variable {old core : Points} {point : ℤ}

theorem mem_reduced {pair : Points × Points} :
    pair ∈ reduced old point ↔ Match old point pair.1 pair.2 ∧ Disjoint pair.1 pair.2 := by
  simp only [reduced, mem_filter, mem_product, mem_powerset]
  exact ⟨fun ⟨⟨first, second⟩, disjoint, size, equal⟩ =>
    ⟨⟨first, second, size, equal⟩, disjoint⟩,
    fun ⟨matched, disjoint⟩ =>
      ⟨⟨matched.leftSub, matched.rightSub⟩, disjoint, matched.size, matched.equal⟩⟩

theorem Match.reduce {left right : Points} (matched : Match old point left right) :
    (left \ right, right \ left) ∈ reduced old point := by
  have sizeLeft := card_sdiff_add_card_inter left right
  have sizeRight := card_sdiff_add_card_inter right left
  have sumLeft := sum_inter_add_sum_sdiff left right (fun value => value)
  have sumRight := sum_inter_add_sum_sdiff right left (fun value => value)
  rw [inter_comm right left] at sizeRight sumRight
  have size := matched.size
  have equal := matched.equal
  apply mem_reduced.mpr
  refine ⟨⟨sdiff_subset.trans matched.leftSub, sdiff_subset.trans matched.rightSub,
    by dsimp; omega, ?_⟩, ?_⟩
  · unfold total at equal ⊢
    dsimp
    omega
  · exact disjoint_left.mpr fun _ first second => (mem_sdiff.mp first).2 (mem_sdiff.mp second).1

def UniqueMatches (old : Points) (point : ℤ) : Prop :=
  ∀ {left right otherLeft otherRight}, Match old point left right →
    Match old point otherLeft otherRight → total left = total otherLeft →
      left = otherLeft ∧ right = otherRight

def Independent (core : Points) : Prop :=
  ∀ {first second : Points}, first ⊆ core → second ⊆ core →
    total first = total second → first = second

theorem Independent.recover {left right : Points} (unique : Independent core)
    (outer : left \ core = right \ core) (equal : total left = total right) : left = right := by
  have first := sum_inter_add_sum_sdiff left core (fun value => value)
  have second := sum_inter_add_sum_sdiff right core (fun value => value)
  rw [outer] at first
  have inside : left ∩ core = right ∩ core := by
    apply unique inter_subset_right inter_subset_right
    unfold total at equal ⊢
    omega
  calc
    left = left \ core ∪ left ∩ core := (sdiff_union_inter ..).symm
    _ = right := by rw [outer, inside, sdiff_union_inter]

theorem unique_of_forced (unique : Independent core) {first second : Points}
    (forced : ∀ {left right}, Match old point left right →
      left \ core = first ∧ right \ core = second) : UniqueMatches old point := by
  intro left right otherLeft otherRight matched other equal
  have same := forced matched
  have next := forced other
  exact ⟨unique.recover (same.1.trans next.1.symm) equal,
    unique.recover (same.2.trans next.2.symm)
      (add_left_cancel (matched.equal.symm.trans (equal.trans other.equal)))⟩

def contribution (left right : Points) (value : ℤ) : ℤ :=
  (if value ∈ left then value else 0) - (if value ∈ right then value else 0)

def mass (points : Points) := ∑ value ∈ points, |value|

theorem Match.contribution_sum {left right : Points} (matched : Match old point left right) :
    ∑ value ∈ old, contribution left right value = point := by
  have keep (part : Points) (sub : part ⊆ old) : old.filter (· ∈ part) = part := by
    ext value
    exact mem_filter.trans ⟨And.right, fun member => ⟨sub member, member⟩⟩
  simp only [contribution, sum_sub_distrib, ← sum_filter, keep _ matched.leftSub,
    keep _ matched.rightSub]
  exact sub_eq_iff_eq_add.mpr matched.equal

theorem abs_contribution (left right : Points) (value : ℤ) :
    |contribution left right value| ≤ |value| := by
  unfold contribution
  split <;> split <;> simp

theorem Match.forced {left right : Points} (matched : Match old point left right)
    {value : ℤ} (member : value ∈ old) (large : mass old < |point| + |value|) :
    (value ∈ left ↔ 0 < (if 0 ≤ point then value else -value)) ∧
    (value ∈ right ↔ (if 0 ≤ point then value else -value) < 0) := by
  have smaller : |∑ item ∈ old.erase value, contribution left right item| ≤
      ∑ item ∈ old.erase value, |item| :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun item _ => abs_contribution left right item)
  rw [sum_erase_eq_sub member, sum_erase_eq_sub member, matched.contribution_sum] at smaller
  change |point - contribution left right value| ≤ mass old - |value| at smaller
  have upper := (le_abs_self _).trans smaller
  have lower := (neg_le_abs _).trans smaller
  by_cases positive : 0 ≤ point
  · rw [abs_of_nonneg positive] at large
    simp only [ite_eq_left positive]
    by_cases first : value ∈ left <;> by_cases second : value ∈ right <;>
      simp [contribution, first, second] at upper ⊢ <;> omega
  · rw [abs_of_neg (lt_of_not_ge positive)] at large
    simp only [ite_eq_right positive]
    by_cases first : value ∈ left <;> by_cases second : value ∈ right <;>
      simp [contribution, first, second] at lower ⊢ <;> omega

def Extreme (old core : Points) (point : ℤ) : Prop :=
  ∀ value ∈ old \ core, mass old < |point| + |value|

def orient (point value : ℤ) := if 0 ≤ point then value else -value

def outerLeft (old core : Points) (point : ℤ) :=
  (old \ core).filter fun value => 0 < orient point value

def outerRight (old core : Points) (point : ℤ) :=
  (old \ core).filter fun value => orient point value < 0

theorem Extreme.forced (extreme : Extreme old core point) :
    ∀ {left right}, Match old point left right →
      left \ core = outerLeft old core point ∧ right \ core = outerRight old core point := by
  intro left right matched
  constructor
  · ext value
    constructor
    · intro mem
      obtain ⟨used, outside⟩ := mem_sdiff.mp mem
      have member := matched.leftSub used
      have outer := mem_sdiff.mpr ⟨member, outside⟩
      exact mem_filter.mpr ⟨outer, (matched.forced member (extreme _ outer)).1.mp used⟩
    · intro mem
      obtain ⟨outer, sign⟩ := mem_filter.mp mem
      obtain ⟨member, outside⟩ := mem_sdiff.mp outer
      exact mem_sdiff.mpr ⟨(matched.forced member (extreme _ outer)).1.mpr sign, outside⟩
  · ext value
    constructor
    · intro mem
      obtain ⟨used, outside⟩ := mem_sdiff.mp mem
      have member := matched.rightSub used
      have outer := mem_sdiff.mpr ⟨member, outside⟩
      exact mem_filter.mpr ⟨outer, (matched.forced member (extreme _ outer)).2.mp used⟩
    · intro mem
      obtain ⟨outer, sign⟩ := mem_filter.mp mem
      obtain ⟨member, outside⟩ := mem_sdiff.mp outer
      exact mem_sdiff.mpr ⟨(matched.forced member (extreme _ outer)).2.mpr sign, outside⟩

theorem Extreme.unique (extreme : Extreme old core point) (unique : Independent core) :
    UniqueMatches old point :=
  unique_of_forced unique extreme.forced

def intersection (old : Points) (point : ℤ) (degree : ℕ) : Points :=
  sums (degree + 1) old ∩ (sums degree old).image (point + ·)

theorem mem_intersection {degree : ℕ} {value : ℤ} :
    value ∈ intersection old point degree ↔
      ∃ left right, Match old point left right ∧ right.card = degree ∧ total left = value := by
  simp only [intersection, sums, mem_inter, mem_image, mem_powersetCard]
  constructor
  · rintro ⟨⟨left, ⟨subLeft, sizeLeft⟩, rfl⟩, _, ⟨right, ⟨subRight, sizeRight⟩, rfl⟩, equal⟩
    exact ⟨left, right, ⟨subLeft, subRight, by omega, equal.symm⟩, sizeRight, rfl⟩
  · rintro ⟨left, right, matched, rfl, rfl⟩
    exact ⟨⟨left, ⟨matched.leftSub, matched.size⟩, rfl⟩,
      total right, ⟨right, ⟨matched.rightSub, rfl⟩, rfl⟩, matched.equal.symm⟩

abbrev Extension := (_ : Points × Points) × Points

def extensions (old : Points) (point : ℤ) (count : ℕ) : Finset Extension :=
  (reduced old point).sigma fun pair =>
    (old \ (pair.1 ∪ pair.2)).powersetCard count

def Extension.left (entry : Extension) := entry.1.1 ∪ entry.2
def Extension.right (entry : Extension) := entry.1.2 ∪ entry.2

theorem extension_match {entry : Extension} {count : ℕ}
    (mem : entry ∈ extensions old point count) :
    Match old point entry.left entry.right ∧ entry.right.card = entry.1.2.card + count ∧
      entry.left \ entry.right = entry.1.1 ∧ entry.right \ entry.left = entry.1.2 ∧
      entry.left ∩ entry.right = entry.2 := by
  obtain ⟨chosen, extra⟩ := mem_sigma.mp mem
  obtain ⟨matched, apart⟩ := mem_reduced.mp chosen
  obtain ⟨subset, size⟩ := mem_powersetCard.mp extra
  have sub : entry.2 ⊆ old := subset.trans sdiff_subset
  have first : Disjoint entry.1.1 entry.2 := disjoint_left.mpr fun value member common =>
    (mem_sdiff.mp (subset common)).2 (mem_union_left _ member)
  have second : Disjoint entry.1.2 entry.2 := disjoint_left.mpr fun value member common =>
    (mem_sdiff.mp (subset common)).2 (mem_union_right _ member)
  unfold Extension.left Extension.right
  refine ⟨⟨union_subset matched.leftSub sub, union_subset matched.rightSub sub, ?_, ?_⟩,
    by rw [card_union_of_disjoint second, size], ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint first, card_union_of_disjoint second, matched.size]
    omega
  · have equal := matched.equal
    unfold total at equal ⊢
    rw [sum_union first, sum_union second, equal, add_assoc]
  · ext value
    simp only [mem_sdiff, mem_union]
    exact ⟨fun mem => mem.1.resolve_right fun common => mem.2 (.inr common),
      fun member => ⟨.inl member, not_or_intro (disjoint_left.mp apart member)
        (disjoint_left.mp first member)⟩⟩
  · ext value
    simp only [mem_sdiff, mem_union]
    exact ⟨fun mem => mem.1.resolve_right fun common => mem.2 (.inr common),
      fun member => ⟨.inl member, not_or_intro (disjoint_left.mp apart.symm member)
        (disjoint_left.mp second member)⟩⟩
  · ext value
    simp only [mem_inter, mem_union]
    exact ⟨fun mem => mem.2.resolve_left fun member =>
      (disjoint_left.mp second member) (mem.1.resolve_left (disjoint_left.mp apart.symm member)),
      fun common => ⟨.inr common, .inr common⟩⟩

def Uniform (old : Points) (point : ℤ) (order : ℕ) : Prop :=
  ∀ pair ∈ reduced old point, pair.2.card = order

variable {order : ℕ}

theorem Uniform.count (uniform : Uniform old point order) (count : ℕ) :
    (extensions old point count).card =
      (reduced old point).card * (old.card - (2 * order + 1)).choose count := by
  rw [extensions, card_sigma]
  refine sum_const_nat fun pair member => ?_
  obtain ⟨matched, apart⟩ := mem_reduced.mp member
  rw [card_powersetCard, card_sdiff_of_subset (union_subset matched.leftSub matched.rightSub),
    card_union_of_disjoint apart, matched.size, uniform pair member]
  congr 2
  omega

theorem Uniform.bijection (uniform : Uniform old point order) (unique : UniqueMatches old point)
    {degree : ℕ} (large : order ≤ degree) :
    (extensions old point (degree - order)).card = (intersection old point degree).card := by
  apply card_bij (fun entry _ => total entry.left)
  · intro entry member
    obtain ⟨matched, size, _⟩ := extension_match member
    rw [uniform entry.1 (mem_sigma.mp member).1] at size
    exact mem_intersection.mpr ⟨_, _, matched, by omega, rfl⟩
  · intro first firstMem second secondMem equal
    obtain ⟨firstMatch, _, firstLeft, firstRight, firstCommon⟩ := extension_match firstMem
    obtain ⟨secondMatch, _, secondLeft, secondRight, secondCommon⟩ := extension_match secondMem
    obtain ⟨leftEq, rightEq⟩ := unique firstMatch secondMatch equal
    rw [leftEq, rightEq] at firstLeft firstRight firstCommon
    apply Sigma.ext
    · exact Prod.ext (firstLeft.symm.trans secondLeft) (firstRight.symm.trans secondRight)
    · exact heq_of_eq (firstCommon.symm.trans secondCommon)
  · intro value member
    obtain ⟨left, right, matched, size, equal⟩ := mem_intersection.mp member
    have chosen := matched.reduce
    have fixed : (right \ left).card = order := uniform _ chosen
    refine ⟨⟨(left \ right, right \ left), left ∩ right⟩, mem_sigma.mpr ⟨chosen, ?_⟩, ?_⟩
    · apply mem_powersetCard.mpr
      constructor
      · intro item inside
        obtain ⟨first, second⟩ := mem_inter.mp inside
        exact mem_sdiff.mpr ⟨matched.leftSub first, fun used =>
          (mem_union.mp used).elim (fun mem => (mem_sdiff.mp mem).2 second)
            (fun mem => (mem_sdiff.mp mem).2 first)⟩
      · have := card_sdiff_add_card_inter right left
        rw [inter_comm right left] at this
        change (left ∩ right).card = degree - order
        omega
    · change total (left \ right ∪ left ∩ right) = value
      rwa [sdiff_union_inter]

theorem Uniform.intersection_size (uniform : Uniform old point order)
    (unique : UniqueMatches old point) (degree : ℕ) :
    (intersection old point degree).card =
      if order ≤ degree then
        (reduced old point).card * (old.card - (2 * order + 1)).choose (degree - order)
      else 0 := by
  split
  · rename_i large
    rw [← uniform.bijection unique large, uniform.count]
  · rename_i small
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro value member
    obtain ⟨left, right, matched, size, _⟩ := mem_intersection.mp member
    have fixed : (right \ left).card = order := uniform _ matched.reduce
    exact small (fixed ▸ size ▸ card_le_card (sdiff_subset (s := right) (t := left)))

theorem Uniform.insertion (uniform : Uniform old point order) (unique : UniqueMatches old point)
    (fresh : point ∉ old) :
    series (insert point old) +
        C (reduced old point).card * X ^ (order + 1) * (1 + X) ^ (old.card - (2 * order + 1)) =
      series old * (1 + X) := by
  ext degree
  rw [coeff_add, coeff_series, mul_right_comm (C _), coeff_mul_X_pow', coeff_C_mul,
    coeff_one_add_X_pow, Nat.cast_id, mul_add, mul_one, coeff_add, coeff_series]
  cases degree with
  | zero => simp [card_sums_zero]
  | succ degree =>
    simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
    rw [← uniform.intersection_size unique, coeff_mul_X, coeff_series, sums_insert fresh]
    unfold intersection
    rw [card_union_add_card_inter, card_image_of_injective _ (add_right_injective point)]

end RestrictedSums.Chain
