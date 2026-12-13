module

public import RestrictedSums.ChainCollision

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset Polynomial

def words (core : Points) (balance value : ℤ) : Finset (Points × Points) :=
  (core.powerset ×ˢ core.powerset).filter fun pair =>
    Disjoint pair.1 pair.2 ∧ (pair.1.card : ℤ) - pair.2.card = balance ∧
      total pair.1 - total pair.2 = value

theorem mem_words {core : Points} {balance value : ℤ} {pair : Points × Points} :
    pair ∈ words core balance value ↔ pair.1 ⊆ core ∧ pair.2 ⊆ core ∧
      Disjoint pair.1 pair.2 ∧ (pair.1.card : ℤ) - pair.2.card = balance ∧
      total pair.1 - total pair.2 = value := by
  simp only [words, mem_filter, mem_product, mem_powerset, and_assoc]

structure Exterior where
  old : Points
  core : Points
  point : ℤ
  first : Points
  second : Points
  inside : core ⊆ old
  firstSub : first ⊆ old \ core
  secondSub : second ⊆ old \ core
  separate : Disjoint first second
  forced : ∀ {left right}, Match old point left right →
    left \ core = first ∧ right \ core = second

def Extreme.exterior {old core : Points} {point : ℤ}
    (extreme : Extreme old core point) (inside : core ⊆ old) : Exterior where
  old := old
  core := core
  point := point
  first := outerLeft old core point
  second := outerRight old core point
  inside := inside
  firstSub := filter_subset _ _
  secondSub := filter_subset _ _
  separate := disjoint_left.mpr fun _ first second =>
    (not_lt_of_ge (mem_filter.mp first).2.le) (mem_filter.mp second).2
  forced := extreme.forced

namespace Exterior

variable (view : Exterior)

def balance : ℤ := 1 + (view.second.card : ℤ) - view.first.card

def shift : ℤ := view.point + total view.second - total view.first

def patterns := words view.core view.balance view.shift

def attach (pair : Points × Points) : Points × Points :=
  (view.first ∪ pair.1, view.second ∪ pair.2)

theorem attach_iff {pair : Points × Points}
    (left : pair.1 ⊆ view.core) (right : pair.2 ⊆ view.core) (apart : Disjoint pair.1 pair.2) :
    view.attach pair ∈ reduced view.old view.point ↔ pair ∈ view.patterns := by
  have first : Disjoint view.first pair.1 := sdiff_disjoint.mono view.firstSub left
  have second : Disjoint view.second pair.2 := sdiff_disjoint.mono view.secondSub right
  have crossLeft : Disjoint view.first pair.2 := sdiff_disjoint.mono view.firstSub right
  have crossRight : Disjoint view.second pair.1 := sdiff_disjoint.mono view.secondSub left
  have distinct : Disjoint (view.first ∪ pair.1) (view.second ∪ pair.2) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨view.separate, crossLeft⟩,
      disjoint_union_right.mpr ⟨crossRight.symm, apart⟩⟩
  have leftSize := card_union_of_disjoint first
  have rightSize := card_union_of_disjoint second
  have leftSum : total (view.first ∪ pair.1) = total view.first + total pair.1 := sum_union first
  have rightSum : total (view.second ∪ pair.2) = total view.second + total pair.2 := sum_union second
  rw [mem_reduced, patterns, mem_words]
  simp only [attach, balance, shift]
  constructor
  · rintro ⟨matched, _⟩
    have size := matched.size
    have equal := matched.equal
    exact ⟨left, right, apart, by omega, by omega⟩
  · rintro ⟨_, _, _, size, equal⟩
    exact ⟨⟨union_subset (view.firstSub.trans sdiff_subset) (left.trans view.inside),
      union_subset (view.secondSub.trans sdiff_subset) (right.trans view.inside),
      by omega, by omega⟩, distinct⟩

theorem project {pair : Points × Points} (member : pair ∈ reduced view.old view.point) :
    ∃ inner ∈ view.patterns, view.attach inner = pair := by
  obtain ⟨matched, apart⟩ := mem_reduced.mp member
  obtain ⟨first, second⟩ := view.forced matched
  let inner := (pair.1 ∩ view.core, pair.2 ∩ view.core)
  have recover : view.attach inner = pair := by
    simp only [attach, inner, ← first, ← second, sdiff_union_inter]
  refine ⟨inner, ?_, recover⟩
  apply (view.attach_iff inter_subset_right inter_subset_right
    (apart.mono inter_subset_left inter_subset_left)).mp
  rwa [recover]

theorem recover_side {outside inside : Points} (outer : outside ⊆ view.old \ view.core)
    (inner : inside ⊆ view.core) : (outside ∪ inside) ∩ view.core = inside := by
  ext value
  constructor
  · intro mem
    obtain ⟨used, member⟩ := mem_inter.mp mem
    exact (mem_union.mp used).resolve_left fun other => (mem_sdiff.mp (outer other)).2 member
  · intro member
    exact mem_inter.mpr ⟨mem_union_right _ member, inner member⟩

theorem count_reduced : (reduced view.old view.point).card = view.patterns.card := by
  symm
  apply card_bij (fun pair _ => view.attach pair)
  · intro pair member
    obtain ⟨left, right, apart, _⟩ := mem_words.mp member
    exact (view.attach_iff left right apart).mpr member
  · intro first firstMem second secondMem equal
    obtain ⟨left, right, _⟩ := mem_words.mp firstMem
    obtain ⟨otherLeft, otherRight, _⟩ := mem_words.mp secondMem
    have leftEq := congrArg (fun pair : Points × Points => pair.1 ∩ view.core) equal
    have rightEq := congrArg (fun pair : Points × Points => pair.2 ∩ view.core) equal
    simp only [attach, view.recover_side view.firstSub left,
      view.recover_side view.firstSub otherLeft] at leftEq
    simp only [attach, view.recover_side view.secondSub right,
      view.recover_side view.secondSub otherRight] at rightEq
    exact Prod.ext leftEq rightEq
  · intro pair member
    obtain ⟨inner, inside, equal⟩ := view.project member
    exact ⟨inner, inside, equal⟩

theorem uniform {width order : ℕ}
    (support : ∀ pair ∈ view.patterns, pair.1.card + pair.2.card = width)
    (size : view.first.card + view.second.card + width = 2 * order + 1) :
    Uniform view.old view.point order := by
  intro pair member
  have balance := (mem_reduced.mp member).1.size
  obtain ⟨inner, inside, rfl⟩ := view.project member
  have widthEq := support inner inside
  obtain ⟨left, right, _⟩ := mem_words.mp inside
  have first : Disjoint view.first inner.1 := sdiff_disjoint.mono view.firstSub left
  have second : Disjoint view.second inner.2 := sdiff_disjoint.mono view.secondSub right
  simp only [attach, card_union_of_disjoint first, card_union_of_disjoint second] at balance ⊢
  omega

theorem insertion (independent : Independent view.core) {width order : ℕ}
    (positive : 0 < order)
    (support : ∀ pair ∈ view.patterns, pair.1.card + pair.2.card = width)
    (size : view.first.card + view.second.card + width = 2 * order + 1) :
    view.point ∉ view.old ∧
      series (insert view.point view.old) +
        C view.patterns.card * X ^ (order + 1) *
          (1 + X) ^ (view.old.card - (2 * order + 1)) =
        series view.old * (1 + X) := by
  have same := view.uniform support size
  have fresh : view.point ∉ view.old := by
    intro member
    have singleton : ({view.point}, ∅) ∈ reduced view.old view.point := by
      rw [mem_reduced]
      exact ⟨⟨singleton_subset_iff.mpr member, empty_subset _, by simp, by simp [total]⟩,
        by simp⟩
    have zero : (∅ : Points).card = order := same _ singleton
    simp at zero
    omega
  refine ⟨fresh, ?_⟩
  rw [← view.count_reduced]
  exact same.insertion (unique_of_forced independent view.forced) fresh

end Exterior

end RestrictedSums.Chain
