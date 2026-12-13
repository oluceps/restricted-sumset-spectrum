module

public import RestrictedSums.ChainAlternating

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain

open Finset

abbrev Word := Points × Points

def Word.width (pair : Word) := pair.1.card + pair.2.card
def Word.putLeft (point : ℤ) (pair : Word) : Word := (insert point pair.1, pair.2)
def Word.putRight (point : ℤ) (pair : Word) : Word := (pair.1, insert point pair.2)

variable {points : List ℤ} {core : Points} {point balance value : ℤ}

theorem word_split (fresh : point ∉ core) (pair : Word) :
    pair ∈ words (insert point core) balance value ↔
      pair ∈ words core balance value ∨
      (∃ prev ∈ words core (balance - 1) (value - point), Word.putLeft point prev = pair) ∨
      (∃ prev ∈ words core (balance + 1) (value + point), Word.putRight point prev = pair) := by
  have drop {part : Points} (sub : part ⊆ insert point core) (absent : point ∉ part) :
      part ⊆ core := by simpa [erase_eq_of_notMem absent] using subset_insert_iff.mp sub
  constructor
  · intro mem
    obtain ⟨left, right, apart, size, equal⟩ := mem_words.mp mem
    by_cases first : point ∈ pair.1
    · have second := disjoint_left.mp apart first
      refine .inr (.inl ⟨(pair.1.erase point, pair.2), mem_words.mpr
        ⟨subset_insert_iff.mp left, drop right second, apart.mono_left (erase_subset ..),
          ?_, ?_⟩, by simp [Word.putLeft, insert_erase first]⟩)
      · have := card_pos.mpr ⟨_, first⟩
        simp only [card_erase_of_mem first]
        omega
      · simp only [total, sum_erase_eq_sub first]
        unfold total at equal
        omega
    by_cases second : point ∈ pair.2
    · refine .inr (.inr ⟨(pair.1, pair.2.erase point), mem_words.mpr
        ⟨drop left first, subset_insert_iff.mp right, apart.mono_right (erase_subset ..),
          ?_, ?_⟩, by simp [Word.putRight, insert_erase second]⟩)
      · have := card_pos.mpr ⟨_, second⟩
        simp only [card_erase_of_mem second]
        omega
      · simp only [total, sum_erase_eq_sub second]
        unfold total at equal
        omega
    exact .inl (mem_words.mpr ⟨drop left first, drop right second, apart, size, equal⟩)
  · rintro (mem | ⟨prev, mem, rfl⟩ | ⟨prev, mem, rfl⟩)
    · obtain ⟨left, right, rest⟩ := mem_words.mp mem
      exact mem_words.mpr ⟨left.trans (subset_insert ..), right.trans (subset_insert ..), rest⟩
    · obtain ⟨left, right, apart, size, equal⟩ := mem_words.mp mem
      have absent : point ∉ prev.1 := fun used => fresh (left used)
      refine mem_words.mpr ⟨insert_subset_insert point left, right.trans (subset_insert ..),
        disjoint_insert_left.mpr ⟨fun used => fresh (right used), apart⟩, ?_, ?_⟩
      · simp only [Word.putLeft, card_insert_of_notMem absent]
        omega
      · simp only [Word.putLeft, total, sum_insert absent]
        unfold total at equal
        omega
    · obtain ⟨left, right, apart, size, equal⟩ := mem_words.mp mem
      have absent : point ∉ prev.2 := fun used => fresh (right used)
      refine mem_words.mpr ⟨left.trans (subset_insert ..), insert_subset_insert point right,
        disjoint_insert_right.mpr ⟨fun used => fresh (left used), apart⟩, ?_, ?_⟩
      · simp only [Word.putRight, card_insert_of_notMem absent]
        omega
      · simp only [Word.putRight, total, sum_insert absent]
        unfold total at equal
        omega

theorem widths_enumerate (distinct : points.Nodup) (balance value : ℤ) :
    ∃ entries : List Word, entries.Nodup ∧
      (∀ pair, pair ∈ entries ↔ pair ∈ words points.toFinset balance value) ∧
      entries.map Word.width = widths points balance value := by
  induction points generalizing balance value with
  | nil =>
    by_cases zero : balance = 0 ∧ value = 0
    · obtain ⟨rfl, rfl⟩ := zero
      refine ⟨[(∅, ∅)], by simp, ?_, by simp [Word.width, widths]⟩
      rintro ⟨left, right⟩
      simp [mem_words, total]
      rintro rfl rfl
      simp
    · refine ⟨[], by simp, ?_, by simp [widths, zero]⟩
      intro pair
      simp only [List.not_mem_nil, false_iff]
      intro mem
      obtain ⟨left, right, _, size, equal⟩ := mem_words.mp mem
      simp at left right
      simp [left, right, total] at size equal
      exact zero ⟨size.symm, equal.symm⟩
  | cons point rest ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp distinct
    have fresh : point ∉ rest.toFinset := by simpa
    obtain ⟨skip, skipOnce, skipMem, skipWidths⟩ := ih unique balance value
    obtain ⟨left, leftOnce, leftMem, leftWidths⟩ := ih unique (balance - 1) (value - point)
    obtain ⟨right, rightOnce, rightMem, rightWidths⟩ := ih unique (balance + 1) (value + point)
    have unused {pair : Word} {target shift : ℤ}
        (mem : pair ∈ words rest.toFinset target shift) : point ∉ pair.1 ∧ point ∉ pair.2 :=
      ⟨fun used => fresh ((mem_words.mp mem).1 used),
       fun used => fresh ((mem_words.mp mem).2.1 used)⟩
    have dropLeft (pair : Word) (mem : pair ∈ left) :
        ((Word.putLeft point pair).1.erase point, (Word.putLeft point pair).2) = pair := by
      simp [Word.putLeft, erase_insert (unused ((leftMem pair).mp mem)).1]
    have dropRight (pair : Word) (mem : pair ∈ right) :
        ((Word.putRight point pair).1, (Word.putRight point pair).2.erase point) = pair := by
      simp [Word.putRight, erase_insert (unused ((rightMem pair).mp mem)).2]
    refine ⟨skip ++ left.map (Word.putLeft point) ++ right.map (Word.putRight point),
      ?_, ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨skipOnce, leftOnce.map_on ?_, ?_⟩, rightOnce.map_on ?_, ?_⟩
      · intro first mem second other same
        rw [← dropLeft first mem, same, dropLeft second other]
      · intro pair mem next member same
        obtain ⟨prev, _, rfl⟩ := List.mem_map.mp member
        exact (unused ((skipMem pair).mp mem)).1 (by rw [same]; exact mem_insert_self ..)
      · intro first mem second other same
        rw [← dropRight first mem, same, dropRight second other]
      · intro pair mem next member same
        obtain ⟨prev, _, rfl⟩ := List.mem_map.mp member
        have used : point ∈ pair.2 := by rw [same]; exact mem_insert_self ..
        rcases List.mem_append.mp mem with earlier | added
        · exact (unused ((skipMem pair).mp earlier)).2 used
        · obtain ⟨original, old, rfl⟩ := List.mem_map.mp added
          exact (unused ((leftMem original).mp old)).2 used
    · intro pair
      simp only [List.mem_append, List.mem_map, List.toFinset_cons, word_split fresh,
        skipMem, leftMem, rightMem, or_assoc]
    · rw [widths, ← skipWidths, ← leftWidths, ← rightWidths]
      simp only [List.map_append, List.map_map]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro pair mem
        simp [Word.putLeft, Word.width, card_insert_of_notMem (unused ((leftMem pair).mp mem)).1]
        omega
      · apply List.map_congr_left
        intro pair mem
        simp [Word.putRight, Word.width, card_insert_of_notMem (unused ((rightMem pair).mp mem)).2,
          add_assoc]

theorem widths_pattern (distinct : points.Nodup) {width digit : ℕ}
    (checked : widths points balance value = List.replicate digit width) :
    Pattern points.toFinset balance value width digit := by
  obtain ⟨entries, unique, members, enumerated⟩ := widths_enumerate distinct balance value
  have all := enumerated.trans checked
  constructor
  · have same : words points.toFinset balance value = entries.toFinset := by
      ext pair
      simp only [List.mem_toFinset, members]
    rw [same, List.toFinset_card_of_nodup unique]
    simpa using congrArg List.length all
  · intro pair mem
    have used := List.mem_map_of_mem (f := Word.width) ((members pair).mpr mem)
    rw [all] at used
    exact (List.mem_replicate.mp used).2

theorem independent_of_zero (zero : ∀ balance, ∀ pair ∈ words core balance 0,
    Word.width pair = 0) : Independent core := by
  intro left right first second equal
  have sub : left \ right ⊆ core := sdiff_subset.trans first
  have other : right \ left ⊆ core := sdiff_subset.trans second
  have apart : Disjoint (left \ right) (right \ left) := disjoint_left.mpr
    fun _ mem used => (mem_sdiff.mp mem).2 (mem_sdiff.mp used).1
  have sumEq : total (left \ right) - total (right \ left) = 0 := by
    have sumLeft := sum_inter_add_sum_sdiff left right (fun item => item)
    have sumRight := sum_inter_add_sum_sdiff right left (fun item => item)
    rw [inter_comm right left] at sumRight
    unfold total at equal ⊢
    omega
  have empty := zero _ (left \ right, right \ left) (mem_words.mpr ⟨sub, other, apart, rfl, sumEq⟩)
  simp [Word.width, sdiff_eq_empty_iff_subset] at empty
  exact Subset.antisymm empty.1 empty.2

end RestrictedSums.Chain
