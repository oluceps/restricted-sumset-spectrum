/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import RestrictedSums.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort

/-!
# Two one-element extensions

A set of at least five integers has two extensions by one point, without coincidences among pair
sums, that create exactly one and no coincidence among triple sums.
-/

public section

open scoped BigOperators

namespace RestrictedSums

private theorem mem_sums_iff_orderEmb {A : Finset ℤ} {j : ℕ} {s : ℤ} :
    s ∈ sums j A ↔ ∃ f : Fin j ↪o ℤ, (∀ i, f i ∈ A) ∧ (∑ i, f i) = s := by
  simp only [sums, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨U, ⟨hUA, hcard⟩, rfl⟩
    refine ⟨U.orderEmbOfFin hcard, fun i => hUA (U.orderEmbOfFin_mem hcard i), ?_⟩
    calc
      _ = ∑ u ∈ Finset.univ.map (U.orderEmbOfFin hcard).toEmbedding, u := by
        rw [Finset.sum_map]
        rfl
      _ = _ := by rw [Finset.map_orderEmbOfFin_univ]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨Finset.univ.map f.toEmbedding, ⟨?_, by simp⟩, by rw [Finset.sum_map]; rfl⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hf i

private theorem le_rank {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) (i : Fin m) :
    i.val ≤ (f i).val := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h : (f i.castSucc).val < (f i.succ).val := hf Fin.castSucc_lt_succ
      change i.val ≤ (f i.castSucc).val at ih
      change i.val + 1 ≤ (f i.succ).val
      omega

/-- A consecutive block of `j` elements of `A`, starting at index `k`. -/
private def sortedBlock (A : Finset ℤ) (j k : ℕ) (h : k + j ≤ A.card) : Fin j ↪o ℤ :=
  OrderEmbedding.ofStrictMono
    (fun i => A.orderEmbOfFin rfl ⟨k + i.val, by have := i.isLt; omega⟩)
    (fun _ _ hij => (A.orderEmbOfFin rfl).strictMono (Nat.add_lt_add_left hij k))

private theorem sortedBlock_mem (A : Finset ℤ) {j k : ℕ} {h : k + j ≤ A.card} (i : Fin j) :
    sortedBlock A j k h i ∈ A :=
  A.orderEmbOfFin_mem rfl _

/-- The sums of the first and last `j` elements bound every restricted `j`-sum. -/
private theorem sum_bounds (A : Finset ℤ) {j : ℕ} (hj : j ≤ A.card) :
    let first := sortedBlock A j 0 (by omega)
    let last := sortedBlock A j (A.card - j) (by omega)
    (∑ i, first i) ∈ sums j A ∧ (∑ i, last i) ∈ sums j A ∧
      ∀ s ∈ sums j A, (∑ i, first i) ≤ s ∧ s ≤ (∑ i, last i) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact mem_sums_iff_orderEmb.mpr ⟨sortedBlock A j 0 (by omega), sortedBlock_mem A, rfl⟩
  · exact mem_sums_iff_orderEmb.mpr
      ⟨sortedBlock A j (A.card - j) (by omega), sortedBlock_mem A, rfl⟩
  intro s hs
  obtain ⟨f, hf, rfl⟩ := mem_sums_iff_orderEmb.mp hs
  let rank (i : Fin j) : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨f i, hf i⟩
  have hRank : StrictMono rank := fun _ _ hij =>
    (A.orderIsoOfFin rfl).symm.strictMono (f.strictMono hij)
  have hEval (i : Fin j) : A.orderEmbOfFin rfl (rank i) = f i := by
    change ((A.orderIsoOfFin rfl) ((A.orderIsoOfFin rfl).symm ⟨f i, hf i⟩) : ℤ) = f i
    rw [OrderIso.apply_symm_apply]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [← hEval i]
    apply (A.orderEmbOfFin rfl).monotone
    change 0 + i.val ≤ (rank i).val
    simpa only [Nat.zero_add] using le_rank hRank i
  · -- Count from the right to bound each rank using the same argument.
    let reverseRank (i : Fin j) := (rank i.rev).rev
    have hReverse : StrictMono reverseRank := fun _ _ hij =>
      Fin.rev_lt_rev.mpr (hRank (Fin.rev_lt_rev.mpr hij))
    apply Finset.sum_le_sum
    intro i _
    have hi := le_rank hReverse i.rev
    simp only [reverseRank, Fin.rev_rev, Fin.val_rev] at hi
    have hi' := i.isLt
    have hr := (rank i).isLt
    rw [← hEval i]
    exact (A.orderEmbOfFin rfl).monotone (show (rank i).val ≤ A.card - j + i.val by omega)

private theorem card_sums_insert_add_card_inter {A : Finset ℤ} {t : ℤ}
    (ht : t ∉ A) (j : ℕ) :
    (sums (j + 1) (insert t A)).card +
      (sums (j + 1) A ∩ (sums j A).image (t + ·)).card =
      (sums (j + 1) A).card + (sums j A).card := by
  rw [sums_insert ht, Finset.card_union_add_card_inter,
    Finset.card_image_of_injective _ (fun x y h => add_left_cancel h)]

/-- If `A` has at least five elements, it has two extensions `B` and `C` by one point, each with
`(sums 2 A).card + A.card` pair sums, such that `C` has `(sums 2 A).card + (sums 3 A).card` triple
sums and `B` has one fewer. The new point is `t` for `B` and `t + 1` for `C`, where `t` is the
largest triple sum of `A` minus its smallest pair sum. -/
theorem exists_extensions (A : Finset ℤ) (hA : 5 ≤ A.card) :
    ∃ B C : Finset ℤ, A ⊆ B ∧ A ⊆ C ∧ B.card = A.card + 1 ∧ C.card = A.card + 1 ∧
      (sums 2 B).card = (sums 2 A).card + A.card ∧
      (sums 2 C).card = (sums 2 A).card + A.card ∧
      (sums 3 B).card + 1 = (sums 2 A).card + (sums 3 A).card ∧
      (sums 3 C).card = (sums 2 A).card + (sums 3 A).card := by
  let e := A.orderEmbOfFin rfl
  let a := e ⟨0, by omega⟩
  let b := e ⟨1, by omega⟩
  let x := e ⟨A.card - 3, by omega⟩
  let y := e ⟨A.card - 3 + 1, by omega⟩
  let z := e ⟨A.card - 3 + 2, by omega⟩
  let t := x + y + z - (a + b)
  have hbx : b < x := e.strictMono (show 1 < A.card - 3 by omega)
  have hay : a < y := e.strictMono (show 0 < A.card - 3 + 1 by omega)
  have hA_le_z (u : ℤ) (hu : u ∈ A) : u ≤ z := by
    obtain ⟨i, rfl⟩ := Set.mem_range.mp (show u ∈ Set.range e by simpa [e] using hu)
    exact e.monotone (show i.val ≤ A.card - 3 + 2 by have := i.isLt; omega)
  have ha_le_A (u : ℤ) (hu : u ∈ A) : a ≤ u := by
    obtain ⟨i, rfl⟩ := Set.mem_range.mp (show u ∈ Set.range e by simpa [e] using hu)
    exact e.monotone (Nat.zero_le i.val)
  have ht (u : ℤ) (hu : t ≤ u) : u ∉ A := by
    intro humem
    have := hA_le_z u humem
    dsimp [t] at hu
    omega
  obtain ⟨hminPair, _, hpair⟩ := sum_bounds A (j := 2) (by omega)
  obtain ⟨_, hmaxTriple, htriple⟩ := sum_bounds A (j := 3) (by omega)
  simp only [Fin.sum_univ_two, Fin.sum_univ_three] at hminPair hpair hmaxTriple htriple
  have hminPair' : a + b ∈ sums 2 A := hminPair
  have hmaxTriple' : x + y + z ∈ sums 3 A := hmaxTriple
  have hpairBounds (s : ℤ) (hs : s ∈ sums 2 A) : a + b ≤ s ∧ s ≤ y + z := by
    have hyIndex : (⟨A.card - 2, by omega⟩ : Fin A.card) = ⟨A.card - 3 + 1, by omega⟩ :=
      Fin.ext (show A.card - 2 = A.card - 3 + 1 by omega)
    have hzIndex : (⟨A.card - 2 + 1, by omega⟩ : Fin A.card) =
        ⟨A.card - 3 + 2, by omega⟩ :=
      Fin.ext (show A.card - 2 + 1 = A.card - 3 + 2 by omega)
    have h := hpair s hs
    change a + b ≤ s ∧ s ≤ e ⟨A.card - 2, by omega⟩ + e ⟨A.card - 2 + 1, by omega⟩ at h
    simpa only [hyIndex, hzIndex] using h
  have htripleBound (s : ℤ) (hs : s ∈ sums 3 A) : s ≤ x + y + z := (htriple s hs).2
  have hnewPairs (u : ℤ) (hu : t ≤ u) :
      (sums 2 (insert u A)).card = (sums 2 A).card + A.card := by
    have hdisj : Disjoint (sums 2 A) (A.image (u + ·)) := by
      refine Finset.disjoint_left.mpr (fun s hs hnew => ?_)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hnew
      have hUpper := (hpairBounds _ hs).2
      have hLower := ha_le_A v hv
      dsimp [t] at hu
      omega
    rw [sums_insert (ht u hu), sums_one, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun p q h => add_left_cancel h)]
  have hcollision : sums 3 A ∩ (sums 2 A).image (t + ·) = {x + y + z} := by
    ext s
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, p, hp, rfl⟩
      have hUpper := htripleBound _ hs
      have hLower := (hpairBounds _ hp).1
      dsimp [t] at hUpper ⊢
      omega
    · rintro rfl
      exact ⟨hmaxTriple', a + b, hminPair', by dsimp [t]; omega⟩
  have hnoCollision : Disjoint (sums 3 A) ((sums 2 A).image ((t + 1) + ·)) := by
    refine Finset.disjoint_left.mpr (fun s hs hnew => ?_)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hnew
    have hUpper := htripleBound _ hs
    have hLower := (hpairBounds _ hp).1
    dsimp [t] at hUpper
    omega
  have ht₀ := ht t le_rfl
  have ht₁ := ht (t + 1) (by omega)
  refine ⟨insert t A, insert (t + 1) A, Finset.subset_insert _ _, Finset.subset_insert _ _,
    Finset.card_insert_of_notMem ht₀, Finset.card_insert_of_notMem ht₁, hnewPairs t le_rfl, hnewPairs (t + 1) (by omega), ?_, ?_⟩
  · have h := card_sums_insert_add_card_inter ht₀ 2
    rw [hcollision, Finset.card_singleton, Nat.add_comm ((sums 3 A).card)] at h
    exact h
  · have h := card_sums_insert_add_card_inter ht₁ 2
    rw [Finset.disjoint_iff_inter_eq_empty.mp hnoCollision, Finset.card_empty, Nat.add_zero,
      Nat.add_comm ((sums 3 A).card)] at h
    exact h

end RestrictedSums
