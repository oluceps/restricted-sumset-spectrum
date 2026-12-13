/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import RestrictedSums.Decision

public section

namespace RestrictedSums

open Finset

theorem block_spectrum (h m r t : ℕ) (a : ℤ) (hk : h ≤ m + r) :
    (∃ A : Finset ℤ, A.card = m + r ∧ Icc a (a + (m : ℤ) - 1) ⊆ A ∧ (sums h A).card = t) ↔
      h * (m + r - h) + 1 ≤ t ∧ t ≤ blockCap h r m := by
  have bound := full_block_spectrum h (m + r) m t a hk (by omega)
  rw [Nat.add_sub_cancel_left] at bound
  refine Iff.trans ?_ bound
  constructor
  · rintro ⟨points, card, kept, hits⟩
    have same := card_sums_compl points (h := h) (by omega)
    rw [card, hits] at same
    exact ⟨points, card, kept, hits, same⟩
  · rintro ⟨points, card, kept, hits, _⟩
    exact ⟨points, card, kept, hits⟩

theorem spectrum (h k t : ℕ) (hk : h ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ (sums h A).card = t) ↔
      h * (k - h) + 1 ≤ t ∧ t ≤ k.choose h :=
  full_spectrum h k t hk

end RestrictedSums
