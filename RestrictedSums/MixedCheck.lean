module

public import RestrictedSums.MixedBudget
public import RestrictedSums.SparseCheck

@[expose] public section

namespace RestrictedSums.Chain.Mixed

def plans : List (ℕ × ℕ) :=
  [(1, 1), (2, 1), (1, 2), (2, 2), (3, 2), (3, 3), (4, 3), (5, 3), (5, 4), (6, 4)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem checked : (List.range' 7 10).all (fun order =>
    (Sparse.exceptions order).all fun excess =>
      plans.any fun pair => check order excess pair.1 pair.2) = true := by
  decide +kernel

theorem schedule {order excess : ℕ} (large : 7 ≤ order) (small : order ≤ 16)
    (mem : excess ∈ Sparse.exceptions order) : ∃ heads tails, check order excess heads tails = true := by
  have inside : order ∈ List.range' 7 10 := List.mem_range'.mpr ⟨order - 7, by omega, by omega⟩
  obtain ⟨pair, _, good⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked _ inside) _ mem)
  exact ⟨pair.1, pair.2, good⟩

end RestrictedSums.Chain.Mixed
