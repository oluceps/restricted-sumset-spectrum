module

public import RestrictedSums.MixedTail
public import RestrictedSums.SparseFill

@[expose] public section

namespace RestrictedSums.Chain.Mixed

def spare (excess : ℕ) := excess - max 11 ((excess + 25) / 7)

def positions (order heads tails : ℕ) := 11 * heads + (2 * order + 8) * tails

def total (order heads tails degree : ℕ) :=
  (if degree < 5 then heads else tails) * digits order degree

def scale := 10000

def carry (order excess value : ℕ) :=
  value * (order - 3) / (2 * (order - 3) + spare excess) + 1

def estimate (order excess : ℕ) (charge : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 => scale * charge (order - count) +
      carry order excess (estimate order excess charge count)

def risk (order excess : ℕ) (charge : ℕ → ℕ) :=
  let step := carry order excess
  step (step (step (estimate order excess charge (order + 1 - 3))))

def check (order excess heads tails : ℕ) : Bool :=
  let charge := total order heads tails
  let loss := risk order excess charge
  decide (0 < tails ∧ positions order heads tails ≤ 2 * order + spare excess) &&
    decide (loss ≤ scale) &&
    (List.range (order - 2)).all fun index =>
      let degree := index + 3
      let rank := order - degree
      decide (scale * (excess + 4 * rank + 2) ≤
        (rank + 1) * (scale + charge degree * (scale - loss)))

variable {layout : Layout} {base : Points} {degree order heads tails excess extra : ℕ}

theorem fall (fixed : layout.core = series base) (large : 7 ≤ layout.order)
    (room : 2 * layout.order + spare excess ≤ layout.size) (start : 3 ≤ degree) :
    (2 * (layout.order - 3) + spare excess) * layout.nominal (degree + 1) ≤
      (layout.order - 3) * layout.nominal degree := by
  by_cases le : degree + 1 ≤ layout.order
  · let rank := layout.order - degree
    let free := layout.size - 2 * degree
    have step : free * layout.nominal (degree + 1) ≤ rank * layout.nominal degree := by
      have selected := next_weight base (layout.size - 2 * (degree + 1))
        (layout.order - (degree + 1))
      have now := layout.nominal_padded fixed le
      have prev := layout.nominal_padded fixed (show degree ≤ layout.order by omega)
      rw [show layout.size - 2 * degree = layout.size - 2 * (degree + 1) + 2 by omega,
        show layout.order - degree = layout.order - (degree + 1) + 1 by omega] at prev
      rw [← now, ← prev] at selected
      rw [show free = layout.size - 2 * (degree + 1) + 2 by unfold free; omega,
        show rank = layout.order - (degree + 1) + 1 by unfold rank; omega]
      exact_mod_cast selected
    have factor : rank * (2 * (layout.order - 3) + spare excess) ≤
        (layout.order - 3) * free := by
      have lower : 2 * rank + spare excess ≤ free := by unfold free rank; omega
      have upper : rank ≤ layout.order - 3 := by unfold rank; omega
      apply le_trans _ (Nat.mul_le_mul_left _ lower)
      nlinarith [Nat.mul_le_mul_right (spare excess) upper]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < rank by unfold rank; omega)
    rw [← mul_assoc, mul_left_comm rank (layout.order - 3)]
    exact (Nat.mul_le_mul_right _ factor).trans (by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ step)
  rw [Layout.nominal_zero (by omega), mul_zero]
  exact Nat.zero_le _

theorem carry_bound (fixed : layout.core = series base) (large : 7 ≤ layout.order)
    (room : 2 * layout.order + spare excess ≤ layout.size) (start : 3 ≤ degree) (value : ℕ) :
    value * layout.nominal (degree + 1) ≤ carry layout.order excess value * layout.nominal degree := by
  let width := 2 * (layout.order - 3) + spare excess
  have positive : 0 < width := by unfold width; omega
  have rounded : value * (layout.order - 3) ≤ width * carry layout.order excess value := by
    rw [carry, mul_comm]
    exact (Nat.lt_mul_div_succ _ positive).le
  apply Nat.le_of_mul_le_mul_left _ positive
  rw [mul_left_comm, ← mul_assoc width]
  exact (Nat.mul_le_mul_left value (fall fixed large room start)).trans (by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ rounded)

theorem estimate_bound (rows : Rows layout) (fixed : layout.core = series base)
    (large : 7 ≤ layout.order) (room : 2 * layout.order + spare excess ≤ layout.size)
    (test count degree : ℕ) (start : 3 ≤ test) (sum : degree + count = layout.order + 1) :
    scale * rows.tax test count ≤
      estimate layout.order excess rows.charge count * layout.nominal (test + degree) := by
  induction count generalizing degree with
  | zero => simp [Rows.tax]
  | succ count ih =>
    have prior := ih (degree + 1) (by omega)
    rw [← add_assoc] at prior
    rw [Rows.tax, estimate, show layout.order - count = degree by omega, mul_add, add_mul,
      ← mul_assoc]
    exact Nat.add_le_add_left (prior.trans (carry_bound fixed large room (by omega) _)) _

theorem risk_bound (rows : Rows layout) (fixed : layout.core = series base)
    (large : 7 ≤ layout.order) (room : 2 * layout.order + spare excess ≤ layout.size)
    (test : ℕ) (start : 3 ≤ test) :
    scale * rows.tax test (layout.order + 1 - 3) ≤
      risk layout.order excess rows.charge * layout.nominal test := by
  have bound := estimate_bound rows fixed large room test (layout.order + 1 - 3) 3 start (by omega)
  exact ((bound.trans (carry_bound (degree := test + 2) fixed large room (by omega) _)).trans
    (carry_bound (degree := test + 1) fixed large room (by omega) _)).trans
    (carry_bound fixed large room start _)

theorem capacity (passed : check order excess heads tails = true) (few : base.card ≤ extra)
    (size : base.card + extra = excess) (start : 3 ≤ degree) (le : degree ≤ order) :
    scale * compactWeight base extra (order - degree + 1) ≤
      scale * compactWeight base extra (order - degree) +
      (if degree < 5 then heads else tails) * (digits order degree *
        ((scale - risk order excess (total order heads tails)) * compactWeight base extra (order - degree))) := by
  simp only [check, Bool.and_eq_true] at passed
  have bound := List.all_eq_true.mp passed.2 (degree - 3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel start, decide_eq_true_eq, total, mul_assoc (if degree < 5 then heads else tails)]
    at bound
  exact Sparse.budget_step few size bound

end RestrictedSums.Chain.Mixed
