"""Search bands at k = 13 or 14, recount by subsets, and optionally emit Lean."""

from argparse import ArgumentParser
from itertools import combinations
from math import comb
from random import Random


def cap(total, order, length):
    return sum(comb(total - length, order - degree) * (degree * (length - degree) + 1)
               for degree in range(min(order, length) + 1))


def search(total, order, length):
    upper = cap(total, order, length)
    targets = range(cap(total, order, length + 1) + 1, upper + 1)
    if not targets:
        return []
    initial = [((1 << (degree * (length - degree) + 1)) - 1) << comb(degree, 2)
               if degree <= length else 0 for degree in range(order + 1)]
    found = {}
    random = Random(100 * order + length)
    for attempt in range(100_000):
        width = random.randint(max(total - length, upper // 5), upper * 3)
        if length <= total - 10 and attempt >= 10_000:
            width = random.randint(upper, upper * 10)
        outside = random.sample(range(length + 1, length + 1 + width), total - length)
        masks = initial.copy()
        for value in outside:
            for degree in range(order, 0, -1):
                masks[degree] |= masks[degree - 1] << value
        size = masks[order].bit_count()
        if size in targets and (size not in found or max(outside) < found[size][-1]):
            found[size] = sorted(outside)
        if len(found) == len(targets):
            break
    if len(found) != len(targets):
        raise ValueError((order, length, sorted(set(targets) - found.keys())))
    return [found[size] for size in targets]


def verify(total, order, table):
    sizes = set()
    for length in range(total, -1, -1):
        for outside in table[length] if length < total else [[]]:
            points = set(range(length)).union(outside)
            if len(points) != total:
                raise ValueError((length, outside))
            sizes.add(len({sum(part) for part in combinations(points, order)}))
        expected = set(range(order * (total - order) + 1, cap(total, order, length) + 1))
        if sizes != expected:
            raise ValueError((order, length, sizes ^ expected))
    return len(sizes)


def lean_source(total, order, table):
    print("import RestrictedSums.SmallCheck\nimport RestrictedSums.Central\n\nnamespace RestrictedSums")
    print("set_option maxRecDepth 8192")
    print("set_option exponentiation.threshold 65536")
    print("set_option maxHeartbeats 2000000")
    print("private theorem joinBands {order length count start next : ℕ} {left right : List (List ℕ)}")
    print("    (first : checkBand order length count start left = true)")
    print("    (second : checkBand order length count next right = true)")
    print("    (step : start + left.length = next) :")
    print("    checkBand order length count start (left ++ right) = true := by")
    print("  subst next")
    print("  induction left generalizing start with")
    print("  | nil => simpa using second")
    print("  | cons head tail ih =>")
    print("    rw [checkBand, Bool.and_eq_true] at first")
    print("    rw [List.cons_append, checkBand, Bool.and_eq_true]")
    print("    exact ⟨first.1, ih first.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using second)⟩")
    rows = []
    for length, row in enumerate(table):
        chunks = []
        for start in range(0, len(row), 16):
            name = f"chunk{length}_{start}"
            chunks.append(name)
            print(f"private def {name} : List (List ℕ) := {row[start:start+16]}")
            target = cap(total, order, length + 1) + 1 + start
            print(f"private theorem {name}_ok : checkBand {order} {length} {total-length} "
                  f"{target} {name} = true := by decide +kernel")
        rows.append(" ++ ".join(chunks) or "[]")
        if chunks:
            proof = chunks[0] + "_ok"
            for name in chunks[1:]:
                proof = f"joinBands ({proof}) {name}_ok (by decide)"
            print(f"private theorem band{length} : checkBand {order} {length} {total-length} "
                  f"{cap(total, order, length+1)+1} ({rows[-1]}) = true := by")
            print(f"  exact {proof}")
    print(f"private def witnesses : List (List (List ℕ)) := [{', '.join(rows)}]")
    print(f"private theorem verified : checkTable {order} {total} witnesses = true := by")
    print("  unfold checkTable")
    print(f"  rw [show List.range {total} = {list(range(total))} by decide]")
    for length in range(total):
        print("  rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true]")
        proof = f"exact band{length}" if table[length] else "rfl"
        print("  refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩")
        print(f"  · {proof}")
    print("  rfl")
    label = "thirteen" if total == 13 else "fourteen"
    name = f"exists_sums_{order}_{label}"
    print(f"theorem {name} {{length count target : ℕ}} (total : length + count = {total})")
    print(f"    (lower : {order} * ({total} - {order}) + 1 ≤ target) (upper : target ≤ blockCap {order} count length) :")
    print(f"    ∃ points : Finset ℤ, points.card = {total} ∧ block length ⊆ points ∧ (sums {order} points).card = target :=")
    print("  exists_of_checkTable (by decide) verified total lower upper")
    print(f"#print axioms {name}")
    if (total, order) == (13, 6):
        print("""
theorem exists_sums_7_fourteen {length count target : ℕ} (total : length + count = 14)
    (lower : 50 ≤ target) (upper : target ≤ blockCap 7 count length) :
    ∃ points : Finset ℤ, points.card = 14 ∧ block length ⊆ points ∧ (sums 7 points).card = target := by
  cases count with
  | zero =>
    rw [blockCap_zero_points (by omega)] at upper
    refine ⟨block length, ?_, Finset.Subset.refl _, ?_⟩
    · rw [card_block]; omega
    · rw [card_sums_block (by omega)]; omega
  | succ rest =>
    have before : length + rest = 13 := by omega
    exact central_of_previous (order := 6) (by decide) before
      (fun _ => exists_sums_6_thirteen before) lower upper

#print axioms exists_sums_7_fourteen""")
    print("end RestrictedSums")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=int, choices=(5, 6), help="emit a Lean proof to stdout")
    parser.add_argument("--total", type=int, choices=(13, 14), default=13)
    args = parser.parse_args()
    total = args.total
    for order in [args.lean] if args.lean else (5, 6):
        table = [search(total, order, length) for length in range(total)]
        count = verify(total, order, table)
        if args.lean:
            lean_source(total, order, table)
        else:
            print(f"h={order} k={total} [{order*(total-order)+1}, {comb(total, order)}] "
                  f"{count} sizes verified for all block lengths")


if __name__ == "__main__":
    main()
