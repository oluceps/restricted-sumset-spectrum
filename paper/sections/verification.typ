#import "../style.typ": rules

= Formal verification and certificates <sec-verification>

The accompanying development uses Lean 4 @lean and Mathlib @mathlib, both at
version 4.36.0. It defines the restricted sumset as the image of the family of
$h$-element subsets under summation. For @thm-block the same witness realizes
the target at both complementary orders.

Lean follows the order-four proof of @sec-low. It checks the six ten-element
sets by counting distinct sums at orders two through four. For the eleven-element
sets it uses complementation to recover the counts above order five.
Lean proves the exactness statement in @cor-group. It verifies the range test on
triples of natural numbers. For inputs of total bit length $n$, it bounds the bit
length of every product the test forms by $O(n^2)$. An instrumented copy of the
test returns the same answers and charges $(|a|+1)(|b|+1)$ for a product of
numbers with $|a|$ and $|b|$ bits, $|a|+|b|+1$ for an addition, subtraction,
minimum or comparison and $|t|+1$ for $floor(log_2 t)$. Control flow is free.
The total charge is at most $20(n+1)^4$. A two-stack Turing machine in Mathlib
pops its input without inspecting it and then answers yes. It solves the promise
problem in $n+1$ steps. The Turing machine bound and the complexity classes in
@prop-complexity are proved on paper.

#figure(
  table(
    columns: (1fr, 1.2fr), align: left, stroke: none, inset: (x: 5pt, y: 2.5pt),
    table.hline(stroke: rules.top),
    table.header([Mathematical statement], [Lean declaration in `RestrictedSums`]),
    table.hline(stroke: rules.mid),
    [@thm-spectrum], [`full_spectrum`],
    [@thm-block], [`full_block_spectrum`],
    [@prop-prepare], [`Chain.prepare_short`],
    [@prop-large], [`Chain.high_filling`],
    [@prop-finite, exceptional pairs], [`Chain.Mixed.filling`],
    [@prop-small], [`Chain.low_filling`],
    [@prop-long, $b>=3m-6$], [`Chain.seventh_band`],
    [@prop-central], [`Chain.central_interval`],
    [@prop-low], [`Chain.low_interval`],
    [@sec-low, $h=4$ and $k>=15$], [`Chain.Fourth.band`],
    [@cor-group, existence], [`problem_five`, `ordered_problem_five`],
    [@cor-group, exactness], [`ordered_spectrum`],
    [Ordered group boundary], [`ordered_problem_five_iff`],
    [Reduction on promised instances], [`Decision.no_promise_reduction`],
    [Correctness of the range test], [`Decision.accepts_iff`],
    [Bit lengths in the range test], [`Decision.accepts_bits`],
    [Bit cost of the range test], [`Decision.acceptsCosted_snd_le`],
    [Promise problem on a Turing machine], [`Decision.promise_linear_time`],
    table.hline(stroke: rules.top),
  ),
  caption: [Entry points after importing `RestrictedSums`.],
) <tab-lean>

The comparator checks the restatements `spectrum` and `block_spectrum` in
`Solution.lean`. The latter keeps only the count at order $h$.

With the dependencies installed, run these commands from the repository root.

```sh
lake build
lake env lean scripts/check_problem_five.lean
python3 scripts/check_fifth.py
python3 scripts/check_mixed.py
python3 scripts/check_octet.py
python3 scripts/check_paper.py
```

The Lean script restates the conclusions using sums over subsets and reports the
axioms of the main declarations. These use only propositional extensionality,
classical choice and soundness of quotients. The numerical certificates are
checked by kernel evaluation. The Python programs independently check the
tables in @sec-small, the sets and schedules in @sec-finite, the $873$ transitions
in @sec-central and the examples and signed tables. At order four they check
the six sets in @sec-low and recompute the attainable losses for the $451$
bands with $11<=q<=48$ retained there. None supplies an assumption to Lean.

*Use of AI tools.* AI tools assisted in developing the arguments, searching for
small sets, formalizing the proofs, checking the computations and drafting the
exposition.
