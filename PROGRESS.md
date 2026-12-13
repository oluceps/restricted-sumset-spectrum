# Research progress on Nathanson's Problem 5

Write \(H=\min(h,k-h)\), \(b=k-2H\) and \(N=\binom{k}{H}\). The goal is to realize every integer from \(h(k-h)+1\) to \(N\). The prescribed-block version also requires the set to contain \(I_m=\{0,\ldots,m-1\}\) and changes the upper bound to \(U(m)=[z^H]F_{I_m}(z)(1+z)^{k-m}\). Taking \(m=0\) recovers the original existence problem.

**Record format.** Each major milestone records the result, key idea, verification status and files for checking it. Corrections and superseded arguments are identified separately. Dates refer to compilation of the notes. Only results explicitly marked as Lean proofs have been formalized at the stage described.

**Current result.** Lean proves existence for all parameters in Nathanson's Problem 5 over the integers, abelian groups of unbounded exponent and nontrivial ordered abelian groups. Over the integers it also proves the complete spectrum for any prescribed block. All final 372 parameter pairs are covered. The file `Decision.lean` proves that every promised input has a positive answer and verifies a decision procedure rejecting invalid inputs. Lean also proves the exact spectrum in nontrivial ordered abelian groups and bounds the bit cost of the procedure in a schoolbook cost model. A machine in Mathlib's TM2 model answers the promise problem in linear time. Section 7 of `UNIFIED.md` gives the binary bit-complexity analysis. A Turing machine time bound for the language rejecting invalid inputs, the complexity-class conclusions and the longest-run corollary remain paper arguments. The entries below preserve the chronology of the earlier approaches.

**Verification.** After `lake build` run `lake env lean scripts/check_problem_five.lean`. The script restates the existence claims using `powersetCard` and `image`, checks axiom dependencies and tests the decision procedure. The command `python3 scripts/check_mixed.py` independently checks the final two constructions and schedules. See `paper/main.pdf` and Sections 1 and 5–7 of `UNIFIED.md` for the current proof. The six targets in `comparator.json` cover both integer spectra, existence in groups of unbounded exponent, the ordered-group criterion, the exact spectrum in ordered groups and decision procedure correctness. Revision `9b5a548` in the local research archive contains the earlier manuscript and the `Fourfold` and `SmallSets` files mentioned below. The manuscript is also published as a [release asset](https://github.com/oluceps/restricted-sumset-spectrum/releases/download/manuscript-2026-12-09/restricted-sumsets-at-most-four-summands-2026-12-09.pdf).

## 2026-12-13 · Integration and verified results

| Result | Key idea | Verification and sources |
|---|---|---|
| Prescribed-block spectrum for \(H\le4\) or \(k\le12\) | Take complements to lower the order. Shorten the block and fill only the new band between adjacent bounds. Separated union multiplies the counting polynomials. | Lean, `Solution.lean`, `RestrictedSums.lean` and the earlier manuscript ([release asset](https://github.com/oluceps/restricted-sumset-spectrum/releases/download/manuscript-2026-12-09/restricted-sumsets-at-most-four-summands-2026-12-09.pdf)) |
| Finite verification of all orders through \(k\le14\) | Tables of witnesses cover orders five and six for sizes 13 and 14. Insert an adjacent point at odd size and use complementation to get the even middle order. | Lean, `RestrictedSums/Central.lean` and `scripts/check_thirteen.py`. Commands in `RESEARCH.md` |

## 2026-12-13 · Extensions to specific ranges

| Result | Key idea | Verification and sources |
|---|---|---|
| Long blocks \(m\ge k-m\) and an early sparse bound \(k\ge20000H^3\) | Move one point to shrink the initial excess, then refine order by order using blocks with relations. | Proposed paper proof in `RESEARCH.md`. The linear bound later superseded the sparse bound. |
| \(H\le5\) | Count fourth- and fifth-order losses together and reuse the fourth-order certificates in an interval recurrence. | Proposed computer-assisted proof, `FIVEFOLD.md` and `check_fivefold.py` |
| An exponentially long upper interval for fixed \(b\) | Orthogonal sign rows and an integer projection rule out unintended equalities. | Proposed paper proof, `DENSE.md` and `scripts/check_dense.py` |
| Central range \(b\le22\), later \(b\le32\), and long blocks \(m\ge6,\ b\le7m-19\) | Alternate extreme points to force every outside point into each coincidence. Compute internal losses on fixed sets of five to eight points. | Proposed paper and computer-assisted proof, `CENTRAL.md` and `scripts/check_central.py` |
| \(k\ge384H\) | Marked points share orthogonal basis vectors across orders. Choose greedily by actual loss. Separate point estimates by tag size correct the coefficient error in the earlier \(1024H\) argument. | Proposed paper proof, `LINEAR.md` and `scripts/check_linear.py` |
| Lower interval at every order through \(N^{23/24}\), later \(N^{1-o(1)}\) | Reserve right points and add left points in batches to adjust one order repeatedly. An exponent approaching 1 does not imply coverage proportion approaching 1. | Proposed paper proof, Section 5 of `RESEARCH.md` and `BATCH.md` |

## 2026-12-13 · Reusing one set at successive orders

**New construction.** Two triples projecting locally to arithmetic progressions represent two binary digits. An extra coordinate forces the two numbers to sum to \(d-1\), giving exactly \(d\) representations. Each step forces all old outside points to participate, then reuses the same internal set. The correct choice of signs gives contribution exactly \(dV_s\) at order \(s\). See Sections 1–3 of `COUNTER.md`.

| Result | Key idea | Verification status |
|---|---|---|
| \(33\le b\le H\), including the entire line \(k=3H\) after combination | The seven-point table supplies 0–5 first. Activate binary digits progressively as the order increases, using all bits for the final unit adjustment. | Sections 4–5, proposed paper proof |
| \(H\ge640,\ H<b<382H\) | Use separated relation blocks through at most order 19, bounding the weight drop per replacement before switching to the binary construction. | Section 6, proposed paper proof. Recomputing with the final coefficients gives 400, 359 and 438 for the last three budget entries. The maximum remains 453. |
| Only finitely many parameters remain after combination. Integer decision lies in P. | Accept the covered ranges directly. Enumerate rational subspaces for remaining bounded \(k\) without knowing the answers in advance. | Section 7, conditional on proposed arguments awaiting independent review. Existence for all parameters was still open at this stage. |

The command `python3 scripts/check_counter.py` passed all 2187 sign vectors of the seven-point table, 834 encoded differences, all-order subset sums of 35 small sets, budget constants and six large examples. The large cases checked outside points and weight recurrences without exhaustive subset enumeration.

**Range remaining at this stage.** Combining the proposed results forces any counterexample to satisfy \(6\le H\le639,\ \max(33,H+1)\le b<382H\), starting at \(k=45,H=6\). It must also satisfy the target lower bound of Section 5 of `RESEARCH.md`.

## 2026-12-13 · Combining chains of outside points

| Result | Key idea | Where to check |
|---|---|---|
| Repeated adjustments at one order | The difference between positive and negative outside counts alternates between 1 and 0. Multiply representation counts of five- and seven-point groups and add counts of consecutive steps at one order. | Section 3 of `CHAINS.md` |
| Greedy choices across chains | Change one digit on one chain at a time. Bound the relative weight drop caused by other chains using total accepted loss. Join available digits backwards. | Section 4 |
| Joint treatment of orders three and four | Include all higher-order corrections in the polynomial. Group by the cubic coefficient and join intervals in fourth-order units within each group. Reserve at most four small sets. | Section 5 |
| First weight ratio argument | A minimal representation after deletion may reuse the deleted point. The early proof combined increasing ordinary coefficients with decreasing binomial-normalized coefficients and used an antisymmetric derivative to prove closure under products. | Superseded by the general deletion bound below |

**Proposed computer-assisted proof.** The command `python3 scripts/check_chains.py` checks sufficient conditions over the finite range above. Inequalities on whole parameter intervals establish reachability of all targets. Combined with the prerequisites this gives proposed proofs for all parameters of both the prescribed-block result and existence in the interval of Problem 5. The mathematics and program still needed independent review. The general result remained unformalized and the scope of the existing Lean theorems was unchanged.

**Checks in this round.** A full rerun with coefficient checks passed 17,102 closed intervals containing 77,900,180 pairs. Direct chains covered 77,888,768 pairs. Reserving one, two or four batches covered 3,211, 974 and 7,227 respectively. For \(k=45,H=6\), `python3 scripts/check_chains_boundary.py` separately used 20-point subset sums and exact intervals to check the 1,338,268 targets above \(U(8)\). Reruns for order five, the central region including its boundary, the linear bound and the binary construction also passed. See Section 6 of `CHAINS.md` for commands and scope.

**Cross-term check.** The same boundary script enumerated the separated union of two ten-point chains directly. Their third-order deductions are 7 and 6 units. From order six add back \(7\cdot6=42\) units counted twice. The coefficients agreed at every order.

## 2026-12-13 · Lean proof of adjustments across chains

**Abstract greedy argument.** The file `RestrictedSums/ChainSchedule.lean` allows each integer weight to depend on all earlier digits. Work backwards to prove that the remaining interval covers the gaps between choices, then choose the largest affordable digit going forward. Budgeting for both the accumulated weight drop and the current remainder avoids recovering each earlier digit total separately in the induction. The Lean theorem assumes actual weights satisfy `Controlled` and the schedule satisfies `Plan`.

**Quadratic budget.** Let \(R_*=\sum K_s r_s\) sum the products of remainder bounds and relative damage rates over the orders. The former requirement \(R_*\le\alpha(1-\alpha)\) weakens to \(\alpha^2+2R_*\le1\) with \(\alpha>0\). Track the square of the remaining weight fraction \(y\). When the fraction falls by \(\Delta\) the expenditure at the current slope is at least \(y\Delta\), enough to cover the decrease in the square in the budget inequality. Lean verified `credit_step` and `Plan.complete`.

**Boundary digits.** The file `RestrictedSums/ChainDigits.lean` enumerates all support sizes of each target vector recursively, multiplying representation counts across groups and adding them across consecutive steps of one order. The first version reached 1578 with 29 records. This stage used 25 records from the common sequence below, giving digits 0–59 and 0–44 at orders five and six respectively. The theorem `boundary_digits` proves that every \(0\le D\le2109\) admits \(D=35d_5+d_6\). The actual integer sets and two further records appear below.

## 2026-12-13 · General weight bounds and a common digit table

**Deletion bound.** Fix a representation of every distinct \(p+1\)-term sum, mark a point and record it with the remaining sum. Double counting gives \((p+1)|S_{p+1}|\le |A|\,|S_p|\), allowing another representation of the remainder to reuse the point. The file `RestrictedSums/ChainWeights.lean` proves the results for the existing `sums` and `profile` definitions. They are `deletion_bound`, `previous_weight`, `next_weight` and `next_weight_sharp`. The last two require one specified point in, or one in and another out, respectively. See Section 1 of `UNIFIED.md` and Section 2 of `CHAINS.md` for the forms with denominators cleared.

**Completing low-order digits.** Use the five-, six- and seven-term prefixes of \(0,1,2,4,7,13,24\). The six-point group supplies the missing digit 5 at support 4. With the quadratic budget and the extra hypotheses on fixed-part coefficients removed, `python3 scripts/check_chains.py` again covered all 77,900,180 pairs in 17,060 intervals. Direct chains and one, two or four reserved batches covered 77,889,718, 2,546, 479 and 7,437 respectively. The command `python3 scripts/check_chains_boundary.py` enumerated all \(3^{12}\) sign vectors and subset sums of two 20-point examples and passed the exact interval check for 1,338,268 boundary targets.

## 2026-12-13 · Unifying order five, high orders and sparse ranges

| Range | Key idea | Verification |
|---|---|---|
| \(H\ge200,\ b\ge33\) | Seven- and six-point groups supply supports 1–13. The binary part need only count through \(\min(b+2,4H)\). The chain count \(\lceil5b/(13H)\rceil\) absorbs growth in \(b/H\). | Section 2 of `UNIFIED.md`, paper argument and small tables in `check_high_orders` |
| \(5\le H\le199,\ b\ge382H\) | Set \(n=\lceil b/(32H)\rceil\) and use \(n\) batches of small sets for each of orders three and four. Replicate each of four fixed chains \(n\) times. The backward length gain grows by at least a factor of \(n\). | Section 3. The function `check_blocks` checks 56 and 95 positive digits. The function `check_scaled_chains` checks 195 orders with 14 local calculations. |
| \(5\le H\le199,\ 33\le b<382H\) | Join whole parameter intervals with the same weight bound, including order five and \(b\le H\). | Section 4. The command `python3 scripts/check_unified.py` passed 6,093 intervals with 7,591,545 pairs. Direct chains and one, two or four batches covered 7,579,431, 2,331, 629 and 9,154 respectively. |

**Assembly and scope.** This approach uses low orders from `Solution.lean`, the central region and long blocks from `CENTRAL.md` and local constructions from `CHAINS.md`. It avoids the special fifth-order proof, the linear bound using orthogonal marked points and the earlier relation-block budget. Earlier approaches remain for cross-checking. The command `lake build RestrictedSums.ChainWeights RestrictedSums.ChainDigits` passed. Running `#print axioms` on the four weight lemmas, `Plan.complete` and `boundary_digits` listed only `propext`, `Classical.choice` and `Quot.sound`. Lean still needed the outside-point local formula, multi-chain cross-term lower bound, actual schedules and prerequisites including the central region. The all-parameter results at this stage remained proposed proofs.

## 2026-12-13 · Lean proofs for outside points and multiple chains

| Result | Key idea | Lean reference |
|---|---|---|
| Equation (6) and a sharper cross-term bound | Use polynomials with natural coefficients. Changing a digit on one chain changes another chain's weight by the digit times a product coefficient excluding both chains. The same chain has zero change. Bound other factors by free ones and sum. | In `ChainProduct.lean`, `Slot.weight_add`, `Slot.weight_bounds` and `Slot.safe_of_decay` |
| From nominal schedules to actual weights | Start with all digits maximal and add back each difference between maximum and chosen digit. Coefficients stay nonnegative. The backward joining condition is independent of the actual weight function. | In `ChainReach.lean`, `program_control`, `program_value` and `Plan.reweight` |
| From product coefficients to integer sets | Apply `Fourfold.exists_separatedUnion` successively, retaining the fixed part. Independent realization of each chain's coefficients turns the greedy outcome into the exact restricted sum count. | In `ChainSets.lean`, `series_product` and `integer_set_of_plan` |
| Excluding unintended coincidences and double counting | Omitting an old outside point leaves too little absolute sum to cancel the new point. With outside choices fixed, distinct inside sums identify both subsets from the intersection element. Removing and restoring the common part gives a bijection with disjoint relations and their common parts. | In `ChainCollision.lean`, `Match.forced`, `Uniform.bijection` and `Uniform.insertion` |
| One step and iteration of (5) | Relations correspond to disjoint positive and negative subsets of the core. Uniform support makes the arbitrary common part contribute a binomial factor. Premultiplying by future free factors adds exactly one loss term per step. | In `ChainOuter.lean`, `Exterior.insertion`, and in `ChainConstruction.lean`, `Built.equation` |

**Combined result.** Given the chain constructions, schedules, ratios and quadratic budget, `integer_set_of_construction` gives an integer set containing the fixed part with the specified size and target count. The command `lake build RestrictedSums.ChainConstruction` passed. Running `#print axioms` on `Built.equation`, `Extreme.forced`, `Exterior.insertion`, `Slot.weight_bounds` and `integer_set_of_construction` listed only `propext`, `Classical.choice` and `Quot.sound`. The general derivations of (5) and (6) were formalized. Their conditions still needed proofs for actual digit tables and schedules across all parameters. Prerequisites including the central region and reserved small sets for low orders still needed integration.

## 2026-12-13 · Choosing actual alternating outside points

**Key idea.** Maintain the outside sign sum equal to the outside count modulo 2. Start at \(4C+1\) and alternate \(\pm(P+v)\) by parity. For a negative insertion exchange the two disjoint internal subsets, negating the sign sum and target while preserving support and representation count. For digit zero take \(v=C+1\). The absolute value bound forces an empty representation set, so one insertion proof covers all digits.

**Verification.** The command `lake build RestrictedSums.ChainAlternating` passed. The lemmas `Ready.free` and `Ready.skip` add free points. The lemma `Ready.step` turns internal representation counts and support sizes into an actual outside insertion and its loss, preserving the next-step invariant. This still assumes the internal digits are available and the schedule meets point and support constraints.

## 2026-12-13 · From digit tables to actual internal points

| Result | Key idea | Lean reference |
|---|---|---|
| Complete enumeration with correct multiplicities | Split on the first point being unused, on the left or on the right. Removing it is reversible and the cases are disjoint. On duplicate-free lists each returned support occurrence corresponds to one actual disjoint pair. | In `ChainWords.lean`, `widths_enumerate` and `widths_pattern` |
| Multiplication of representation counts across groups | Pass the terminal list as a parameter. If the encoding is injective over the sign and value ranges, each hit in the first group appends every result of the second, adding supports. | In `ChainEncoding.lean`, `scan_affine` and `packed_widths` |
| All boundary digits available on the 12-point core | Encode as \(1024+x\) and \(1024^2(1024+y)\). Bounding both length and total absolute value by 64 prevents carry ambiguity. Only empty support gives zero, proving all subset sums distinct. | `boundary_independent` and `Digit.available` |

The command `lake build RestrictedSums.ChainEncoding` passed, including `ChainWords`, `ChainDigits` and alternating outside insertions. The encoding result applies to any two groups satisfying the injectivity condition.

## 2026-12-13 · All fifth- and sixth-order digit combinations on a 20-point chain

**Key idea.** Induct on the list of supports at one order, adding the losses. Use supports \(8,7,6\) at order five and then \(7,6,5,4\) at order six. Twelve core points, one initial outside point and seven steps give exactly 20 points. Separated union retains any fixed part \(A\). With total size \(k\) the two sixth-order weights are exactly \(k-10,1\), so adjacent intervals join for \(k\le55\).

**New result.** For any integer set \(A\) with \(|A|+20\le k\le55\), every deficit from \(0\) to \(59(k-10)+44\) below the sixth-order free extension bound is realized by a \(k\)-element integer set containing \(A\). The stronger joint result keeps orders one through four lossless and allows independent choices of fifth-order loss \(0,\ldots,59\) and extra sixth-order loss \(0,\ldots,44\). At \(k=45\) this gives 0 through 2109.

**Verification.** The command `lake build RestrictedSums.ChainBoundary` passed. Running `#print axioms` on `Ready.step`, `widths_pattern`, `packed_widths`, `Digit.available`, `boundary_chain`, `boundary_extension`, `sixth_interval`, `boundary_45` and `integer_set_of_construction` listed only `propext`, `Classical.choice` and `Quot.sound`. These results are independent of Python searches.

## 2026-12-13 · Two sixth-order chains replace reserved small sets

**Key idea.** Start the chains at different orders. The first uses 17 points with supports \(4,3\) at each of orders three and four. The second uses 20 points with supports \(6\), \(7,6\) and \(7,6,5,4\) at orders four, five and six respectively. Cross terms begin at degree \(3+4=7\) and vanish at order six. The first chain preserves coefficients zero through two used by the second. Both use separated copies of the same 12-point core. Two opposite-sign records added to the five-point table bring the total to 27.

**Result.** For any fixed part and at least 37 free positions, `pair_extension` in `ChainPair.lean` realizes the following deficits with independently chosen digits.
\[
 D=d_3 V_3+d_4 V_4+d_5(k-10)+d_6,\qquad
 0\le(d_3,d_4,d_5,d_6)\le(10,17,31,44)
\]
The theorem `pair_interval` covers the whole integer interval by checking only three adjacent gaps and total capacity. The command `lake build RestrictedSums.ChainPair` passed and `#print axioms pair_interval` listed only `propext`, `Classical.choice` and `Quot.sound`.

## 2026-12-13 · Unconditional Lean proof of the sixth-order upper interval

**Key idea.** Use `sizes_insert_block` to calculate every required coefficient at each move directly. Check adjacent digit gaps, capacity and the last position's upper bound for the two chains. Induct on moves and then descend in block length. Size 45 requires just 22 moves and avoids small-set searches.

**Result.** In `RestrictedSums/ChainBands.lean` the theorem `short_band` proves every new band for \(41\le k\le45,\ m\le k-38\). The theorem `short_interval` gives \(U(k-37)<T\le U(m)\) with prescribed block \(I_m\) over the same range. Taking \(m=3\) gives the table, with the left endpoint excluded and the right included.

| Total points | \(U(k-37)\) | \(\binom{k}{6}\) |
|---|---:|---:|
| 41 | 4,430,343 | 4,496,388 |
| 42 | 5,024,341 | 5,245,786 |
| 43 | 5,618,488 | 6,096,454 |
| 44 | 6,212,640 | 7,059,052 |
| 45 | 6,806,792 | 8,145,060 |

**Verification and scope.** The command `lake build RestrictedSums.ChainBands` passed. Running `#print axioms` on `pair_extension`, `short_band`, `short_interval` and `upper_45` listed only `propext`, `Classical.choice` and `Quot.sound`. The theorem `upper_45` covers 1,338,268 targets by a different construction from the original Python boundary check. The next stage extends the 45-point range in this table.

## 2026-12-13 · Extending the 45-point sixth-order interval to 4,559,685 values

**Key idea.** Longer blocks reduce the jumps of the moving point. For \(8\le m\le14\) use a five-point core in the first chain, with supports \(4,3\) and digits 0–7 at both orders three and four. This cuts the first chain from 17 to 10 points, for a total of 30 with the original second chain. Sixth-order cross terms still vanish, giving digit bounds \(7,14,31,44\). Fix \(I_{15}\) and apply these 30 points directly. The weights \(6849,588,35,1\) give capacity 57,304, extending \(U(15)=3\,642\,680\) down to \(3\,585\,376\).

**Result.** In `ChainCompact.lean` the construction `compact_starter` and in `ChainPair.lean` the construction `large_starter` share `Starter` and `pair_interval`. In `ChainBands.lean` the theorem `extended_45` gives a 45-point integer set for \(0\le m\le15,\ 3\,585\,376\le T\le U(m)\) containing \(I_m\). The theorem `six_and_complement_45` proves that for every integer in \([3\,585\,376,8\,145\,060]\) a single set containing \(I_3\) satisfies \(|S_6|=|S_{39}|=T\).

**Verification and scope.** The command `lake build RestrictedSums.ChainBands` passed. Running `#print axioms` on `compact_starter`, `pair_extension`, `pair_interval`, `extended_45` and `six_and_complement_45` listed only `propext`, `Classical.choice` and `Quot.sound`. In `python3 scripts/check_chains_boundary.py` the function `paired_bands` uses actual subset sums to check digits, intervals and endpoints, totaling \(22+181=203\) moves at size 45. The earlier independent checks of two 20-point examples and 1,338,268 targets also passed. Lower targets still needed Lean coverage. The number of targets here does not measure overall progress on Problem 5.

## 2026-12-13 · An all-order overlap formula for alternating block extensions

**Key idea.** Record only a lower bound and a guaranteed left interval of sums. With \(a\) points below the block and offset \(s\), every sum of at least \(a+j\) terms is at least \(s+\binom j2\). With exactly \(a+j\) terms, \(j(m-j)+1\) consecutive values occur from that bound. Right insertions preserve this. Left insertions increase \(a\) and update \(s\). Apply the same invariant to the reflection \(x\mapsto m-1-x\) to obtain the right end. Intersecting the end intervals gives the exact A and B losses. Use coarse bounds and complementation outside the central range.

**Verification.** The command `lake build RestrictedSums.BlockOverlap` passed. In `BlockEdges.lean` the lemma `Edges.advance` and in `BlockOverlap.lean` the lemma `Edges.insertion` hold for every \(m\ge3\), both directions, every nonnegative displacement and every positive order. Reflection preserves the prescribed block at each step. Weighting losses, joining intervals and checking capacity for specific parameters remained.

## 2026-12-13 · Joining intervals at every order and the full sixth-order spectrum at size 45

**Key idea.** Sum the overlaps at each order weighted by the binomial coefficients of remaining free positions. A unit increase in displacement removes at most one weight from each positive term. Take the least displacement whose total loss fits the target. The remainder is strictly below the length available later. A tail need only guarantee uniform capacity for every fixed set. Thus `block_interval` in `BlockSchedule.lean` works at every order for any tail satisfying `Finish`.

**Joining at size 45.** For \(m\le14\) use two chains. For \(15\le m\le19\) alternate six insertions, leaving at least 20 positions. Fifth- and sixth-order digits then fill \(0,\ldots,2109\). For \(20\le m<45\) alternate just \(\min(10,45-m)\) insertions and fill the rest freely. The check `long_checked_45` passed these 30 bands. Descend in block length, complement and translate.

**Lean result.** In `SixthSpectrum.lean` the theorem `sixth_spectrum_45` proves that with any prescribed run of \(0\le m\le45\) consecutive integers at any origin, the simultaneous counts at orders six and 39 on the same 45-element set range exactly over \([235,U(m)]\). The theorem `full_45` retains \(I_3\) while giving the entire interval \([235,8\,145\,060]\) of 8,144,826 values. The command `lake build RestrictedSums.SixthSpectrum` passed. Running `#print axioms` on `Edges.advance`, `Edges.insertion`, `block_interval`, `SixthBands.spectrum`, `sixth_spectrum_45` and `full_45` listed only `propext`, `Classical.choice` and `Quot.sound`. This case uses no Python certificates.

## 2026-12-13 · Long-block spectra at every order

**Key idea.** Expand the zero-one jump coefficients once by Pascal's identity. The next B controls A termwise. Only the first and last B entries lie outside the support of the next A. Use the adjacent binomial ratio at the first entry and monotonicity on the left half of the binomial row at the last. At first index zero use the unit allowed in joining. Initial right insertion with zero displacement extends the block, making the peak exactly the difference between successive upper bounds.

**Verification.** The files `BlockJumps.lean` and `LongBlock.lean` first proved the full prescribed-block interval at every order for \(m\ge5,\ b\le2m-7\). The checks `#print axioms long_capacity` and `#print axioms long_spectrum` and a recheck of `full_45` gave only the three standard axioms. There was no computational cap on size or order.

**Strengthening.** In addition to the A peak reserve one A jump, covered by the following B. This leaves one extra adjacent weight at each end of the previous B. The results `long_capacity` and `long_spectrum` now cover \(m\ge5,\ b\le2m-5\) and \(m=4,\ b\le2\). The command `lake build RestrictedSums.SixthSpectrum` passed with this strengthening.

## 2026-12-13 · A five-point core for three-point blocks and complete spectra at three central excesses

**Key idea.** The translated five-point core is \(\{0,1,2,4,7\}\), retaining \(I_3\). Add a free point outside the core, then use supports \(4,3\) at each order from three through \(H\) for combined digits \(0,\ldots,7\). At \(a=H-j\) the weight is \(W_a=\binom{2a+b}a\). For \(1\le b\le6\) we have \(W_{a+1}\le8W_a\). Thus for a deficit below \(W_{a+1}\) take the quotient as the current digit and pass the remainder down. For \(b=1\) only support 4 remains at the final order, sufficient since \(W_1=3\). The new three-point band has width exactly \(W_{H-2}\).

**Verification.** In `CompactInterval.lean` the theorem `compact_band` proves every new three-point target for \(H\ge3,\ 1\le b\le6\). The file `CentralSpectrum.lean` first combines blocks of four or more points for \(b=1,2\) and then uses `central_of_previous` in `Central.lean` to obtain \(b=0\) from the preceding odd size. The theorem `central_spectrum` includes every starting point, block length and complementary order, while `central_unrestricted` gives the version without a prescribed block. The command `lake build RestrictedSums.CentralSpectrum RestrictedSums.SixthSpectrum` passed. Running `#print axioms` on `central_ratio`, `compact_fill`, `compact_band`, `long_spectrum`, `central_spectrum`, `central_unrestricted` and `full_45` gave only the three standard axioms.

## 2026-12-13 · Common long-block range \(m\ge4,\ b\le2m-5\)

**Key idea.** For the remaining \(m=4,b=3\) compare both ends together. Write \(C_j=\binom{2p}{p-j}\) with zero outside the range. We need only \(C_0+C_3\le C_1+C_2+1\). Check \(p\le2\) directly and otherwise put \(i=p-3\). Three applications of the adjacent binomial identity and clearing positive denominators leave \((4i^2+14i)C_2\ge0\) even after dropping the 1 on the right.

**Verification.** In `BlockJumps.lean` the lemmas `middle_four` and `four_edges` handle the exception, removing the special four-point restriction from `long_spectrum`. The theorems `central_spectrum` and `central_unrestricted` extend through \(b\le3\). Both build targets and `#print axioms` for these main results passed.

## 2026-12-13 · Extending the central excess to \(b=4\)

**Key idea.** For four-point blocks the A and B peaks are \(2W_a,W_a\) respectively. Only the B jump \(W_a-W_{a-1}\) needs attention, with \(W_{-1}=0\). With two positions left insert freely, then use `exists_insert_adjacent` for 0 or 1. This gives final-round interval length \(2+3W_0=5=W_1-W_0\). Each further round adds \(3W_a\). Induct using \(W_{a+2}+W_a\le5W_{a+1}\).

**Verification.** In `FourBlock.lean`, `four_band` supplies the missing band \(m=4,b=4\). Together with `compact_band` and `long_band`, the results in `CentralSpectrum.lean` named `central_spectrum` and `central_unrestricted` now cover \(b\le4\). The command `lake build RestrictedSums.CentralSpectrum RestrictedSums.SixthSpectrum` passed. Running `#print axioms` on both central theorems, `four_capacity`, `four_band` and `full_45` gave only the standard three axioms. The file `RestrictedSums.lean` imports both entry points and the original `Solution.lean` interface is unchanged.

## 2026-12-13 · A unit-loss tail for arbitrary sets

**Key idea.** With at least \(2h-1\) old points and \(j<h\), two distinct points remain outside the union of any two subsets of sizes \(j,j-1\). Add the larger to the left and the smaller to the right to increase the difference strictly. Thus taking the maximum \(h\)-term sum minus the minimum \(h-1\)-term sum as the new point gives no lower overlap and exactly one at order \(h\). Repetition fills any deficit in \(0,\ldots,r\) with the remaining \(r\) positions.

**Verification.** In `UnitTail.lean`, `unit_finish` holds for \(h\ge2,\ |A|\ge2h-1\) and preserves any fixed set \(A\). The command `lake build RestrictedSums.UnitTail` and the standard axiom check passed.

## 2026-12-13 · A two-level tail for a block

**Key idea.** Alternate until there are \(h-2\) outside points per side, with \(h\ge3\) and \(r\ge2\) points left. The first point can be free or \(D_{h-1}\), giving overlaps \(1,m-1\) at orders \(h-1,h\) respectively and no lower loss. The second choice contributes \(r-1+m-1=b+2\). Add another right point for an independent loss at order \(h\) ranging over \(0,\ldots,m-1\), then use 0 or 1 at each of the other \(r-2\) points. The two intervals of length \(m+r-2=b+2\) join exactly.

**Verification.** In `UnitTail.lean`, `right_tail` and `paired_tail`, together with `block_tail_interval` in `BlockSchedule.lean`, passed `lake build RestrictedSums.UnitTail RestrictedSums.FourBlock`. For every \(m\ge3\) they give deficits \(0,\ldots,2(b+2)-1\). Section 10 of `CENTRAL.md` was corrected to use the proper multiplier when clearing denominators in `middle_four`. The Lean expression was already correct.

## 2026-12-13 · Central excess through \(b=5\) and four-point blocks through \(b=6\)

**Key idea.** Use the two-level tail in the last round and start at \(L_0=2(b+2)\). For \(a\ge1\) the B jump is \(W_a-W_{a-1}\) and the A jump equals the B peak. We need only \(L_{a-1}\ge W_a-W_{a-1}\), followed by \(L_a=L_{a-1}+3W_a\). Check the first three jumps directly. For \(b=6\) we have \(L_2=16+24+135=175=W_3-W_2\). For \(a\ge2\) the bounds \(3W_a\le W_{a+1}\) and \(3W_{a+2}\le14W_{a+1}\) imply \(W_{a+2}+W_a\le5W_{a+1}\), continuing the induction.

**Verification.** In `FourBlock.lean`, `four_extend` and `four_jump` share the two-step calculation. The theorem `paired_four_band` covers every new four-point band for \(h\ge3,\ 4\le b\le6\). The file `CentralSpectrum.lean` now includes \(b=5\). The command `lake build RestrictedSums.CentralSpectrum` passed. Running `#print axioms` on `right_tail`, `paired_tail`, `paired_four_capacity`, `paired_four_band`, `central_spectrum` and `central_unrestricted` gave only the three standard axioms.

## 2026-12-13 · Long blocks through \(3m-7\) and central excess through \(b=6\)

**Key idea.** Let \(f=b-m+4\) count tail positions. Start with the two-level tail and retain \(2(f+1)\) beyond the A peak and jump throughout backward induction. Expand the B jump by Pascal's identity and reserve two further weights at the second interior coefficient. For \(p\ge1,\ N=f+2p-3,\ C_j=\binom N{p-j}\) it suffices that \(C_0\le(m-3)C_1+2C_2+2(f+1)\). Check \(p=1,2\) directly. Otherwise use \(f-2\le(m-4)p\) with just the exceptions \((m,f,p)=(5,6,3),(5,7,3),(5,7,4),(6,9,3)\).

**Verification.** In `WideBlock.lean`, `wide_spectrum` gives the complete spectrum for \(m\ge5,\ b\le3m-7\) with every origin and complementary order. Long blocks reuse `interval_from_bands` from `LongBlock.lean` and together with four-point blocks complete \(b=6\). The command `lake build RestrictedSums.CentralSpectrum` passed. Running `#print axioms` on `wide_jump`, `wide_capacity`, `wide_spectrum`, `long_spectrum` and both central theorems gave only the standard three axioms. Together with the original \(H\le4\) this covered every \(k\le16\) at this stage.

## 2026-12-13 · Separating the five-point core from a fixed set and checking new bands by bitsets

**Key idea.** Fix \(A\), use \(2h+e\) more points and write \(V_a=[z^a]F_A(1+z)^{2a+e}\). On an independent five-point core use supports \(4,3\) at each order from three onwards and take a separated union with \(A\). Fill each spare position after the last order by a unit tail. The last digit bounds are \(0,3,e+5\) for \(e=0,1,\ge2\) respectively and all other maxima are 7. For nonnegative \(A\) with \(|A|\le4,\ e\ge2,\ |A|+e\le10\) we have \(V_1\le e+6\) and for \(a\ge1\) we have \(V_{a+1}\le8V_a\). Use the second-order binomial bound first, then `previous_weight`. All digit sums form an interval.

**Verification.** In `CompactTail.lean`, `compact_extension` realizes these digit combinations for an arbitrary fixed set. The theorem `compact_interval` proves full coverage under the sufficient conditions, with only the three standard axioms. The file `CompactMasks.lean` uses three shifts and unions by \(1,2,4\) times the weight. The lemma `familyMask_sound` recovers an actual set from each bit. The kernel verified `four_checked` for the new four-point bands at \(5\le h\le10,\ b=7,8\). The command `lake build RestrictedSums.CompactMasks` passed.

## 2026-12-13 · Three- and four-point blocks through \(b=10\)

**Key idea.** Let \(W_a=\binom{2a+b}{a}\) with zero for negative indices. Three-point blocks have \(V_a=W_a\) and four-point blocks have \(V_a=W_a-W_{a-2}\). Thus the maximum deficit from order three through \(h\) telescopes to \(7(W_{h-3}+W_{h-4})+b-6\). For \(h\ge13,\ 7\le b\le10\) the adjacent ratio bounds \(35/8,43/10\) suffice to reach the required \(2W_{h-2}\).

**Finite part.** For \(5\le h\le12\) take eight fixed sets containing \(I_4\) with at most seven points each. Shift their attainable deficit bitsets by the actual initial loss and take the union. At \(b=10,h=7\) the original six sets left seven values. Adding \(I_4\cup\{-12,15\}\) and \(I_4\cup\{-12,-8,8\}\) filled them. In `CompactMasks.lean`, `four_checked` used `decide +kernel` for 32 cases. For \(b=7,8,9,10\) the new target counts were 22,241,650, 34,406,374, 52,224,588 and 77,908,062 respectively, totaling 186,780,674. Independent Python enumeration of subset sums at all orders for the small sets and recomputation of the shifted unions found no gaps. In `CompactBands.lean`, `extended_three_band` and `extended_four_band` combine the infinite recurrence with the finite part.

## 2026-12-13 · Complete central spectra through \(b=10\) and assembly of proved ranges

**Key idea.** For \(m=5,\ b=9,10\) put \(f=b-1\). The first seven rounds are independent of the order because an extra pair of outside points merely shifts all coefficients up one degree. In `WideBlock.lean`, `capacity_drop` cancels the pair exactly and `five_start_checked` checks 14 starting cases for \(f=8,9\) and \(0\le p\le6\). Thereafter \(p\ge7\) gives \(f-2\le p\), so the general ratio bound applies again.

**Verification.** In `CentralSpectrum.lean` the theorem `covered_spectrum` unifies low orders, the central region, long blocks and the sixth-order 45-point case. It allows any block origin and realizes complementary orders on the same set. The theorem `covered_unrestricted` gives integer existence and `covered_twenty` proves the sufficient conditions for every \(k\le20\). Both `central_spectrum` and `central_unrestricted` cover \(b\le10\). All 2,906 tasks in the default `lake build` passed. Running `#print axioms` on these entry points, both new band theorems, bitset soundness, the tail and main long-block theorems listed only axioms among `propext`, `Classical.choice` and `Quot.sound`.

**Work remaining at this stage.** Without a prescribed block the combined result still lacked \(H\ge5,\ b\ge11\) except \((k,H)=(45,6)\). The first gap was \(k=21,\ H=5\). Remaining tasks included short central blocks, chains and schedules at arbitrarily large excesses, and connecting finite checks to the general theorem. The estimated share of work completed on the full integer existence proof in Lean was 55%–65%. This was a subjective effort estimate. Counts of verified targets cannot measure the proportion covered in an infinite parameter space.

## 2026-12-13 · An eight-point core and symmetric interval sums

**Key idea.** Searching for eight points with distinct sums at each order yielded \(\{0,2,4,7,12,18,29,66\}\). Translation by 1024 makes all subset sums distinct. Add a free point, then use support 4 alone at order three for digits \(0,\ldots,6\). At each later order use supports 5 and 4 for digits \(0,\ldots,8\) and \(0,\ldots,6\) respectively. The fixed set \(A\) takes at most nine more points. Write \(e=b-|A|\ge4\) and \(V_a=[z^a]F_A(z)(1+z)^{2a+e}\). Another \(e-4\) unit losses at the final order give a last digit reaching \(e+10\ge V_1-1\). For \(b\le23\), `previous_weight` gives \(V_{a+1}\le15V_a\) for \(a\ge1\), allowing successive digit removal. The first three digits already give the interval from zero to \(6V_{h-3}+14V_{h-4}+14V_{h-5}\).

**Infinite extension.** At fixed excess, raising the order by one and adding two points transforms the coefficient sequence \(D\) relative to the target order into \(D'_j=D_{j-1}+2D_j+D_{j+1}\). For \(S_r=\sum_{j=-r}^rD_j\) we get \(S'_0=S_0+S_1\) and \(S'_r=S_{r-1}+2S_r+S_{r+1}\) for \(r\ge1\). Checking all symmetric interval sums for nonnegativity at one starting order guarantees nonnegative central coefficients at every later order.

**Verification.** The command `lake build RestrictedSums.Octet RestrictedSums.PascalWindow` passed. The kernel verified 14 local choices via `octet_checked`. The theorem `octet_interval` applies to arbitrary nonnegative fixed sets and \(h\ge5\) under the stated conditions. The lemma `window_stable` requires neither nonnegative individual entries nor symmetry of the sequence.

## 2026-12-13 · Symmetric interval sums at arbitrarily high orders and complete central spectra through \(b=23\)

**Key idea.** For \(3\le m\le8\) move the new point to the right of \(I_m\) outwards from \(m\). For every positive displacement the counts at each order are at least those of the first step \(F_{I_m\cup\{m+1\}}\). Subtract the largest one-step jump from the capacity of the first three digits of the eight-point core. The symmetric interval recurrence applies to this difference. For \(b=11,\ldots,14\), \(15,\ldots,18\) and \(19,\ldots,23\) start at orders \(5,6,7\) respectively. The files `OctetWindow.lean` and `OctetBand.lean` extend 78 starting cases to every higher order. The smallest margin is 4 at the center for \(m=4,b=14,h=5\).

**Small orders.** The file `OctetSeeds.lean` uses 38 fixed sets at order five for \(15\le b\le23\) and order six for \(19\le b\le23\). Group by block length and start from \(I_m\). Each upper bound must reach the preceding lower endpoint. Subtract the capacity of the first three core digits, continuing until \(U(m+1)\). The lemma `seedCover_sound` turns a successful check into existence. Through `seed_bands_checked` the kernel checked 84 cases, 532 joins and 2,326,316 new targets.

**Long blocks.** For \(m=9,\ b=21,22,23\) we have \(f=16,17,18\). In `WideBlock.lean` the lemma `checked_start` unifies the initial checks for five- and nine-point blocks. The check `nine_start_checked` needs only the 12 cases with \(0\le p\le3\). Thereafter \(f-2\le5p\) falls under `wide_jump`. For \(m\ge10\) we already have \(3m-7\ge23\).

**Verification.** Both `central_spectrum` and `central_unrestricted` cover every \(b\le23\). The theorem `covered_thirty_three` gives all \(k\le33\). All 2,916 tasks in `lake build` passed. Running `#print axioms` on the new constructions, finite checks and combined entry points gave only subsets of the three standard axioms. Python independently enumerated every subset and sign vector of the eight-point set and the sumsets at each order of the fixed sets. Independent convolution reproduced all 1,878 symmetric interval sums and 532 joins.

**Remaining range.** Apart from \((k,H)=(45,6)\), the result without a prescribed block still lacked \(H\ge5,\ b\ge24\). The first gap was \(k=34,\ h=5,29\). The central proposal still needed \(24\le b\le32\). Larger excesses needed a general construction and feasible schedules.

## 2026-12-13 · A common candidate construction for excesses 24–32

**Key idea.** Translate the eight-point set \(\{0,4,8,13,31,43,49,55\}\) by 1024. At order three support 4 gives \(0,\ldots,5\). Each later order combines supports 5 and 4 for \(0,\ldots,17\). Retain \(V_a\) and \(e=b-|A|\) with at most 13 fixed points. For \(a\ge2\) use \(b+5a+2\le18(a+1)\) and `previous_weight` to bound the adjacent ratio. The expected capacity reaches \(5V_{h-3}+17V_{h-4}+17V_{h-5}\).

**Last two digits.** We have \(V_1=b+2\) and \(V_2\le\binom{b+4}2\). Normally at the last order supports 5, 4 and 3 give \(0,\ldots,21\), and \(e-5\) unit positions suffice to reach all of \(0,\ldots,V_1-1\). For \(b=31,32\) the binomial upper bound minus one equals \(18V_1\) and \(18V_1+17\) respectively. For these extra cases use supports 5 and 4 at the penultimate order to obtain 15, then support 3 to obtain 3. The final order uses support 4 and \(e-4\) unit positions, still reaching \(e+1\).

**Joining intervals.** For \(3\le m\le11\) start each family at \(I_m\) and pass through fixed sets containing that block, ending at \(I_{m+1}\). Between successive sets check only that the previous upper bound minus the available deficit is at most the next upper bound. Express the difference of bounds and the correction as coefficient sequences. Check symmetric interval sums from order five and apply `window_stable`. Twelve-point blocks need only three starting rounds for \(b=30,31,32\). Thereafter \(f-2\le8p\). Longer blocks already have `wide_band`.

**Verification status.** The command `python3 scripts/check_octet.py` passed checks of 97 fixed sets, 873 transitions, 29,682 symmetric interval sums, the last two digits and twelve-point blocks. A temporary `lean --stdin` run with `decide +kernel` separately checked 14 `checkEntries` records for the new core and nine `startCheck` seeds for twelve-point blocks. The interval theorem, joining certificates and assembly still needed formalization. The central range of `covered_spectrum` remained \(b\le23\).

**Progress estimate at this stage.** The estimated work completed toward a Lean proof of integer existence for all parameters of Problem 5 was about **70%**, plausibly **65%–75%**. Lean had verified low orders, central excesses through \(b=23\), long blocks, general chain lemmas and conditional constructions. Most uncertainty concerned feasible multi-chain schedules for each parameter at \(b\ge33\). The central extension, soundness of finite checks and final assembly also remained. This estimate excluded the complexity question and measured effort, independently of parameter counts or chances of success.

## 2026-12-13 · Complete Lean proof for central excesses 24–32

**Key idea.** The file `BridgeDigits.lean` reduces the preceding core table to 10 records including the zero relation check. For support 5 only \(0,5,8,12\) are needed. Adding \(0,\ldots,5\) at support 4 gives \(0,\ldots,17\). Adding 0 or 4 at support 3 gives \(0,\ldots,21\). The file `BridgeInterval.lean` starts induction at the last two digits. If the remainder reaches \(18V_1\) take \(14+4=18\) at the penultimate order and support 4 with \(e-4\) units at the last. The bound \(V_2\le\binom{b+4}2\le18V_1+e+2\) ensures no gap to the next digit. Then `compact_ratio_bound` unifies the ratio estimates for both eight-point constructions.

**Finite checks and all higher orders.** In `SmallCheck.lean` the lemma `row_card` obtains counts by order from bitsets. At \(h=5\), `BridgeCheck.lean` evaluates generating polynomials in base \(2^{48}\). In `BridgeWindow.lean`, `read_coeff` and `pad_eq` prove that each relevant product coefficient is at most \(2^{42}\), so division by powers and taking remainders recover it exactly. Subtract and weight only after extracting coefficients. The kernel verified `path_checked` for 873 transitions among 97 fixed sets and 29,682 symmetric interval sums. The theorem `Bridge.band` extends from order five to every higher order for \(3\le m\le11\). For twelve-point blocks `twelve_start_checked` covers nine starting cases, followed by `wide_start_band`.

**Verification.** The results `covered_spectrum`, `covered_unrestricted`, `central_spectrum`, `central_unrestricted` and `covered_forty_two` are integrated. All 2,976 tasks in the default `lake build` passed. Fifteen `#print axioms` checks listed only subsets of `propext`, `Classical.choice` and `Quot.sound`. The command `python3 scripts/check_octet.py` independently checked by subset enumeration and binomial convolution. For \(k=43\) Lean separately confirmed that only \(h=5,38\) remained outside the combined result.

**Next objective at this stage.** Without a prescribed block, \(H\ge5,\ b\ge33\) remained except \((k,H)=(45,6)\). The approach in `UNIFIED.md` still needed to strengthen the long-block bound from \(3m-7\) to \(7m-19\) or provide an equivalent initial budget, prove multi-chain constructions, schedule existence in each range and soundness of finite checks, then eliminate the `Covered` hypothesis.

## 2026-12-13 · Initial budget at large excess and reduction of the original problem

**Key idea.** The file `InitialJump.lean` bounds a unit move by \(J=[z^{H-2}]\,(1+z)^q\sum_{i=0}^{m-3}z^i\), where \(q\) counts positions still available after the moving point. Transfer four free factors to the short polynomial and compare coefficientwise. For \(m\ge7\) we have \(J\le V_2\), and in general \(2J\le3V_2\). The lemma `split_debit` gives a deficit strictly below \(J\).

If the deficit still reaches \(V_2\) then \(m\le6\). Replace four free points by a separated \(I_4\). Since \(F_{I_4}+z^2=(1+z)^4\) this subtracts exactly \(V_2\). The new weight \(V'_2\) is at least the deducted \(V_4\), so \(V_2\le2V'_2\) suffices. In `InitialBudget.lean` the lemma `prepare_band` produces a nonnegative fixed set \(A\supseteq I_m\) with \(|A|\le\max(11,m+1)\) and remainder \(0\le D<V_2(A)\). The lemma `prepare_short` further gives the free-point budget used in (1) of `UNIFIED.md`.

**Remaining statement.** In `GapReduction.lean`, `unrestricted_of_gaps` proves that `RemainingGaps` implies integer existence for all parameters of Problem 5. At this stage `RemainingGaps` itself remained unproved. For \(H\ge5,\ b\ge33\) except the completed case \((H,b)=(6,33)\) each pair may choose its own \(11\le L\le b\). The condition `GapFilling` requires filling every \(D<V_2\) for any nonnegative fixed set of at most \(L\) points. The condition `LongerBands` needs only the new bands for \(L\le m,\ 3m\le b+6\). Together these form `GapPlan`.

**Two cutoffs.** The lemma `plan_of_third` uses \(L=\lfloor(b+9)/3\rfloor\) with no long-block task. The lemma `plan_of_seventh` uses \(L=\max(11,\lfloor(b+25)/7\rfloor)\) with required long blocks satisfying \(b+19\le7m\). Temporarily changing `available` in `scripts/check_chains.py` to \(b-L\) from the first choice, singleton trials with `cover` failed to find schedules for \((H,b)=(5,33),(9,300),(100,300)\). Reverting to the second choice succeeded for all three. This illustrates only the limits of the existing search.

**Verification.** All 2,982 tasks in the default `lake build` passed. Axiom checks on `start_bound`, four-point replacement, both initial budgets, both cutoff choices, `band_of_gap`, `interval_of_gaps` and `unrestricted_of_gaps` gave only the standard three axioms. A separate check from `import RestrictedSums` confirmed the unconditional integer spectrum for \(k\le42\).

## 2026-12-13 · A stronger tail for long blocks

**Key idea.** With \(a\) right outside points, maintain for \(0\le j\le a\) both \(T_j=\max S_j\) and \(M_j=\{v\ge0:T_j+v\in S_{j+1}\}\). We have \(I_m\subseteq M_j\subseteq A,\ |M_j|=m+a-j\). Negative insertions preserve them. For sufficiently large right point \(y\), splitting off two old points bounds old \(j+2\)-term sums by \(y+T_j\), so \(M_{j+1}'=M_j\). For a smaller first right point the excess already lies in the block. This lets `BlockSlice.lean` maintain the invariant during alternating insertions.

**Exact contributions.** With \(H-2\) outside points per side, switch to the right. Use the existing A step first, then \(y=T_{H-1}-\min S_{H-2}+\epsilon\). For \(\epsilon=0\) each point of \(M_{H-1}\) can enter the minimum sum. With one overlap at the previous order the contribution is exactly \(b+2\) per step. For \(\epsilon>0\) step two gives precisely \(0,\ldots,m-1\) and step three at \(\epsilon=1\) gives \(m-1\) or \(m\). Reserve a unit position to absorb the difference. The third choice may depend on the first two.

**Verification.** The command `lake build RestrictedSums.LongTail` passed. In `RightSteps.lean`, `RightState.advance` gives the one-step formula. In `LongTail.lean`, `long_tail` gives an interval starting at zero of length \((2m-6)(b+2)\) for \(H\ge4,\ m\ge3,\ f=b-m+4\ge2m-2\). This assumes the invariant preserved by the alternating construction and still needed connection to the earlier rounds.

## 2026-12-13 · All long blocks with \(b\le7m-19\) integrated

**Key idea.** The central region and earlier long-block result already covered \(b\le32\) and \(b\le3m-7\). This leaves \(m\ge8\). From the third backward round `LongStart.lean` sets the minimum B displacement to 1, removing both endpoint jumps. The two margins for the first three rounds expand directly into nonnegative polynomials. For later rounds `SeventhBlock.lean` expands the A jump twice and retains nine additional weights at the second interior position. Thus only \(C_0\le(2m-8)C_1+9C_2\) is needed. Even the fourth round for eight and nine points needs no enumeration. See Section 13 of `CENTRAL.md`.

**Reduction.** The theorem `covered_spectrum` includes every \(b\le7m-19\). In `GapReduction.lean`, `plan_of_seventh` eliminates the extra long-block assumption. The lemma `gaps_of_filling` reduces the remaining parameters to `GapFilling` with common choice \(L=\max(11,\lfloor(b+25)/7\rfloor)\). Without a prescribed block the first uncovered parameters at this stage were still \(k=43,\ H=5\).

**Verification.** All 2,992 tasks in the default `lake build` passed. Axiom checks for `SlicedState.advance`, `RightState.advance`, `long_tail`, `start_slack`, `third_round`, `double_jump`, `seventh_band`, `covered_spectrum`, `plan_of_seventh`, `gaps_of_filling` and `unrestricted_of_gaps` gave only the standard three axioms.

## 2026-12-13 · Lean proof at order five and its complement for all parameters

**Result.** The theorem `fifth_spectrum` proves the full prescribed-block spectrum for every \(k\ge5,\ 0\le m\le k\) and every block origin, realizing the same target on one set at orders five and \(k-5\). The theorem `fifth_unrestricted` gives every possible fifth-order count over the integers unconditionally. The theorem `covered_forty_five` extends coverage of all orders through \(k\le45\).

**Key idea.** Products of losses beginning in degree three start in degree six. Thus the fifth-order losses of separated batches of small sets add exactly. Put \(W=b+2,\ V=V_3,\ q=k-|A|,\ n=\lfloor q/32\rfloor,\ u=q-32n\). Each 14-point batch chooses a third-order digit \(0,\ldots,25\). For that digit, six sets of coordinates in one row advance the extra loss from a nonpositive value to at least \(29W\) with upward jumps at most \(7W\). Each 18-point batch supplies \(0,\ldots,7\) copies of \(W\) and \(0,\ldots,44\) units. Add the remaining \(u\) units. The bounds \(W\le44n+u+1,\ V\le36nW,\ V_2\le(25n+1)V\) join the successive levels.

**Certificates and verification.** The file `FifthRows.lean` reads 156 sets from `data/fifth_rows.txt`. The command `decide +kernel` checks 26 rows, each requiring only values at \(W=35\) and slopes. The file `FifthWeights.lean` proves the coefficient formula and row coverage. In `FifthFill.lean`, `Fifth.filling` proves `GapFilling 5` for every \(b\ge33\). Independent subset enumeration by `python3 scripts/check_fifth.py` passed. All 2,998 tasks in the default `lake build` passed. The result `Fifth.checked` uses only `propext`. The contributions, batch construction, two fifth-order spectrum theorems, common entry point and conditional reduction use only the standard three axioms.

**Remaining range.** The statement `RemainingGaps` now concerned \(H\ge6,\ b\ge33\), excluding \((H,b)=(6,33)\). Separate checks from `import RestrictedSums` verified existence for all \(k\le45\) and confirmed that at \(k=46\) only \(h=6,40\) remained outside `Covered`. From order six onwards the cross terms of cubic losses from different batches require attention.

## 2026-12-13 · Lean proof at order six and its complement for all parameters

**Result.** For every \(k\ge6\), `sixth_spectrum` proves the prescribed-block spectrum for every length and starting point. The result `sixth_unrestricted` gives the complete interval \([6(k-6)+1,\binom k6]\) without a prescribed block. Both `covered_spectrum` and `covered_unrestricted` dispense with the special 45-point case, and `covered_forty_six` covers all \(k\le46\).

**Key idea.** Reuse all 156 fifth-order sets. The only new cross term at order six is cubic times cubic. Write \(Q\) for the initial third-order weight. After a batch takes third-order digit \(d\) the next weight becomes exactly \(Q-d\). Choose the total digit first and allocate it in order, at most 25 per batch. In `SixthFill.lean` the function `cost` accumulates the actual cost. Increasing the total digit by one raises the cost by at most \(Q\). With this total fixed, adjust orders four through six along each row and join using 20-point chains and remaining units. This preserves the combined capacity of all batches.

**Verification.** The file `SixthRows.lean` checks linear corrections. In `SixthWeights.lean`, `triple_weight` and `contribution` give actual losses and weight changes. The file `SixthTail.lean` proves the exact interval for any number of 20-point chains. The theorem `Sixth.filling` proves sixth-order filling for every \(b\ge33\). All 3,006 tasks in the default `lake build` passed. Both `Fifth.checked` and `Sixth.checked` depend only on `propext`. Running `#print axioms` on the other key theorems gave only subsets of the standard three axioms. The command `python3 scripts/check_fifth.py` independently verified orders five and six by subset enumeration and `python3 scripts/check_octet.py` also passed.

**Remaining range.** In `GapReduction.lean`, `RemainingGaps` now leaves only \(H\ge7,\ b\ge33\) with no isolated exceptions. By `gaps_of_filling` the common choice \(L=\max(11,\lfloor(b+25)/7\rfloor)\) still works. Separate checks from `import RestrictedSums` verified the conclusions without prescribed blocks for all \(H\le6\) and all \(k\le46\), with only \(h=7,40\) outside `Covered` at \(k=47\). Order seven introduces cubic times quartic cross terms, so the sixth-order argument based on precalculating cost from the total cubic digit needs modification.

## 2026-12-13 · A binary counter with arbitrarily many bits

**Key idea.** The file `BinaryCounter.lean` works directly with integers. Double all old points and insert the triple \(M,4M,7M+1\) twice, choosing a sufficiently large \(M\) each time. A zero high part uses none of the triple. A high part of \(3M\) permits only the two differences \(3M,3M+1\). Two groups give multiplicities \(1,2,1\). Given the old consecutive representation counts \(0,1,\ldots,2^t\), even targets take just the middle term and odd targets sum two adjacent terms, giving \(0,1,\ldots,2^{t+1}\) and increasing support by four. Shorter old supports remain available.

**Verification.** The file `BinaryPacking.lean` combines the previous eight-point group with seven powers of three. Support 4 gives \(0,\ldots,6\), supports 5–12 give \(0,\ldots,8\) and every support 1–15 has a unique representation available. The theorem `Binary.supply` encodes this with the counter in an independent integer set of \(15+6t\) points. Activating \(j\le t\) bits adds \(4j\) to support and reaches \(2^j\). The command `lake build RestrictedSums.BinaryPacking` passed. This stage established digit supply, with general filling still to follow.

## 2026-12-13 · Common schedules for multiple chains and a static cross-term bound

**Key idea.** Each chain at each order has a full digit interval \(0,\ldots,d_s\). Set all digits to their maxima. By `Slot.weight_mono` this gives a lower weight bound for every history. When computing the weight at order \(s\) ignore the current chain entirely. With \(c\) chains deduct at most \((c-1)\sum_{j\ge3} d_j V_{s+j}\). The files `ChainFloor.lean` and `ChainRows.lean` combine this bound, capacity at each order and local single-chain constructions into an actual integer set using only natural-number arithmetic.

**Weight reduction.** From \(q\ge2cH\) we get \(2cV_{i+1}\le V_i\). For \(c\ge2,\ d_3\le6,\ d_j\le8\cdot2^{j-4}\ (j\ge4)\) the sum from order four onwards is at most \(16V_{s+4}\) and including order three at most \(10V_{s+3}\). Since \(60(c-1)\le(2c)^3\), the loss is at most \(V_s/6\). A single chain has no loss. Thus `ChainDiscount.lean` avoids computing a quadratic budget at each order for this construction.

**Verification.** The command `lake build RestrictedSums.BinaryRows` passed. The theorem `Binary.extension` realizes a binary chain with one step per order of support \(\min(s+1,4t+15)\), using \(\max(2H+2t,H+14+6t)\) positions per chain. It remained to derive the position and capacity conditions from the original parameters.

## 2026-12-13 · Free-point deletion and the spectrum for all \(H\ge45\)

**Key idea.** Put \(a=|A|,\ C_p(L)=[z^p]F_A(1+z)^L\). The file `FreeDeletion.lean` starts with two deletion inequalities at \(L=0\) and uses Pascal recursion to obtain
\[
 (p+1)C_{p+1}(L)+pC_p(L)\le L C_p(L)+a C_p(L+1).
\]
Take \(L=2p+b-a\). For \(2a\le b\) the upper bound on the adjacent weight ratio improves from \((b+5p+2)/(p+1)\) to \((b+4p+2)/(p+1)\). Keeping the exact denominator at order three saves another half unit.

**Parameters.** The files `BinaryCapacity.lean` and `BinaryFill.lean` take \(c=\lceil3b/(10H)\rceil\) and \(t=\min(\lfloor(H+3)/6\rfloor,\lfloor b/4\rfloor)\). Induction starting at the eighth power ensures \(2^t\ge\min(b+1,4H+1)\). One chain allows 6 at order three, 8 at orders four through eleven and \(2^{\min(t,\lfloor s/4\rfloor)}\) thereafter. Both capacity and total point constraints hold, so `Binary.filling` applies to every \(H\ge45,\ b\ge33\).

**Verification.** The theorems `high_spectrum` and `high_unrestricted` prove the complete prescribed-block and integer spectra for every \(45\le h\le k-45\). All 3,024 tasks in the default `lake build` passed. Twenty axiom checks listed only subsets of `propext`, `Classical.choice` and `Quot.sound`. A separate check from `import RestrictedSums` confirmed the result without a prescribed block and the first gap \(k=47,\ h=7,40\). At this stage `RemainingGaps` narrowed to \(7\le H\le44,\ b\ge33\).

## 2026-12-13 · Two eight-point groups lower the full-spectrum threshold to \(H=17\)

**Key idea.** Both coordinate lists start with \(0,2,4,7,12,18,29\) and end with 66 and 51 respectively. Use \(c=\lceil 2b/(7H-11)\rceil\) chains. Digit maxima are 6 at order three, 8 at orders four through seven and then 12. For \(17\le H\le21\) use supports \(13,12\) from order twelve and append 11 at the last order, giving maxima 48 and 90 respectively. For \(22\le H\le44\) use supports \(11,10\) from order ten and append 9 at the last order, giving maxima 100 and 180. Thus each chain needs only \(2H+5\) or \(2H+7\) points respectively. At the boundary \(H=17,b=55\) two chains use exactly the \(34+55-11=78\) available positions.

**Verification.** The kernel checks signed sums in each group and coverage by digit addition in `TwinDigits.lean`. The file `TwinRows.lean` and the binary chains share `Binary.Template.extension`. In `TwinFill.lean`, `Twin.filling` proves filling for \(17\le H\le44,\ b\ge33\). The theorems `high_filling`, `high_spectrum` and `high_unrestricted` now cover all \(H\ge17\). All 3,030 tasks in the default `lake build` passed. Only \(7\le H\le16,\ b\ge33\) remained at this stage.

## 2026-12-13 · First reduction to finitely many parameter pairs

**Key idea.** For \(7\le H\le16\) use the original eight-point group and the four-point group \(0,1,2,4\). Put \(R=\max(28,3H+6)\) and \(c=\lceil b/R\rceil\). For \(c\ge12\) we have \(1000(c-1)\le(2c)^3\), so actual weights are at least \(99/100\) of nominal weights. Once support reaches \(\min(H-1,8)\) use two digits per order and three or four at the last order. Order seven needs \(2H+9\) points per chain and the others need \(2H+7\). At \(c=12\), `SparseDigits.lean` checks digits and capacity for all 95 order positions. The file `SparseFill.lean` uses `grow` to extend the linear inequalities to every \(c\ge12\).

**Verification.** The theorem `Sparse.filling` fills \(b>11R\), in particular giving the prescribed-block spectrum for all \(k\ge627\). In `FiniteReduction.lean`, `integer_iff_finite` makes the original integer existence problem equivalent to realizing the whole interval at each remaining pair. This asks directly about the original counts without requiring `GapFilling` for arbitrary auxiliary sets. The theorem `remaining_count` verifies 4,146 pairs in \(7\le H\le16,\ 33\le b\le11R\). All 3,038 tasks in the default `lake build` passed. Axiom checks for `Sparse.filling`, `large_unrestricted` and the equivalence and count theorems listed only the three standard axioms. The next stage uses actual budgets for fewer chains in the same construction.

## 2026-12-13 · From 4,146 pairs to 372

**Key idea.** The file `SparseCheck.lean` takes the largest chain count that fits, \(c=\lfloor(2H+b-L)/\mathrm{need}(H)\rfloor\) with \(L=\max(11,\lfloor(b+25)/7\rfloor)\). A single chain incurs no deduction. For multiple chains put \(n=\lfloor(2c)^3/(10(c-1))\rfloor\) and take \((n-1)/n\) as a lower bound on the ratio of actual to nominal weight. Check the recurrence with denominators cleared using the digit capacity at each order. The theorem `Sparse.trial_filling` converts a successful check into `GapFilling`.

**Result.** The theorem `Sparse.checked_reports` verifies remaining counts of 128, 54, 32, 28, 27, 27, 24, 20, 17 and 15 respectively for \(H=7,\ldots,16\). The theorem `remaining_iff` identifies these parameters with the complement of `Covered` without a prescribed block. The theorem `remaining_count` counts 372 pairs with smallest and largest \((k,H)\) given by \((47,7),(269,7)\). Thus `large_spectrum` and `large_unrestricted` cover all \(k\ge270\). The theorem `integer_iff_finite` remains a two-way reduction of the original integer problem, requiring the entire target interval for each pair.

**Verification.** All 3,040 tasks in the default `lake build` passed. Twenty-five axiom checks listed only subsets of the standard three. In particular `Sparse.checked_reports` has no axiom dependencies. The command `python3 scripts/check_remaining.py` independently enumerated signed sums on small sets, recomputed these ranges and ran the earlier candidate criterion on the 372 pairs. Direct chains passed 111 pairs and reserving one, two or four batches of small sets passed 147, 84 and 30 respectively. These four counts were computer-assisted evidence at this stage. The pairs still needed Lean proofs.

## 2026-12-13 · Independent third- and fourth-order digits and short chains starting at order five

**Key idea.** Assign the first four orders and subsequent orders to different sets. Search for eleven-point sets \(G\) satisfying exactly
\[
 (1+z)^{11}-F_G(z)=u z^3(1+z)^5+v z^4(1+z)^3.
\]
The file `data/mixed_grid.txt` gives all 196 pairs \(0\le u,v\le13\). Each eleven-point batch can adjust both digits independently with no extra higher-order correction. A second construction combines the eight-point group with the five-point group \(0,1,2,4,7\). Starting at order five use supports \(8,7\) for 0–48 at each order and append \(6,5\) for 0–72 at the final order, using just \(2H+8\) points.

**Verification.** In `MixedGrid.lean`, `grid_checked` checks the full polynomial at orders 0–11 for each set and `starter` gives `Starter 11 13`. In `MixedTail.lean`, `digits_checked`, `tail_start` and `tail_next` check the tail. Both modules built separately. The command `python3 scripts/check_mixed.py` verified the results independently by subset enumeration. Ten batch combinations passed the budgets for all 372 pairs. Formalizing the mixed schedule in Lean remained for the next stage.

## 2026-12-13 · Lean proof of integer existence and the prescribed-block spectrum for all parameters

**Result.** In `ProblemFive.lean` the theorem `full_spectrum` proves the entire integer interval \([h(k-h)+1,\binom kh]\) for every \(0\le h\le k\). The theorem `full_block_spectrum` allows a prescribed block of any origin and length \(0\le m\le k\) with upper bound `blockCap`. The same set realizes the target at both orders \(h\) and \(k-h\). The results `Chain.remaining_gaps`, `Chain.finite_problem` and `integer_problem` hold unconditionally. The earlier `Covered` still serves in the first classification. All 372 pairs in its complement are covered.

**Key idea.** The file `ChainRows.lean` allows different chains at each order and leaves unused chains unchanged. Take \(u\) eleven-point groups and \(v\) chains starting at order five. The total digit bounds are \(D_3=D_4=13u\), \(D_5=\cdots=D_{H-1}=48v\) and \(D_H=72v\). Including the current chain gives a uniform deduction bound \(\sum_jD_j V_{s+j}\). Set \(r=H-3,\ w=2r+b-L\), so \(wV_{i+1}\le rV_i\) holds for \(i\ge3\). Work backwards from higher orders using \(E_j=10^4D_j+\lfloor rE_{j+1}/w\rfloor+1\) with \(E_{H+1}=D_0=D_1=D_2=0\). The file `MixedBudget.lean` proves the actual weight is at least \((1-E_0/10^4)V_s\). It suffices to check capacity at each order and the total point count.

**Verification.** In `MixedCheck.lean` the kernel checks that ten choices of \((u,v)\) cover all 372 pairs. The file `MixedRows.lean` proves that the schedules can use the actual integer sets above. In `MixedFill.lean` the theorem `filling` gives `GapFilling`. All 3,054 tasks in the default `lake build` passed. The result `Mixed.checked` has no axiom dependencies, `Mixed.grid_checked` uses only `propext`, and other key theorems use only subsets of `propext`, `Classical.choice` and `Quot.sound`. This stage proves the integer problem. Group transfer is recorded separately.

## 2026-12-13 · Groups of unbounded exponent and nontrivial ordered groups

**Key idea.** Given an integer witness \(A\) take the maximum absolute difference on \(A\cup S_h(A)\) and denote it by \(M\). Unbounded exponent gives \(g\) with \(M!g\ne0\). If \(xg=yg,\ x\ne y\), the positive integer \(|x-y|\le M\) divides \(M!\), a contradiction. Thus the homomorphism \(x\mapsto xg\) preserves both the set size and restricted sum count. Nontrivial ordered abelian groups are torsion-free and satisfy this condition automatically.

**Verification.** The file `GroupTransfer.lean` defines `groupSums` and `UnboundedExponent`. The theorem `transfer` preserves restricted sum counts of integer sets. The theorems `problem_five` and `ordered_problem_five` give existence throughout the stated interval, including the more general \(0\le h\le k\). Groups with torsion may also admit smaller values. All 3,056 tasks in the default `lake build` passed and four axiom checks used only the standard three. The tool `leanchecker` replayed 14 key modules individually, including six `Mixed` modules, both all-parameter theorems and group transfer. This replay used the same kernel.

## 2026-12-13 · Decision problem and final statement checks

**Key idea.** Every admissible input has a witness. The theorem `Decision.no_promise_reduction` shows that any map from a problem with a negative instance that always outputs admissible instances must fail to preserve answers. For the ordinary language rejecting invalid inputs, checking the stated range suffices. Put \(H=\min(h,k-h)\). Pascal recursion or the adjacent binomial relation gives \(\binom{k}{H}\ge2^H\). When \(H>\lfloor\log_2 t\rfloor\) the upper bound holds automatically. Otherwise compare \(H!t\) with \(k(k-1)\cdots(k-H+1)\). The number of multiplications grows only linearly in the target bit length.

**Verification.** The theorem `Decision.accepts_iff` proves the decision procedure correct. All 3,058 tasks in the default `lake build` passed. The command `lake env lean scripts/check_problem_five.lean` checked the expanded statements for the integer spectrum, prescribed blocks and both group classes directly. Nine axiom checks listed only `propext`, `Classical.choice` and `Quot.sound`. The decision procedure was compared at seven boundary values per pair for \(0\le k\le100,\ 0\le h\le k+2\), totaling 37,471 checks. Further checks covered the upper bound and one above it at \(k=269,h=7\) and the case \(h=10^{100},k=2h,t=h^2+1\). The tool `leanchecker` successfully replayed 15 key modules individually. The scripts `scripts/check_mixed.py`, `check_remaining.py` and `check_fifth.py` all passed.

**Scope.** Section 7 of `UNIFIED.md` gives the bit-complexity argument placing the ordinary binary language in P. Lean verifies logical correctness of the algorithm. A Turing machine running-time model remains outside this formalization. The language is NP-complete exactly when P = NP. The promised version has no admissible negative instances. We make no claim about outputting all witnesses in polynomial time in the input length. Independent peer review remains pending.

## 2026-12-13 · A necessary and sufficient condition for ordered groups

**Key idea.** The original question requires \(3\le h\le k\). An ordered abelian group with the desired set contains at least two distinct elements. Apply `ordered_problem_five` for the converse. Thus `ordered_problem_five_iff` proves for every admissible triple that existence is equivalent to the group being nontrivial, covering definitions that allow the trivial group.

**Verification.** All 3,058 tasks in the default `lake build` and the script `scripts/check_problem_five.lean` passed. The final ten axiom checks used only the three standard axioms. After changes to `GroupTransfer` and `Decision` both passed individual replay by `leanchecker` again.

## 2026-12-13 · First English manuscript for all parameters

**Result.** The files `paper/main.typ` and `paper/main.pdf` form the working draft of *The Complete Spectrum of Restricted Sumset Sizes*. An example of thirteen integers with exactly one thousand five-term sums introduces the prescribed-block theorem and longest-run corollary. Section 2.4 partitions the parameters, Section 11 assembles the proof and discusses the two group classes and decision problem, and Section 12 lists Lean theorems and reproduction commands. The earlier `preprint/main.pdf` was retained at this stage.

**Key idea.** After complementation put \(b=k-2h\). Fix \(k\) and shorten the prescribed block one point at a time, filling only new sizes between adjacent upper bounds. For \(b\le32\) use endpoint overlaps and symmetric windows. For \(b\ge33\) with \(7m\ge b+19\) alternate insertions at both ends. Otherwise move one point to bring the deficit below \(V_2\) and fill it digit by digit in order. Losses within one chain are linear in the digits. A uniform lower bound controls interactions across chains. Finite checks cover entire target intervals.

**Verification.** The command `typst compile paper/main.typ`, all 3,058 tasks in `lake build` and the script `lake env lean scripts/check_problem_five.lean` passed. The scripts `scripts/check_fifth.py`, `scripts/check_mixed.py` and `scripts/check_octet.py` checked 156 sets, 196 sets with 372 parameter pairs, and 873 transitions with 29,682 window sums respectively. Subset enumeration also reproduced 32 central bitsets, 78 starting windows and 84 starting families. The review covered Problems 1, 3 and 5 and Theorems 3 and 6 of Nathanson's arXiv:2411.02365v5, Section 5.3 of Rajagopal's arXiv:2510.23022v3 and Theorem 1.1 and related lemmas of the Knowledge Sense preprint at `b95a52a`. Independent review remains pending. No priority claim was made.

## 2026-12-13 · Short fourth-order proof reusing higher-order tables

**Key idea.** Section 10 places order four in the common construction. Products of two losses start in degree six, so each group contributes exactly \(x(b+2)+y\) at order four. Put \(q=k-m-1\). After removing the central and long-block cases, \(q\ge10\) and \(q\ge2m+1\). For \(q\ge20\) write \(q=14n+u,\ 6\le u\le19\) and reuse the fourteen-point table from orders five and six. Remaining unit steps bridge the largest gap of seven in each row. For \(11\le q\le19\) reuse the eleven-point table. Only for \(q=10,m=4,b=7\) use a five-point core chain for \(0\le x,y\le7\), adding six ten-point sets with \(y=8\).

**Verification and scope.** The command `python3 scripts/check_paper.py` recomputed the opening example, signed representation tables and six ten-point sets, combining them with each of two moving-point positions and enumerating actual four-term sums. It also checked position and capacity inequalities for \(10\le q<2000\). The new manuscript proves low orders independently of the earlier manuscript. At this stage the short fourth-order proof still awaited formalization and Lean's `Chain.low_interval` still invoked the original `Fourfold.block_spectrum_four`. The bit complexity and ordered-group lower bound were also paper arguments only.

## 2026-12-13 · Integrating the short fourth-order proof

**Result.** In `FourthFill.lean`, `Fourth.band` replaces the part of the old fourth-order proof away from the middle. The file `CentralSpectrum.lean` shares the central recurrence and long-block lemmas across all orders from four onwards. The full theorems are independent of the specialized certificates in `Fourfold.Spectrum` and `SmallSets`.

**Key idea.** The lemma `move_first` separates the remainder bound at the first crossing from the four-point reserve for higher orders. Fourth-order convolution reads only the cubic loss and quartic correction. The lemma `Fifth.choose_row` handles both the first correction coordinate and the fifth-order weighted value. Adjacent integer intervals may differ by one, so six final unit steps bridge a gap of seven. With only ten positions left, `ten_checked` uses five deletions from the eleven-point table and one additional set to fill the six gaps \(9x+8\).

**Verification.** All 2,851 tasks in `lake build RestrictedSums.ProblemFive RestrictedSums.Decision RestrictedSums.GroupTransfer` passed, including the capacity proof in `Fourth.fill` for every number of free points. The general separated-union and bit-counting tools were still imported from the old directory at this stage.

## 2026-12-13 · Common entry point for the full spectrum and smaller certificates

**Result.** The current manuscript is `paper/main.typ`. The low-order manuscript, specialized fourth-order constructions, four small witness tables and their check scripts were removed. The statements `RestrictedSums.block_spectrum` and `RestrictedSums.spectrum` now require only that the order be at most the set size. The old manuscript and certificates are recoverable at `9b5a548` in the local research archive, and the manuscript is published as a [release asset](https://github.com/oluceps/restricted-sumset-spectrum/releases/download/manuscript-2026-12-09/restricted-sumsets-at-most-four-summands-2026-12-09.pdf). The file `data/fourth_deficits.txt` remains for searches and the early fifth-order approach. Lean reads only `fifth_rows.txt` and `mixed_grid.txt`.

**Key idea.** Move general separated-union and bit-counting tools into `RestrictedSums`. Orders four through six share `Attains`. Compute the eleven-point sets only through order five and recover the rest by complementation. The lemma `all_range_step` splits the full eleven- and fourteen-point table checks into rowwise kernel equality proofs while retaining the whole-table statements. The comparator block theorem drops the complementary count from `full_block_spectrum`. Complementation recovers it in the reverse direction.

**Verification.** After refactoring all 2,855 tasks in `lake build` and the script `lake env lean scripts/check_problem_five.lean` passed. Fourteen axiom checks used only subsets of the standard three. The two `sorry` placeholders in `Challenge.lean` serve only to state the independent challenge. The proof library and `Solution.lean` contain no placeholders. All four manuscript checks and `check_threefold.py` passed. The command `typst compile paper/main.typ` produced a 23-page PDF with Section 12 aligned to the new fourth-order proof. External kernel replay is recorded separately.

## 2026-12-13 · Checks after cleanup and fourth-order boundary tests

**Result.** The recursive local imports of `RestrictedSums.ProblemFive` fell from 178 modules and 149,848 lines to 90 modules and 13,482 lines. After removing the old modules' compilation caches, the default build and axiom checks passed again. The tool `leanchecker` replayed `BitSums`, `SeparatedUnion`, `SmallCheck`, `InitialBudget`, `FifthWeights`, `FifthFill`, `FourthFill`, `CentralSpectrum`, `ProblemFive`, `GroupTransfer`, `Decision` and `Solution` individually.

**Key idea.** The script `scripts/check_paper.py` enumerates subsets to get third- and fourth-order losses \(D_3,D_4\) for each table entry of width \(p\) and takes the cost directly as \(D_4+(k-p)D_3\). Initialize a bitset with the interval allowed by remaining unit steps. Shift and union group by group, checking every loss below the moving-point jump bound. This checks construction boundaries independently of Lean's row selection algorithm.

**Verification.** For \(11\le q\le48\) all 451 bands retained by `Fourth.band` passed, including the table switch at \(q=19,20\) and new batches at \(q=34,48\). Order four uses only `wide_band_or_nine`, so \(m=12,\ b=30,31,32\) falls within both the independent checks and the long-block theorem. The script `check_fivefold.py` still verifies the 483 historical sets and early fifth-order argument. The theorem `Fourth.fill` proves coverage for arbitrary \(q\).

## 2026-12-13 · Three kernels replay the integer spectra for all parameters

**Result.** The command `SKIP_MATHLIB_CACHE=1 scripts/verify-comparator.sh` succeeded with existing local dependencies and Bubblewrap isolation. The comparator matched `Challenge.lean` and `Solution.lean` on `RestrictedSums.block_spectrum`, `RestrictedSums.spectrum` and permitted axioms. In `--verified` mode con-ron accepted 13,862 declarations. NanoDa and Lean's default kernel accepted the same export. The comparator exited with code 0.

**Key idea.** The first whole-table replay received a termination signal in con-ron and NanoDa also failed to finish. Share one row of bitmasks from order zero through five per eleven-point set and split the three table checks by row. Use `--jobs=1` in con-ron to limit concurrent replay. On NixOS add the actual Git path to `PATH` so Git is visible in isolation. Retain the original axiom list, kernel checks and isolation settings.

**Scope.** The comparator checks the two integer spectrum statements. The script `scripts/check_problem_five.lean` separately checks group existence, correctness of the decision procedure and numerical boundary cases. After cache cleanup all 95 local source modules matched their compiled counterparts individually, including the independent `Challenge`. No human peer review or remote registration took place.

## 2026-12-13 · Five independently stated targets for Problem 5

**Result.** The comparator now checks `block_spectrum`, `spectrum`, `problem_five`, `ordered_problem_five_iff` and `Decision.accepts_iff` in `RestrictedSums`. These cover the two integer spectra, group existence, the trivial ordered group exception and correctness of the range test on natural numbers. The bit complexity bound remains a paper result.

**Key idea.** State the group hypotheses, restricted sums and Boolean test in `Challenge.lean` using only Mathlib. Keep `definition_names` empty so the comparator checks the full definitions. Close the group section before introducing `Decision.Attainable` to match the universe parameters of the proof module. Import `RestrictedSums.Decision` publicly from `Solution.lean` to expose the proofs. In the separate check script, a meta import makes the range test available to `#guard` under the module system.

**Verification.** `lake build` passed all 2,855 jobs. The 14 axiom reports used only the three permitted axioms or subsets of them. The sandboxed `SKIP_MATHLIB_CACHE=1 scripts/verify-comparator.sh` passed on Lean 4.36.0 with the default kernel, NanoDa and con-ron. A separate replay used the con-ron binary from Lean 4.37.0-rc2 selected by `PalomarSubmission` at `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`. After checking the release archive and binary digests, we ran `--jobs=2 --verified` on the same solution export (SHA-256 `5d702861c43d6030e150a341a33a7b2cebbc5b1277956ae8eb1a658c4cf0ff19`). This checker accepted 14,016 declarations. All four manuscript checks passed.

**Submission scope.** The local Palomar checks passed for all 96 Lean sources, the comparator configuration and the metadata. The metadata lists the accompanying paper under `formalizes` and the extension of the Knowledge Sense spectrum under `adapts`. The earlier Lean implementation is credited separately. A public commit, the full hosted preflight, rendering and editorial review remain pending.

## 2026-12-13 · Arkheion preprint layout

**Key idea.** Wrap Arkheion 0.1.3 in `paper/style.typ` so the twelve sections keep their shared theorem numbering and proof environments. The title page follows the earlier preprint with ORCID, contact details, keywords and MSC codes.

**Verification.** `typst compile paper/main.typ` produced a 24-page PDF identical to the layout preview. The references start on page 24. `qpdf --check` passed.

## 2026-12-13 · Pinned build environment

**Key idea.** Pin Nixpkgs and the devenv modules, read the Lean version from `lean-toolchain` and keep Elan, Lake and Mathlib caches under `.lake`. Both the build environment and comparator select Mathlib downloads from the Lean imports. Typst uses embedded fonts and a hash-checked copy of Arkheion.

**Verification.** On x86-64 Linux, `np5-cache` fetched 1,325 files. A second run in `devenv shell --clean` reused them all. `np5-check` passed 2,855 Lake jobs, 14 axiom reports and the four Python checks with the existing Lean toolchain and build artifacts. Both shell runs produced the same PDF. Its bytes changed from the earlier system-font build, but all 24 pages rendered identically in MuPDF. The separate comparator replay was not repeated.

## 2026-12-13 · Hosted Palomar preflight passed

**Key idea.** The pinned pipeline accepts only 40-character commit IDs. Preserve the SHA-256 repository under `oluceps/restricted-sumset-spectrum-sha256` and publish the SHA-1 conversion under the original name. All 160 tracked files matched in content and mode.

**Verification.** [Run 49128990646](https://github.com/oluceps/restricted-sumset-spectrum/actions/runs/49128990646) checked `903e8691d2be18b9ddd2d88a640cc2e9cf22176a` in full mode. The mechanical report returned `pass` with no errors or warnings. Registry submission and editorial review remain separate steps.

## 2026-12-14 · Exact spectrum in ordered groups and cost of the decision procedure

**Result.** `ordered_spectrum` proves that for \(h\le k\) the sizes in every nontrivial linearly ordered abelian group are exactly the integers from \(h(k-h)+1\) to \(\binom kh\). It is the sixth comparator target. `Decision.accepts_bits` bounds the bit length of every product in the decision procedure by \(O(n^2)\). `Decision.acceptsCosted_snd_le` runs an instrumented copy that returns the same answers and bounds its schoolbook bit cost by \(20(N+1)^4\) for \(N\) input bits. `Decision.promise_linear_time` gives a machine in Mathlib's TM2 model that pops its input without inspecting it and answers yes in \(n+1\) steps. Constant time is impossible in that model, since every stack except the output stack must be empty when the machine halts. A Turing machine bound for the language rejecting invalid inputs remains a paper result. The earlier manuscript cited as revision `9b5a548` is published as the release asset [`manuscript-2026-12-09`](https://github.com/oluceps/restricted-sumset-spectrum/releases/download/manuscript-2026-12-09/restricted-sumsets-at-most-four-summands-2026-12-09.pdf) with SHA-256 `04469ab891f00f0bf8465e4e4842694faf16c22d19f15c7c1a9f032abf657a16`.

**Key idea.** Add a new largest point \(t\) to a set whose largest \(h\)-fold sum is \(s=\sigma(U)\). The sums \(t+s-x\) for \(x\in U\) are \(h\) new sums above \(s\). Induction gives the lower bound \(h(k-h)+1\) in any linearly ordered abelian group, and the integer lower bound becomes a corollary. In the decision procedure the falling-factorial comparison runs only when \(\min(h,k-h)\le\log_2t\), so at most \(n\) factors occur and every partial product has at most \(n^2+1\) bits.

**Verification.** `lake build` passed 2,939 jobs without warnings. All new declarations use only propositional extensionality, classical choice and soundness of quotients. The local comparator accepted the six targets with con-ron in verified mode (14,029 declarations), NanoDa and the Lean kernel. All 15 Python checks passed. The hosted preflight was not rerun at this stage.
