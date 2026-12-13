# Combining chains of outside points to complete the finite range of the restricted sumset spectrum

2026-12-13. This note preserves a proposed computer-assisted proof using signed corrections. Lean has verified the general spectrum theorem by the simpler route in Sections 1 and 5–7 of `UNIFIED.md`. The checker for the earlier finite part, `scripts/check_chains.py`, uses only the Python standard library. Section 6 lists commands and prerequisites.

**Shorter combined approach.** Using the local lemmas in Sections 1–5 here, `UNIFIED.md` gives a common construction for all \(h\ge5,\ b\ge33\). Section 6 retains a separate check over a larger range.

**Proposed theorem.** Let \(0\le h_{\rm orig},m\le k\) and \(I_m=\{0,\ldots,m-1\}\). Write \(S_j(A)\) for the sums from \(A\) using \(j\) distinct elements and put \(F_A(z)=\sum_j|S_j(A)|z^j\). Then
\[
 \{ |S_{h_{\rm orig}}(A)|: I_m\subseteq A\subset\mathbb Z,\ |A|=k\}
 =
 [h_{\rm orig}(k-h_{\rm orig})+1,\ [z^{h_{\rm orig}}]F_{I_m}(z)(1+z)^{k-m}]
 \cap\mathbb Z .
\]
Taking \(m=0\) gives the complete integer interval. The final section discusses transfer to the groups in Nathanson's Problem 5 and the decision question.

**Key idea.** Assign each group of free points a sequence of independently selectable counts of coincidences. Within a group their losses add exactly. Across groups the total loss so far gives a lower bound on the weight of the next adjustment. For a few parameters, orders three and four require more economical adjustments. Use small sets to handle those orders together first.

## 1. Reduction and initial budget

After complementation write \(h=\min(h_{\rm orig},k-h_{\rm orig})\) and \(b=k-2h\). Section 7 of `COUNTER.md` leaves only
\[
 6\le h\le639,\qquad \max(33,h+1)\le b<382h.                 \tag{1}
\]
Descending from \(m=k\) as in Sections 1 and 3 of `CENTRAL.md` leaves only the new bands for \(3\le m\le (b+18)/7\) given by
\[
 U(m+1)<T\le U(m),\qquad U(m)=[z^h]F_{I_m}(z)(1+z)^{k-m}.
\]
A single block attains the lower endpoint. A separated union records the count and sum in each part on separate coordinates, so generating polynomials multiply. Encode the finite vectors in a base larger than every absolute coordinate of the relevant differences. Give the coordinate containing \(I_m\) weight 1, then translate the whole set to restore the block. A free point contributes a factor \(1+z\).

Let \(A\) be the fixed part of size \(a\) with \(q=k-a\) free points left. Write
\[
 V_s=[z^{h-s}] F_A(z)(1+z)^{q-2s},\quad 0\le s\le h,\qquad D=V_0-T .
\]
Set \(V_s=0\) for \(s>h\). We always ensure \(q\ge2h\), so \(V_s>0\) for \(s\le h\) and \(V_h=1\).

First use the moving point \(A=I_m\cup\{v\}\) of Section 4 of `COUNTER.md`, then a separated \(I_4\) if necessary. This gives \(0\le D<V_2\) and
\[
 q-2h\ge B(b):=b-\max(11,\lfloor(b+25)/7\rfloor).          \tag{2}
\]
Indeed for \(m\le6\) even adding \(I_4\) takes at most 11 points in total. For \(m\ge7\) the increment per move is at most
\([z^{h-2}]\,(1+z)^q\sum_{i=0}^{m-3}z^i\), and coefficientwise we have
\[
 F_A\ge F_{I_{m+1}}\ge(1+z)^4\sum_{i=0}^{m-3}z^i .
\]
Compare the first three terms of the lower half directly. Elsewhere the left side is at least \(3(m-2)+1\ge16\) and the right at most 16. Thus no \(I_4\) is needed and we use \(m+1\) points. The function \(B\) is nondecreasing.

## 2. Two weight ratio bounds

Check an entire range \(l\le b\le u\) at once. Write \(B\ge0\) for a uniform lower bound on the current \(q-2h=b-a\), starting at \(B(l)\) and decreasing by one per reserved position. Underestimating the available space is harmless. Put \(p=h-s\). Then
\[
 \frac{V_{s-1}}{V_s}\le R(p)=4+\frac{u-2}{p+1}+\frac p{p+B+1},
 \qquad
 \frac{V_{s+1}}{V_s}\le f(p,B)=
 \frac{p(p+B)}{(2p+B)(2p+B-1)}.                            \tag{3}
\]
The first bound applies for \(1\le s\le h\). Use zero in the second when \(p=0\).

**Deletion bound for an arbitrary fixed part.** Put \(L=q-2s=2p+b-a\) and \(P=F_A(1+z)^L=\sum_i c_i z^i\). Separated union realizes this counting polynomial on \(2p+b\) points. Fix one representation for each distinct \(p+1\)-term sum, mark and delete a point, and record the deleted point and remaining sum. These data determine the original sum and the mark, so
\[
 (p+1)c_{p+1}\le(2p+b)c_p.                               \tag{4}
\]
Another representation of the remaining sum may use the deleted point. Termwise comparison of the free binomial coefficients gives \(c_{p-1}/c_p\le p/(p+B+1)\), with \(c_{-1}=0\). Expand \((1+z)^2P\) and use \(2+(2p+b)/(p+1)=4+(b-2)/(p+1)\) to obtain the first inequality in (3).

For the second bound fix the number chosen from \(A\). Among choices of \(j\le p\) points from \(L\) free positions, the fraction including one specified point and omitting another is \(j(L-j)/(L(L-1))\), maximal at \(j=p\). This bound is nonincreasing as \(L\ge2p\) grows, giving (3). To control all \(0\le p'\le p\) at once define
\[
 \rho(p,B)=
 \begin{cases}
 0 &p=0,\\
 f(p,B)&B^2\ge2p+B,\ p>0,\\
 (B+2)/(4(B+1))&\text{otherwise}.
 \end{cases}
\]
Indeed \(f(p',B)\le\rho(p,B)\). Put \(x=2p'+B\). Then \(4f=(x^2-B^2)/(x(x-1))\) increases on \(2\le x\le B^2\). Elsewhere use \(x/(x-1)\le(B+2)/(B+1)\) for \(p'\ge1\). In particular
\[
 V_{s+t}/V_s\le\rho(h-s,B)^t.
\]

## 3. Digits on a single chain

Take one seven-point group and several five-point groups. Include a six-point group when starting at order three and omit it when starting at five. Give each group two independent coordinates and write its points as \((1,x)\), taking \(x\) from the corresponding prefix of the sequence
\[
 (0,1,2,4,7,13,24).
\]
With \(j\) five-point groups the counts are \(13+5j\) or \(7+5j\) respectively. Write \(Q\) for their union. In each group enumerate coefficients \(\epsilon_i\in\{-1,0,1\}\) and classify by the resulting vector. The origin has only the zero representation, so subset sums are distinct. Retain classes in which every representation has the same support size \(\sum|\epsilon_i|\). Record this size, sign sum \(\sum\epsilon_i\) and representation count. In combining groups add the first two quantities and multiply the counts. The functions `patterns` and `options` produce tables \(M_r\) of representation counts for support \(r\) with sign sum \(-2\) for even \(r\) and \(+1\) for odd support, also including 0. The six-point group adds 5 to \(M_4\) at the first third-order step, giving all digits from 0 through 6.

Encode \(Q\) as integers preserving all equalities of signed sums. Write \(C=\sum_{x\in Q}|x|\). First insert a positive outside point at least \(4C+1\) and alternate signs thereafter. With \(e\) outside points let \(P\) be their total absolute value. The new direction \(\sigma\) is negative for odd \(e\) and positive otherwise. To adjust order \(s\) take
\[
 r=2s-e-1,\qquad d\in M_r .
\]
For \(d>0\) choose the corresponding signed sum \(v\) and insert \(\sigma(P+v)\). For \(d=0\) use a free point of the same sign with absolute value greater than \(P+C\).

As in Section 2 of `COUNTER.md`, compare equal sums of equal-size subsets with and without the new point. Writing the old difference as \(P+v\) forces every old outside point to occur with its own sign. Omitting one loses more than \(2C\), beyond what the inside can supply. The old outside sign sum is 1 for odd \(e\) and 0 otherwise. The new coefficient is \(-\sigma\), so the required inside sign sums are exactly \(-2,+1\). Total support is \(2s\) with \(s\) points on each side. Both outside selections are fixed. Distinct subset sums on \(Q\) imply that each representation together with any common subset of unused internal points gives a distinct intersection element. Since \(s\ge3\) there are no equal singletons.

This step subtracts \(d z^s(1+z)^{|Q|-r}\) from \((1+z)F_{\rm old}\). Hence an entire chain of length \(n\) including \(Q\) satisfies
\[
 F=(1+z)^n-\sum_s d_s z^s(1+z)^{n-2s},                    \tag{5}
\]
The digits at one order add to \(d_s\). The schedule depends only on support sizes, independently of the digits chosen. Setting any digits to zero temporarily and changing them later always gives a realizable polynomial. Construct the actual outside points just once from the beginning in chain order.

Starting at order \(s_0\) allows initial support \(2s_0-2\). Extra free outside points can lower it to \(r\). Taking \(j\le r\) consecutive steps at one order uses \(r,\ldots,r-j+1\) and leaves support \(w=r+2-j\) available at the next order. The total number of points used by the end of this order is \(|Q|+2s+1-w\). A larger \(w\) can always simulate a smaller \(w\) with free points. The function `cost` needs to find just one feasible schedule at each order.

## 4. Weights and interval coverage for several chains

Place \(c\) separated chains with identical schedules in the \(q\) free positions, filling any unused positions freely. Throughout, \(A,q,V_s\) retain their values before inserting the chains. Let \(s_0=3\) or 5. We aim to cover
\[
 0\le D<\lambda V_{s_0-1}.
\]
For a direct start use \(s_0=3,\lambda=1\). After the small sets of Section 5 use \(s_0=5\). Put
\[
 K_s= R(h-s)\begin{cases}\lambda&s=s_0,\\1&s>s_0.\end{cases}
\]
At each order reduce the incoming remainder \(D_s<K_s V_s\) strictly below \(V_s\). At the end \(V_h=1\) forces zero. The function `targets` computes these bounds.

**Lower bound on the weight.** Initialize unchosen digits to zero. By (5) increasing one digit at order \(s\) on a chain by one gives a decrease \(W\) independent of all other digits on that chain. Multiply the actual polynomials of the other chains by this chain's \(z^s(1+z)^{n-2s}\), the fixed part and the remaining free factors. The coefficient of degree \(h\) is \(W\). Thus \(0\le W\le V_s\). If the total accepted digit across all chains at order \(t\) is \(L_t\), then
\[
 W\ge V_s-\sum_{t=s_0}^s L_t V_{s+t}.                     \tag{6}
\]
Starting with all other chains free, replace them one by one by their actual polynomials. Equation (5) gives each decrease. Bounding the other factors coefficientwise by free factors gives the deduction on the right. Including the current chain's chosen digits in the deduction still gives a lower bound.

**Quadratic budget.** For multiple chains put \(\rho=\rho(h-s_0,B)\) and for \(s+s_0\le h\) set \(r_s=\rho^s\), using \(r_s=0\) elsewhere. For one chain use zero throughout. At a zero rate \(W=V_s\) since either there are no other chains or all cross terms have degree greater than \(h\). Check that some \(0<\alpha\le1\) satisfies
\[
 \alpha^2+2R_*\le1,\qquad R_*=\sum_{t=s_0}^h K_t r_t .     \tag{7}
\]
Let \(y=1-\sum_t L_t r_t\), \(c_s=r_s/V_s\) and \(R_{>s}=\sum_{t>s}K_t r_t\). Equations (6) and (3) give \(W\ge yV_s\). With \(D\) denoting the current remainder, maintain before each choice
\[
 y\ge0,\qquad \alpha^2+2(Dc_s+R_{>s})\le y^2 .
\]
This holds initially by (7) and \(D<K_{s_0}V_{s_0}\). Thus \(y\ge\alpha>0\). Choose any digit satisfying \(dW\le D\) and put \(\Delta=d r_s\). We have
\[
 y\Delta\le dWc_s\le Dc_s\le (y^2-\alpha^2)/2.
\]
Thus \(y-\Delta>0\). The left budget decreases by \(2dWc_s\), at least \(2y\Delta\), while the right becomes \(y^2-2y\Delta+\Delta^2\), preserving the induction. On changing orders discard the old nonnegative \(Dc_s\) and use \(D<K_{s+1}V_{s+1}\) to replace the reserve \(K_{s+1}r_{s+1}\) by \(Dc_{s+1}\). Thus \(W\ge\alpha V_s\) throughout. The earlier condition \(R_*\le\alpha(1-\alpha)\) implies (7) by \((1-\alpha)^2\ge0\).

**Interval covered at this order.** Measure in units of \(V_s\). A length \(L\) means we can reduce any remainder in \([0,L)\) into \([0,1)\). The empty schedule gives \(L=1\). Given this guarantee for the later schedule, prepend a step with increasing digits starting at 0. Take the prefix with adjacent differences at most \(L\) and let its maximum be \(d\). Actual spacing is at most \(L\) and the final digit contributes at least \(\alpha d\). The new length is therefore at least
\[
 L+\alpha d .
\]
In forward order choose the largest available digit that stays within the remainder. Apply the later guarantee only to histories reached without overspending, as required by the induction in (6). When \(W=V_s\) replace \(\alpha\) by 1. The function `capacity` computes this length backwards, using each support \(c\) times. Once the prefix reaches the end of the table, further identical tables can be added at once.

If \(c=1\), all weights at an order equal \(V_s\). Compute the sumset of the tables directly by bitsets. A contiguous range \(0,\ldots,d\) gives length \(d+1\). Skipping individual digits above 250000 only restricts the set used. In either case `cost` accepts an order only when the length reaches \(K_s\) and checks \(c(|Q|+2s+1-w)\le 2h+B\). The function `chains` searches over group and chain counts. Success establishes the required coverage.

## 5. Handling low orders together with a few small sets

For some parameters a direct start at order three costs too many points. Reserve several batches, each allowing a small set \(G\) no larger than the batch, with the other positions free. Batch size is at most 23. Use the chains of Section 4 only after all batches. With \(n=|G|\), every set in the dictionary has distinct pair sums. Write
\[
 F_G=(1+z)^n-\sum_{i=3}^{\lfloor n/2\rfloor}g_i z^i(1+z)^{n-2i}.
\]
Subtract successively from the lowest orders. Complement symmetry makes the lower half determine all coefficients. The \(g_i\) may be negative. The function `examples` reads earlier witnesses and results of fixed-seed searches. The function `descriptor` uses bitsets to recompute all lower-half coefficients point by point, checking distinctness and zero second-order loss. The function `library` uses only a selection of the results. Exhaustive search is unnecessary.

Choose \(G\) in a batch and denote weights before and after insertion by \(V,V'\) respectively. Separated union gives the actual cost and updated weights
\[
 E=V_0-V'_0=\sum_i g_i V_i,\qquad
 V'_s=V_s-\sum_i g_i V_{s+i}.                               \tag{8}
\]
With a smaller set, count the unused positions as fixed independent points so the budget can be charged by whole batches. An entire batch may also remain free.

**Interval arithmetic.** Work backwards through the batches. After the last one, Section 4 guarantees every integer deficit in \([0,\lambda V'_4)\). More generally suppose the later construction covers \([0,L V'_s)\) with \(s=4\) or 3. Before this batch (3) gives the interval of adjacent weight ratios
\[
 \frac1{R(h-j-1)}\le\frac{V_{j+1}}{V_j}\le f(h-j,B)
 \quad(j<h).
\]
Truncate at zero for \(j\ge h\). The function `limits` gives each pair of bounds. The function `evaluate` evaluates backwards by Horner's rule
\[
 \sum_{i\ge0} w_i V_{s+i}/V_s
 =w_0+(V_{s+1}/V_s)(w_1+\cdots).
\]
The multipliers are nonnegative. For a negative endpoint interchange the upper and lower bounds used. Taking the word \((0,0,0,g_3,g_4,\ldots)\) gives an upper bound \(J\) for \(1-V'_s/V_s\) in (8).

* For \(s=3\) the word \((g_3,g_4,\ldots)\) gives an interval \([a_0,a_1]\) for \(E/V_3\). In units of \(V_3\) this choice covers any actual deficit in \([a_1,a_0+L(1-J))\). The left endpoint is at least the actual cost and the right endpoint is at most the actual cost plus later capacity. The function `extend` sorts these half-open intervals by left endpoint and joins them starting at zero.
* For \(s=4\) group by \(d=g_3\). The word \((g_4,g_5,\ldots)\) gives an interval \([a_0,a_1]\) for \((E-dV_3)/V_4\). Joining as before guarantees \([dV_3,dV_3+L_d V_4)\) for each group. Use the same endpoints even when an individual cost falls below \(dV_3\). Group zero also permits an entirely free batch.
* If group zero still falls short of \(R(h-4)V_4\), retain only this group and continue in fourth-order units. Otherwise switch to third-order units and join the groups in order \(d=0,1,\ldots\). Each group can advance the right endpoint to at least \(d+L_d/R(h-4)\). Continue only when \(L_d\ge R(h-4)\). Since \(V_3/V_4\le R(h-4)\), both conversion and joining are safe.

As `prefix` restores a batch it adds the batch size back to \(B\), so (8) uses bounds from **before** insertion. After restoring all batches require third-order units and length at least \(R(h-3)\), covering \(D<V_2\). The guarantees concern integer deficits only, and every right endpoint is strict.

## 6. Computational certificates and assembly

For each \(6\le h\le639\) the function `verify` starts at \(l=\max(33,h+1)\). Try a closed interval \([l,u]\), shortening it on failure and continuing at \(u+1\) after success, through \(382h-1\). Each interval uses \(u\) for the upper weight ratio and \(B(l)\) for the lower budget. The search needs just one feasible schedule. Shortening an interval assumes no monotonicity of search success. Failure even on a singleton ultimately raises an error.

Use fixed-point integer arithmetic with scale \(10^4\) throughout. Round weight ratio upper bounds upwards, interval lower bounds downwards and guaranteed lengths downwards. Compute \(R_*\) in (7) by reverse multiply-add from the high orders, rounding up at each step and including the remaining power of \(\rho\). For several chains use an integer square root to round \(\sqrt{1-2R_*}\) down to hundredths. Reject a nonpositive radicand or zero result. All decisions use deterministic integer comparisons.

```bash
python3 scripts/check_chains.py
python3 scripts/check_chains_boundary.py
python3 scripts/check_counter.py
python3 scripts/check_linear.py
python3 scripts/check_central.py --limit 19 --bounds 90 --boundary
python3 check_fivefold.py
lake build RestrictedSums.Decision
```

The first command succeeds on 17,060 intervals covering
\(\sum_{h=6}^{639}(382h-\max(33,h+1))=77\,900\,180\) pairs \((h,b)\).

| Method | Parameter pairs |
|---|---:|
| Chains starting directly at order three | 77,889,718 |
| One reserved batch | 2,546 |
| Two reserved batches | 479 |
| Four reserved batches | 7,437 |

**Cross-term check.** The second command first takes a separated union of two ten-point chains with third-order digits 7 and 6. It directly enumerates all subset sums and checks at each order
\[
 F=(1+z)^{20}-13z^3(1+z)^{14}+42z^6(1+z)^8.
\]
The final term is precisely the loss counted twice by the two chains.

**Boundary check.** The same command checks \(k=45,h=6\). Use one seven-point and one five-point group, with supports \(8,7,6\) at order five and \(7,6,5,4\) at order six. Enumerating all \(3^{12}\) sign vectors gives digit ranges \(0,\ldots,59\) and \(0,\ldots,44\) respectively. At the combination of both maxima, enumerate all subset sums of the 20 points directly to verify (5). Since \(V_5=35,V_6=1\), the range \([0,59\cdot35+44]=[0,2109]\) is available. For \(3\le m\le7\) add a small set of at most 14 points after moving one point. Compute each loss from actual coefficients and join exact intervals, covering the 1,338,268 new targets between \(U(8)=6\,806\,792\) and \(\binom{45}6=8\,145\,060\). This check is independent of (3), (7) and the interval estimates of Section 5.

**Independent two-chain proof.** For \(k=45,h=6,3\le m\le7\) fix \(A=I_m\cup\{v\}\), leaving at least 37 points. Use two separated copies of the same 12-point core for chains of 17 and 20 points. Encode the two groups in each core as \(1024+x\) and \(1024^2(1024+y)\), leaving other positions free. Each cell gives the support sequence and attainable digit totals.

| Chain | Order three | Order four | Order five | Order six |
|---|---|---|---|---|
| 17 points | \(4,3\) gives 0–10 | \(4,3\) gives 0–10 | None | None |
| 20 points | None | \(6\) gives 0–7 | \(7,6\) gives 0–31 | \(7,6,5,4\) gives 0–44 |

Cross terms between the chains start at order seven. Thus the sixth-order loss is exactly
\[
 d_3 V_3+d_4 V_4+35d_5+d_6,\qquad
 0\le d_3\le10,\quad 0\le d_4\le17,\quad
 0\le d_5\le31,\quad 0\le d_6\le44 .
\]
Put \(T_v=[z^6]F_A(1+z)^{44-m}\). For the 22 moves from \(v=m+1\) through \(\lfloor(m+1)^2/4\rfloor\) check directly that
\[
 V_4\le1130,\qquad V_3\le17V_4+1130,\qquad
 T_v-T_{v-1}\le10V_3+17V_4+1129 .
\]
Here \(1129=31\cdot35+44\) and \(35\le44+1\). Joining from lower to higher weights realizes \(T_{v-1}<T\le T_v\) at each step. The initial value is \(U(m+1)\) and the last reaches \(U(m)\). In `ChainBands.lean` the theorem `upper_45` thus proves independently that every \(6\,806\,792<T\le8\,145\,060\) is attainable while retaining \(I_3\). This route needs no reserved small sets, weight ratio bounds or cross-term estimates. The theorem `short_interval` also handles \(41\le k\le45,\ m\le k-38,\ U(k-37)<T\le U(m)\).

**Shortening the first chain.** For \(8\le m\le14\) use a five-point group in the first chain. Support 4 allows digits 0–3 and support 3 allows 0–4. At orders three and four use supports \(4,3\) as before, giving 0–7 at each order. This chain takes only \(5+1+4=10\) points, for a total of 30. The four combined digit bounds become \(7,14,31,44\). Replace 17 by 14 and 10 by 7 in the three comparisons and check all 181 moves in this range. Finally set \(A=I_{15}\) directly without a moving point. The remaining 30 positions can reduce the sixth-order count from \(U(15)=3\,642\,680\) by
\[
 0,\ldots,7\cdot6849+14\cdot588+31\cdot35+44=57\,304 .
\]
Thus for \(0\le m\le15\) every integer from \(3\,585\,376\) to \(U(m)\) is attainable while retaining \(I_m\). Taking \(m=3\) gives 4,559,685 consecutive targets. Complementation gives the same target at order 39 on the same set. The function `paired_bands` recomputes these intervals by subset sums.

**Lean coverage.** The last build command includes the following modules under `RestrictedSums/`.

* In `ChainWeights.lean` the lemma `deletion_bound` proves (4) for arbitrary finite integer sets, while `previous_weight` and `next_weight_sharp` prove (3) after clearing denominators. The former uses nonnegative sets, obtainable by translation. In `ChainSchedule.lean`, `Plan.complete` proves the quadratic budget and digit joining under `Controlled` and `Plan`.
* The files `ChainCollision.lean`, `ChainOuter.lean` and `ChainConstruction.lean` prove the forced outside choices, the bijection removing the common part and (5). In `ChainAlternating.lean`, `Ready.step` proves that alternating insertions can be repeated. The files `ChainWords.lean` and `ChainEncoding.lean` establish correct enumeration on duplicate-free lists and the product formula for two encoded groups.
* In `ChainProduct.lean`, `Slot.weight_bounds` proves (6) and allows omission of the current chain's deduction. The files `ChainReach.lean` and `ChainSets.lean` convert history-dependent adjustments to actual sum counts of separated unions. The theorem `integer_set_of_construction` assumes the chain constructions, schedules, ratios and quadratic budget.
* The kernel verifies 27 records in `ChainDigits.lean` and seven short-chain records in `ChainCompact.lean`. In `ChainBoundary.lean`, `boundary_45` extends any fixed part of at most 25 points to 45 points with any deficit from 0 through 2109 below the free upper bound. In `ChainPair.lean`, `pair_interval` handles both chain lengths. In `ChainBands.lean`, `band_45` covers \(m\le14\).
* For \(15\le m\le19\), `SixthSpectrum.lean` first alternates six insertions then uses a 20-point chain for the tail. For \(20\le m<45\) alternate \(\min(10,45-m)\) points and fill the rest freely. The theorem `long_checked_45` verifies 30 block lengths band by band, `sixth_spectrum_45` gives complete spectra at orders six and 39 for all prescribed blocks, and `full_45` retains \(I_3\) while covering \([235,8\,145\,060]\).
* The file `CompactInterval.lean` reuses the five-point core at arbitrary orders. The files `CompactTail.lean` and `CompactMasks.lean` separate fixed sets, fill the last digit with a unit tail and check finite intervals by bitsets. The file `CompactBands.lean` handles three- and four-point blocks for \(7\le b\le10\).
* The files `OctetBand.lean` and `OctetSeeds.lean` use an eight-point core, symmetric interval sums and small-order certificates for short blocks at \(11\le b\le23\). In `BridgeWindow.lean`, `Bridge.band` handles \(24\le b\le32,\ 3\le m\le11\) starting at order five. The file `SeventhBlock.lean` completes long blocks \(b\le7m-19\) as in Sections 10–13 of `CENTRAL.md`. The files `FifthFill.lean` and `SixthFill.lean` prove fifth- and sixth-order filling for every \(b\ge33\), as described in `FIVEFOLD.md`. In particular `covered_spectrum` covers all \(k\le46\).
* The files `InitialJump.lean` and `InitialBudget.lean` establish the remainder and point budget in (2) of Section 1 after moving a point and optionally adding a separated four-point block. The files `ChainRows.lean` and `ChainDiscount.lean` bound cross terms directly by maximizing other chains. Together `BinaryFill.lean` and `TwinFill.lean` cover \(H\ge17\), while `SparseFill.lean` and `SparseCheck.lean` cover sparse ranges at smaller orders. The file `FiniteReduction.lean` reduces integer existence equivalently to 372 parameter pairs.
* The file `MixedFill.lean` uses eleven-point groups to supply both third- and fourth-order digits and separate short chains from order five, covering all these parameters. The file `ProblemFive.lean` combines the unconditional integer and prescribed-block spectra. The files `GroupTransfer.lean` and `Decision.lean` establish the group and decision results. The final proof avoids the signed corrections in Section 5.

**Dependencies.** Commands three through six check prerequisites. Their paper arguments still need individual review. After complementation use `Solution.lean` for \(h\le4\) and `FIVEFOLD.md` for \(h=5\). For \(h\ge6\) apply `CENTRAL.md` for \(b\le32\) and long blocks, `LINEAR.md` for \(b\ge382h\), and `COUNTER.md` for \(33\le b\le h\) and \(h\ge640,\ h<b<382h\). This leaves exactly (1), whose new bands are covered here. Thus the proposed theorem follows if the component arguments hold.

## 7. Consequences for Problem 5

Take \(m=0\) and translate an integer witness into \([0,M]\). In a nontrivial ordered abelian group any nonzero element has infinite order. In an abelian group of unbounded exponent choose an element \(g\) of order greater than \(h_{\rm orig} M\) or infinite order. Otherwise every element's order would divide a common factorial. Thus \(x\mapsto xg\) preserves distinctness of points and of all \(h_{\rm orig}\)-term sums. Here \(h_{\rm orig}\ge1\) and order zero is immediate separately. For groups with torsion the assertion guarantees all sizes within the prescribed interval. Smaller sizes may also occur.

The theorem `Decision.promised` proves that every promised input has an affirmative answer. The theorem `Decision.no_promise_reduction` rules out answer-preserving maps from problems having negative instances into admissible instances. With binary integers and invalid inputs rejected, checking the bounds suffices and the language lies in P. To compare positive \(T\) with \(\binom{k}{h}\), if \(h\) is at least the bit length of \(T\) use \(\binom{k}{h}\ge2^h\). Otherwise multiply directly at most that many times. NP-completeness of the ordinary language is equivalent to P = NP. See Section 7 of `UNIFIED.md` for bit complexity and Lean coverage. This gives no algorithm outputting all witnesses in polynomial time in the binary input length.
