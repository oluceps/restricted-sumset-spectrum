# Complete spectra at orders five and six and reduction at the middle order

The Lean theorems `RestrictedSums.Chain.fifth_spectrum` and `fifth_unrestricted` establish the integer result below. The new proof uses 156 small sets and a repeatable 18-point chain. Order four takes only the first correction from the same table. Order six reuses the small sets with a 20-point chain and an exact cross-term correction. Sections 1–5 preserve the earlier computer-assisted proof, whose finite part is checked by `python3 check_fivefold.py`. The current comparator entry point for all parameters is `Solution.lean`.

## Proposition

Let \(S_j(A)\) be the set of sums from an integer set \(A\) using \(j\) distinct elements. Put \(I_m=[0,m-1]\cap\mathbb Z\) and \(k=m+r\). Write
\[
 F_A(z)=\sum_j |S_j(A)|z^j,\qquad
 U_h(m,r)=[z^h]F_{I_m}(z)(1+z)^r.
\]
For \(k\ge5\) the values of \(|S_5|\) attained by \(k\)-element sets containing \(I_m\) are exactly
\[
 [5(k-5)+1,U_5(m,r)]\cap\mathbb Z .
\]
Taking \(m=0\) gives upper endpoint \(\binom k5\). Complementation gives order \(k-5\) and translation allows any block origin. The original map \(x\mapsto xg\) transfers integer witnesses to nontrivial ordered abelian groups and abelian groups of unbounded exponent. This settles existence in Nathanson's Problem 5 for \(\min(h,k-h)\le5\).

## Lean proof of the fifth-order spectrum for every set size

Put \(H=\min(5,k-5)\). For \(H\le4\) use the existing low-order spectrum. Otherwise write \(b=k-10\). Sections 10–13 of `CENTRAL.md` cover \(b\le32\) and \(b\le7m-19\). By `prepare_band` and `band_of_gap` in `InitialBudget.lean`, the remaining bands reduce to a nonnegative fixed set \(A\) satisfying
\[
 |A|\le L=\max(11,\lfloor(b+25)/7\rfloor),\quad q=k-|A|,
 \quad 0\le D<V_2,\qquad
 V_s=[z^{5-s}]F_A(z)(1+z)^{q-2s}.
\]
Preserve \(A\) and use \(q\) points to reduce the fifth-order count from the free upper bound by exactly \(D\). Write \(V=V_3,\ W=V_4=b+2\) and \(V_5=1\).

**Why repetition works.** Each new set enters by separated union and has maximal first and second counts. Its loss polynomial starts in degree three, so products of two losses start in degree six. At order five the losses therefore add, and each replacement leaves \(V,W\) unchanged. In `FifthWeights.lean` the lemmas `pair_weight` and `contribution` establish weight invariance and the following contribution formula.

**Fourteen positions.** Pad a small set to 14 points with free points. Denote the counts by \(s_j\) and require \(s_2=91\). Let
\[
 d=364-s_3,\qquad a=1001-s_4-8d,\qquad c=2002-s_5-28d-6a .
\]
These three numbers eliminate the first three potentially nonzero coefficients of the loss polynomial in ascending order using \(z^3(1+z)^8,z^4(1+z)^6,z^5\). The contribution is \(dV+aW+c\), allowing negative \(a,c\). For each \(d=0,\ldots,25\) a row in `data/fifth_rows.txt` lists six choices. Write \(E=aW+c\). Initially \(E\le0\), each upward jump is at most \(7W\), and finally \(E\ge29W\). These inequalities are linear for \(W\ge35\), so `FifthRows.lean` need only check values at 35 and slopes.

**Eighteen positions.** Use the twelve-point core from `ChainBoundary.lean`. After one free outside point, use support 6 at order four and supports \(7,6,5,4\) successively at order five. The two digit choices are independent. The lemma `Fifth.short_chain` gives every loss \(iW+j,\ 0\le i\le7,\ 0\le j\le44\).

**Joining intervals.** Write \(q=32n+u,\ 0\le u<32\). The bound on the fixed set gives \(n\ge1,\ b\le66n,\ W\le44n+u+1\). The final \(n\) chains of 18 points and \(u\) unit positions cover \(0,\ldots,7nW+44n+u\). Fix \(d\) for each earlier 14-point set and join the rows backwards. If the later interval is \([0,R]\) with \(R\ge7W\), the union of \([E,E+R]\) covers \([0,29W+R]\). Even when the initial \(E\) is negative, the selected entry leaves a remainder in \([0,R]\). Repeating \(n\) times covers \(0,\ldots,36nW+44n+u\) apart from the \(dV\) terms.

Finally, the second-order upper bound and `compact_ratio_bound` applied at order two give
\[
 V\le\binom{b+4}2\le36nW,\qquad
 3V_2\le(b+12)V\le3(25n+1)V .
\]
Thus the sum \(0,\ldots,25n\) of \(n\) third-order digits suffices to cover \(D<V_2\). In `FifthFill.lean` the lemmas `batches` and `filling` prove this construction. The file `CentralSpectrum.lean` completes descent in block length, complementation and translation.

**Checks.** Run `lake build RestrictedSums.CentralSpectrum` to verify the full integer theorem. The command `python3 scripts/check_fifth.py` enumerates subsets directly, independently of the Lean bitset algorithm. Use `python3 scripts/check_fifth.py --generate` to search again and generate coordinates. The Lean kernel recomputes the results from the coordinates alone.

## Lean proof of the sixth-order spectrum for every set size

For every \(k\ge6\), `sixth_spectrum` gives the full prescribed-block interval \([6(k-6)+1,U_6(m,k-m)]\). The same set works at order \(k-6\). The theorem `sixth_unrestricted` covers the case without a prescribed block. Complementation, central excesses, long blocks and the initial budget work as above. Here \(b=k-12\ge33\) and still \(|A|\le L,\ q=k-|A|\). Write
\[
 V_s=[z^{6-s}]F_A(z)(1+z)^{q-2s},\quad
 Q=V_3,\quad P=V_4,\quad W=V_5=b+2.
\]

**Allocating positions.** Set \(n=\lfloor q/34\rfloor\). If \(q-34n\ge20\) take \(r=n+1\), otherwise take \(r=n\). Reserve \(n\) sets of 14 points and \(r\) chains of 20 points, leaving \(u=q-14n-20r\) positions. The lemma `Sixth.batch_count` gives
\[
 1\le n\le r,\quad b\le70n,\quad b+6\le62r,\quad W\le44r+u+1 .
\]
By `next_weight` we have \((q-8)W\le2P,\ (q-6)P\le3Q\). Using the second-order bound and `compact_ratio_bound` again gives
\[
 10W\le P\le\binom{b+4}2\le31rW,\qquad
 625n\le3Q,\qquad 3Q\le(b+12)P\le84nP,\qquad
 4V_2\le(b+17)Q\le88nQ.
\]

**Contributions.** Retain \(d,a,c\) after padding to 14 points and set \(e=3003-s_6-56d-15a-4c\). With current third-order weight \(Q'\) this batch contributes exactly
\[
 dQ'+E,\qquad E=aP+cW+e=a(P-10W)+(10a+c)W+e .
\]
After replacement \(P,W\) stay fixed and \(Q'\) falls by \(d\). The coefficient multiplying the next third-order loss needs only terms through degree three, so it loses exactly the current third-order loss. The file `SixthWeights.lean` proves both convolution identities.

**Choosing the total third-order digit first.** For \(0\le D\le25n\) assign each batch in order the smaller of the remaining digit and 25. Denote the resulting digits by \(d_i\). Their third-order cost is
\[
 C(D)=\sum_i d_i\left(Q-\sum_{j<i}d_j\right).
\]
Going from \(D\) to \(D+1\) changes only the first unfilled position, with all later digits zero, so \(C(D+1)\le C(D)+Q\). Also
\[
 C(25n)\ge25n(Q-25n)\ge22nQ\ge V_2 .
\]
Thus for each fixed \(D\) it suffices to extend continuously from \(C(D)\) by at least \(Q-1\) units. This is implemented by `Sixth.cost_step`, `cost_high` and `split_cost`.

**Filling the lower digits.** On each 20-point chain `pair_second` independently gives \(iP+jW+\ell\) with \(0\le i\le7,\ 0\le j\le31,\ 0\le\ell\le44\). Its losses begin at order four. The file `SixthTail.lean` gives every correction from zero through \(R=7rP+31rW+44r+u\).

Within a row `SixthRows.lean` checks that the first triple \((a,10a+c,e)\) is componentwise nonpositive, adjacent increments are bounded componentwise by \((7,92,17)\) and the final triple is at least \((27,273,-81)\). Since \(P\ge10W,\ W\ge35\), upward jumps in \(E\) are at most \(7P+22W+17\le R\) and its last value is at least \(27P+3W-81\ge27P\). Working backwards through \(n\) batches adds coverage of \(27nP+R\ge28nP\ge Q\). Together with the third-order cost this yields `Sixth.filling`. Order six uses the same `data/fifth_rows.txt` throughout, and `python3 scripts/check_fifth.py` checks both orders.

## 1. Reduction

Use the bounds, separated union and moving-point lemmas of the earlier combined manuscript and the case \(m\ge r\) from Section 1 of `RESEARCH.md`. See `paper/sections/reduction.typ` for the current proof. We recall the facts needed for independent checking.

* Sort the set and move one index at a time from the smallest five elements to the largest five. The sum increases strictly, giving \(5(k-5)+1\) terms. The sums from a block form intervals of size \(j(m-j)+1\) for \(0\le j\le m\). Grouping by the outside choice gives the upper bound \(U_5\).
* Separated union multiplies the generating polynomials. Keep the first set fixed and replace each element \(b\) of the second with \(M(N+b)\), where \(M,N\) exceed the sums of absolute values in the respective sets. Equal sums of the same order then require equal counts and equal sums in each part separately. An independent singleton is a free point and contributes \(1+z\).
* For \(k<10\) use the earlier low orders and complementation. Fix \(k\ge10\) and descend from \(m=k\). At each step only the new band \(U_5(m+1,r-1)<t\le U_5(m,r)\) is needed. It is empty for \(m\le2\) and the long-block proof applies for \(m\ge r\). This leaves \(3\le m<r\).
* Put \(q=r-1,\ B_v=I_m\cup\{v\}\) with \(v\ge m\). Write \(W_v=[z^5]F_{B_v}(z)(1+z)^q\). Intersecting the intervals of sums from the block gives
\[
 W_v=U_5(m,r)-\sum_{j=2}^{\min(5,m)}
 \binom q{5-j}\big(j(m+1-j)-v\big)_+ .
\]
  As the moving point goes from \(v=m\) to \(5m\), this count goes from the preceding upper bound to the current one with increments at most \(1+\Delta(q)\), where \(\Delta(q)=\binom q1+\binom q2+\binom q3=(q^3+5q)/6\). Taking the first \(W_v\ge t\) gives \(0\le W_v-t\le\Delta(q)\).

## 2. Using fourth- and fifth-order coincidences together

Say that a \(p\)-element set \(G\) has data \((p,a,b)\) if
\[
 F_G(z)\equiv(1+z)^p-az^4-bz^5\pmod{z^6}.
\]
The pure-deficit method required \(a=0\). Allowing arbitrary \(a\) gives more flexibility. With total size \(k\), replacing \(p\) free points by a separated copy of \(G\) decreases the fifth-order count **exactly** by
\[
 w_k(p,a,b)=(k-p)a+b.
\]
Indeed the remaining product has constant coefficient 1 and linear coefficient \(k-p\) regardless of other coincidences. Contributions from successive replacements add. In particular all 483 sets from the original fourth-order data `data/fourth_deficits.txt` can be reused by recomputing their fifth-order counts.

We can also spend \(u\) positions to realize \(u\) unit losses provided \(0\le u\le k-9\) and the positions are still unused by relation blocks. Complete all other constructions and add the remaining free points first, then insert these \(u\) points successively. Given \(A\) with \(|A|\ge9\), take
\[
 x=\max S_5(A)-\min S_4(A).
\]
For \(1\le j<5\), the difference \(\max S_j(A)-\min S_{j-1}(A)\) is strictly below \(x\) because each increase of order adds a larger element to the maximum sum than to the minimum sum. Hence \(x>\max A\). The first four orders have no new coincidence and order five has exactly one at the old maximum. Subsequent insertions preserve this unit of fifth-order loss.

A budget \(c\) allows at most \(c\) positions. We need only a subset of the attainable losses. Initialize \(R_0=\{0\}\) and compute in increasing budget order
\[
 R_c=R_{c-1}
 \ \cup\ \bigcup_{p\le c}\big(w_k(p,a,b)+R_{c-p}\big)
 \ \cup\ \begin{cases}1+R_{c-1}&c\le k-9,\\
 \varnothing&c>k-9.\end{cases}
\]
Single-position losses occur only at recursive levels with budget at most \(k-9\), so their count is at most \(k-9\). Insert these points last in the actual construction. Bit operations implement the recurrence. Nonnegative losses make truncation of high bits safe at any stage.

## 3. Finite verification

The checker uses only the Python standard library. Random choices serve only to find witnesses. Success requires complete coverage and recomputation of every set used from actual coordinates. Failed searches raise an error. No network access is required.

**Generating data.** The function `classify` requires nonnegative, strictly increasing coordinates. Start with masks \((1,0,0,0,0,0)\). For each point \(x\) use the old row to compute \(M'_j=M_j\mathbin{\mathrm{OR}}(M_{j-1}\ll x)\) simultaneously. Splitting by inclusion of the new point shows that bit \(s\) is set exactly when some \(j\)-element subset has sum \(s\). Accept \((p,a,b)\) only after counting the bits and verifying maximal counts at orders 0 through 3. In addition to the original data, use small integer sets and affine images and subsets of candidate lists from three finite-field constructions. Verification is independent of the provenance of the lists and the correctness of any finite-field arithmetic.

**Short blocks with \(r\le33\).** The function `check_small` traverses \(10\le k\le65,\ 3\le m<r\le33\). The function `check_band` enumerates parent sets \(P\) containing the block, starting with \(I_m\) and trying one, two and then more extra points. Put \(c=k-|P|\) and first compute
\[
 d_P=U_5(m,r)-[z^5]F_P(z)(1+z)^c .
\]
Remove all bits of \(d_P+R_c\) from the outstanding deficits, initially all integers from 0 through \(U_5(m,r)-U_5(m+1,r-1)-1\). The program requires the remainder to be empty. Here \(R_c\) is truncated at 100000. This checks 461 parameter pairs and 16,185,446 targets.

**Intermediate budgets with \(33\le q\le4095\).** Since \(3\le m<r\), we have \(q+4\le k\le2q+1\). Cover \([0,\Delta(q)]\) and then use the moving point from Section 1. The function `uniform_prefixes` maintains initial attainable intervals \([0,L_c]\) simultaneously for a range \(K_0\le k\le K_1\) of set sizes. Each budget guarantees coverage only for \(k\ge c+4\). Given \([0,L]\), if
\[
 w_{K_1}(p,a,b)\le L+1,\qquad p\le c,
\]
then combining this block with the interval for budget \(c-p\) allows us to update \(L\) to
\(\max(L,w_{K_0}(p,a,b)+L_{c-p})\). Scan in order of upper weights. The needed \(L_{c-p}\) is already known before the current calculation, so the argument uses only established intervals.

* For \(37\le k<200\) first compute the exact bitset recurrence through \(c=\min(42,k-4)\), truncating at 24000. Extend row by row from the length of each initial contiguous run.
* Split \(200\le k\le8191\) into consecutive short ranges. First at \(k=658\) use only data with \(a=0\) and unit losses to compute attainable prefixes through budget 649, truncating at 20000. These losses are independent of total size. For budget \(c\) in a range take only the result for budget \(\min(c,649,K_0-9)\) to keep the unit loss count valid. Then extend the intervals using the original 483 blocks.
* In each range require \(L_q\ge\Delta(q)\) for every \(\max(33,\lfloor K_0/2\rfloor)\le q\le\min(4095,K_1-4)\). This includes all required budgets.

## 4. The infinite tail for \(q\ge4096\)

**Paired construction.** Use the original \(2i\) vectors
\[
 e_j,\quad e_j+\omega+j\eta,\qquad 0\le j<i
\]
where \(e_j,\omega,\eta\) are distinct basis vectors. Encode coordinatewise in a base large enough to prevent carries in sums of at most five terms. Write \(E(i)\) for the number of quadruples in \([0,i-1]\) satisfying \(a<b<c<d,\ a+d=b+c\). The exact data are
\[
 \big(2i,E(i),(2i-8)E(i)\big)\qquad(i\ge4).
\]
Each \(e_j\) coordinate determines the count taken from pair \(j\). Rows using both points are fixed. Among rows using one point, \(\omega\) determines how many use the second point and \(\eta\) determines the sum of their indices. Up to three rows there are no coincidences. With four rows only equal pair sums are possible, costing one per balanced quadruple. At order five a coincidence requires five single-choice rows, with two or three using the second point. Complementation reduces this to two. Among five indices a sum has at most two pair representations since distinct representations are disjoint. Each quadruple therefore contributes exactly \(2(i-4)\) units by choosing a fifth row and either point in it. At total size \(k\) each paired construction costs exactly \((k-8)E(i)\).

**Budget lemma.** For every \(B\ge3072\), spending at most \(B\) points on paired constructions realizes any total of the \(E(i)\) in \([0,\lfloor B^2/3\rfloor]\). With largest index \(i-1\) fixed, the consecutive gaps of a quadruple have the form \(x,y,x\) with \(2x+y\le i-1\), so
\[
 E(i)-E(i-1)=\lfloor(i-2)^2/4\rfloor \quad(i\ge4).
\]
Starting at \(E(3)=0\), `check_paired` uses the interval extension of Section 3 with cost \(2i\) and weight \(E(i)\) to check all base cases \(3072\le B<6144\). The loop may stop once \(E(i)>L_{B-2i}+1\) because the right side is nonincreasing in \(i\).

Use strong induction thereafter. Put \(n=\lfloor B/16\rfloor\). Choosing \(x,y\) between 1 and \(n\) and the first index between 0 and \(n-1\) gives \(E(4n)\ge n^3>B^2/3\) since \(n\ge B/17\). Choose the largest \(E(i)\) at most the target with \(3\le i<4n\). The remainder is below \(E(i+1)-E(i)\le i^2/4\) and \(B-2i\ge B/2\ge3072\). Since \(i\le B/4\) the remainder is within the induction range.

**Remainder.** Write the target deficit as \(D=(k-8)A+e\) with \(0\le e<k-8\). Since \(k\ge q+4\),
\[
 A\le\frac{q^3+5q}{6(q-4)}
 \le\frac{(3q/4-1)^2}{3}
 \le\frac{\lfloor3q/4\rfloor^2}{3}.
\]
Multiplying the middle inequality by \(48(q-4)\) gives difference \(q^3-60q^2+72q-64>0\). Thus \(B=\lfloor3q/4\rfloor\) suffices for the first term. For the remainder take the largest \(u\ge1\) with \(\binom u2\le e\). Use \(H^\wedge_{5,u}\) from Section 2 of `RESEARCH.md` (Knowledge Sense, Definition 4.1(ii)). Its \(5u\) points give exactly \((5u,0,\binom u2)\). Switching ambiguous states of two rows requires at least five points, and at order five each pair costs exactly one. Use fewer than \(u\) further unit losses. Since \(e<k-8<2q\) we have \(u<2\sqrt q+1\), giving \(6u<q/4\) for \(q\ge4096\). Both the total budget and the unit-loss constraint hold. This covers all fifth-order parameters.

## 5. The central case at every order

Suppose \(h\ge2\). If the prescribed-block spectrum holds for \(k=2h-1\) at order \(h-1\), it holds for \(k=2h\) at order \(h\). The same implication holds without a prescribed block.

For \(m\le2h-1\) take a \(2h-1\)-element set \(A\) containing \(I_m\) with \(|S_{h-1}(A)|=t\). Complementation gives \(|S_h(A)|=t\). Adding a free point gives \(2t\) and adding \(\max S_h(A)-\min S_{h-1}(A)\) gives \(2t-1\) as in Section 2. Complementation makes the upper bounds for the two adjacent orders at the preceding size equal, so the new upper bound is exactly twice the previous one. The lower range from \(h^2+1\) to \(2(h(h-1)+1)\) follows by adjoining a moving point to \(I_{2h-1}\) with increments at most 1. For \(m=2h\) only the block itself occurs.

Hence any smallest counterexample to the general prescribed-block assertion can be restricted to
\[
 h\ge6,\qquad 2h+33\le k<384h,\qquad 3\le m<(k-2h+19)/7,
\]
Here we take the longest block whose upper bound still allows the given target and use the proposed proofs in `CENTRAL.md` and `LINEAR.md`. For the original Problem 5, a counterexample without a prescribed block would also satisfy \(h\ge6,\ 2h+33\le k<384h\) after complementation. At this stage the reduction still leaves the full interval in this range to be proved.
