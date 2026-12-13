# Reusing three-term progressions to prescribe coincidences order by order

2026-12-13. This proposed proof awaits independent peer review and Lean verification. Write \(H=\min(h_{\rm orig},k-h_{\rm orig})\) and, after taking complements, \(h=H,\ b=k-2h\). Let \(S_j\) denote the sums of \(j\) distinct elements, \(F_A=\sum_j |S_j(A)|z^j\) and \(I_m=\{0,\ldots,m-1\}\).

**Result.** For \(0\le m\le k\), among \(k\)-element sets of integers containing \(I_m\), the number of sums of order \(h\) assumes every integer in
\[
 [h(k-h)+1,U(m)],\qquad U(m)=[z^h]F_{I_m}(1+z)^{k-m}
\]
whenever either of the following conditions holds.

* \(33\le b\le h\).
* \(h\ge640,\ h<b<382h\).

Combining `CENTRAL.md` for \(b\le32\) and `LINEAR.md` for \(k\ge384h\) covers **all parameters with \(k\le3H\) or \(H\ge640\)**. The range \(k\le3H\) includes the entire line \(k=3H\). Taking \(m=0\) gives the original existence problem. Section 7 gives a finite reduction and a complexity consequence.

**Key idea.** Three points project to an arithmetic progression in their local coordinates, giving two directed differences with the same step. Treat two such choices as binary digits and record the sum of the two numbers in an extra coordinate. Requiring sum \(d-1\) gives exactly \(d\) choices. Very large outside points force every new coincidence to involve all previous outside points, so the same binary construction can serve at every order.

## 1. Signed representations on a fixed set

Call \(Q\) independent if all subset sums of \(Q\) are distinct. A representation of a vector \(v\) on \(Q\) is an expression
\[
 v=\sum_{u\in Q}\epsilon_u u,\quad \epsilon_u\in\{-1,0,1\}.
\]
Its support size is \(\sum|\epsilon_u|\) and its sign sum is \(\sum\epsilon_u\). We count all representations without restricting either quantity in advance.

Use \(t\) binary digits, with two triples for each \(i=0,\ldots,t-1\). Each triple has private coordinates \(a,c\) and all triples share a coordinate \(w\). The three vectors are
\[
 a,\quad a+c,\quad a+2c+2^i w .
\]
When both \(a,c\) coordinates vanish, all three coefficients vanish. Thus the \(6t\)-point set is independent. Setting a triple's \(a,c\) coordinates to \(0,1\) forces the coefficients to be \((-1,1,0)\) or \((0,-1,1)\), contributing \(0,2^i\) respectively to \(w\). Activate both triples in the lowest \(n\le t\) digits, leaving all others at zero for now. Set the \(w\) coordinate to \(d-1\), where \(1\le d\le2^n\). Representations correspond to
\[
 0\le x,y<2^n,\qquad x+y=d-1 .
\]
There are exactly \(d\) representations, all with support size \(4n\) and sign sum zero.

Inactive triples allow unique padding. Use \((-1,0,1)\) for support 2 and sign sum 0, \((\pm1,0,0)\) for support 1 and sign sum \(\pm1\), and \((-1,-1,-1)\) for support 3 and sign sum \(-3\). The private \(a,c\) coordinates determine each choice uniquely. Add the padding contribution in \(w\) to the target as well.

Write \(r\) for the support size. The required sign sum is
\[
 \delta(r)=\begin{cases}0&r\text{ even},\\-3&r\text{ odd}.\end{cases}
\]
For \(4g+2\le r\le4t,\ g<t\) we can realize every \(1\le d\le2^g\). Specifically take
\[
 n=\lfloor r/4\rfloor-\mathbf1_{r\equiv1\pmod4}.
\]
Then \(n\ge g\) and the required padding sizes are \(0,5,2,3\) for residues \(0,1,2,3\) respectively. Use \(3+2\) for size 5. Whenever padding is needed, at least two triples are inactive. For \(r=4t\) we can reach \(2^t\).

**Small supports.** In the first parameter range add seven points to \(Q\) using two fresh independent coordinates. Take \((1,u)\) with
\[
 u\in (0,2,15,22,28,32,49).
\]
This set is independent. For first coordinate 0 or 2 the table gives the second coordinate. Each entry has exactly \(d\) representations, all of support size 4.

| First coordinate \(\backslash\,d\) | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| 0 | 57 | 37 | 3 | 23 | 19 |
| 2 | −32 | −15 | 19 | 41 | 45 |

Expanding \(\prod_u(1+ZXY^u+ZX^{-1}Y^{-u})\) verifies the table and independence. The indicated coefficients are \(d Z^4\) and the coefficient at the origin is 1. For \(4\le r\le13\) use the first row for even sizes and negate the entire second row for odd sizes. Fill the remaining support with pairs of sign sum zero and, for odd sizes, one extra negative singleton. At most five triples are needed and \(t\ge6\) below. Thus \(d=1,\ldots,5\) is available throughout this range.

Encode all coordinates as integers at once. Choose a base larger than the absolute value of every coordinate of every difference of two signed sums. Successive modular reduction preserves all equalities.

## 2. Each insertion subtracts a monomial times a free factor

Start with \(Q\) above and put \(C=\sum_{u\in Q}|u|\). First insert a positive outside point greater than \(4C+1\). With \(e\) outside points, the positive count minus the negative count is 1 for odd \(e\) and 2 for even \(e\). Let \(P\) be the sum of their absolute values.

To adjust order \(s\) put \(r=2s-e-1\). Choose \(v\) from Section 1 with \(d\) representations, support size \(r\) and sign sum \(\delta(r)\). For odd \(e\) insert \(P+v\) and for even \(e\) insert \(-(P+v)\). The count difference alternates as required. The new absolute value exceeds \(2C\), initially by construction and subsequently because at least two old points already exceed this bound in absolute value.

Compare two subsets, one containing the new point and one omitting it. Rearrange their equality so that the signed sum of old points is \(P+v\). Each old outside coefficient must equal the sign of its point. Any failure loses more than \(2C\), beyond what the inside can restore. The difference on \(Q\) is therefore exactly \(v\). The new coefficient is \(-1\) for odd \(e\) and \(+1\) for even steps. The total coefficient sums are \(1+0-1=0\) and \(2-3+1=0\) respectively. Total support is \(2s\), so each side uses \(s\) points and any subset of the remaining \(|Q|-r\) points can form the common part.

Each such choice gives a distinct intersection element. The outside points on each side are fixed, so equal intersection elements would force identical subsets on each side within \(Q\) by independence of \(Q\). Earlier coincidences among outside points do not affect this argument. The polynomials before and after the step therefore satisfy
\[
 F_{\rm new}=(1+z)F_{\rm old}-d z^s(1+z)^{|Q|-r}.
\]
For \(d=0\) add a free point in the same direction with absolute value greater than \(P+C\), preserving the count rule. Points stay distinct at each stage since any new coincidence requires at least two points on each side.

Starting at \(s=s_0\) gives \(e=1,\ r=2s_0-2\) on the first step. With one such step per increase in order, \(r\) increases by one. After reaching \(4t\) insert an extra free negative point before each increase. The preceding insertion was positive, so the count difference returns to 1 and support stays \(4t\). If at the final order \(s=h\) we have \(r=4t\), the total number of points used is exactly
\[
 |Q|+2h-4t=2h+2t+\eta ,
\]
where \(\eta=7\) or 0 according as the seven-point set is used or omitted.

## 3. Weights after fixing the initial construction

Descend from \(m=k\) as in Sections 1 and 3 of `CENTRAL.md`. Only new targets \(U(m+1)<T\le U(m)\) with \(3\le m,\ 7m\le b+18\) remain. The long-block condition covers the rest since \(b\ge33\). For a separated union, record counts and sums on independent coordinates. After encoding, the polynomials multiply, and translation can restore the prescribed block.

Let \(A\) be the fixed part of size \(a\) with \(q=k-a\) free points left. Define
\[
 D=[z^h]F_A(1+z)^q-T,\qquad
 V_s=[z^{h-s}]F_A(1+z)^{q-2s}\quad(2\le s\le h).
\]
When \(q\ge2h\) all weights are positive and \(V_h=1\). If \(q\ge2h+2t+\eta\), apply Section 2 to the free part and fill out any unused positions with free points. Expanding the recurrence shows that each step contributes exactly \(d_sV_s\) at the final order. Thus starting at \(s_0\) we can divide greedily by \(V_s\), rounding down. If we enter order \(s\) with \(D<V_{s-1}\) and the largest allowed digit plus one is at least \(V_{s-1}/V_s\), division leaves \(0\le D<V_s\). The final deficit is zero.

Write \(p=h-s,\ L=q-2s,\ P_i=[z^i]F_A(1+z)^L\). For \(i=p+1\) choose one representation of each distinct \(i\)-term sum. Mark and delete one point, recording it and the remaining sum. This gives \(iP_i\le(a+L)P_{i-1}\). Comparing free binomial coefficients termwise gives \(P_{p-1}\le pP_p/(p+b-a+1)\). Hence
\[
 \frac{V_{s-1}}{V_s}=2+\frac{P_{p+1}+P_{p-1}}{P_p}
 \le4+\frac{b-2}{p+1}+\frac p{p+b-a+1}
 \le5+\frac{b-2}{p+1}.                                      \tag{1}
\]
For \(p=0\) the ratio is exactly \(b+2\). For \(p\ge1,\ b\ge33\) the last expression is also below \(b+2\). Throughout we take \(t=\lceil\log_2(b+2)\rceil\).

## 4. Starting with at most one four-point block

Take \(A=I_m\cup\{v\}\) with \(v\ge m\) minimal subject to \(D\ge0\). At \(v=m\) the count is still below the target, and for sufficiently large values it reaches \(U(m)\). By the overlap formula for two integer intervals, a unit move adds at most one sum at each of orders \(2,\ldots,m-1\) and none elsewhere. Thus
\[
 D<[z^{h-2}]\,(1+z)^q(1+\cdots+z^{m-3})\le\tfrac32 V_2 .
\]
The last step uses the coefficientwise inequalities
\[
 3F_A\ge3F_{I_{m+1}}\ge2(1+z)^4(1+\cdots+z^{m-3}).
\]
The first is the strictly increasing chain bound. For \(m=3,4,5,6\) the minimum coefficient of the difference in the second inequality is 1 in every case. For \(m\ge7\) consider only the lower half. Substitute directly at orders 0, 1 and 2. Elsewhere the left side is at least \(3(3(m-2)+1)>32\).

If \(D\ge V_2\) replace four free points by a separated \(I_4\), subtracting exactly \(V_2\). The new second weight is \(V_2-V_4\) in terms of the old weights, and \(6V_4\le V_2\) by singling out four free points and choosing two. Thus after the update we still have \(0\le D<V_2\). In either case
\[
 a\le m+5\le(b+53)/7 .                                       \tag{2}
\]

## 5. \(33\le b\le h\)

Here \(4t\le2b/3+2\). Substitute directly for \(33\le b\le62\). Starting at \(b=63\) it suffices to check the left endpoints \(b=2^{t-1}-1\), which increase by at least 64 per increment of \(t\). From (2) we get \(a\le b/2\) and \(a+2t+7\le b\), the latter using \((b+53)/7+b/3+8\le b\).

Set \(s_0=3,\ \eta=7\), so \(r=\min(s+1,4t)\). Check the digits in three ranges.

* \(4\le r\le13\). Here \(p\ge b-12\) and the right side of (1) is bounded by \(4+(b-2)/(p+1)+p/(p+b/2+1)\). This decreases with \(p\) by comparing derivatives using \(b-2>b/2+1\). At \(p=b-12\) it is less than 6, equivalent after clearing denominators to \(b^2-36b+176>0\). The digits 0 through 5 in the seven-point table suffice.
* \(14\le r<4t\). We have \(s\le4t-2\le2b/3\), so \(p\ge b/3\) and (1) is below 8. Take \(g=3\) in Section 1.
* \(r=4t\). We can reach \(2^t\ge b+2\). Since \(h+1\ge4t\), we always finish in this range.

Section 3 now covers every new band.

## 6. \(h\ge640,\ h<b<382h\)

Write \(x=b/h,\ g=\lceil\log_2(5+7x/6)\rceil\), so \(3\le g\le9,\ g<t\). We have \(4t\le h/7\) since \(t\le1+\log_2(384h)\), the bound holds at 640 and the logarithm grows more slowly thereafter. Set \(s_0=2g+2,\ \eta=0\). Starting at \(s_0\) and before reaching \(r=4t\), we have \(r\ge4g+2,\ s<4t\), hence \(p\ge6h/7\) and (1) is at most \(5+7x/6\). Afterwards use all \(t\) digits. It suffices to achieve \(D<V_{2g+1}\) before starting and reserve \(2h+2t\) points.

**Early adjustments.** After Section 4 process \(s=3,\ldots,2g+1\) in order. While \(D\ge V_s\), replace \(2s\) free points by a separated block with one relation and polynomial
\[
 (1+z)^{2s}-z^s .
\]
Take \(2s-1\) basis vectors and one new point so the first \(s\) sum to the same value as the last \(s\). This relation and its negative are the only nonzero signed relations. Update \(A,q\) at each step. The deficit falls by the current \(V_s\) and the next \(V_s\) is exactly the current \(V_s-V_{2s}\).

**Budget.** Maintain \(a\le9b/10\) before each attempted insertion. Since \(s\le19,\ h\ge640\), (1) gives \(D<BV_s\) on entry to the order, where \(B=5+1.04x\). At each step
\[
 \frac{V_{2s}}{V_s}\le\epsilon=\min\left(\frac1{60},(2+x/10)^{-3}\right).
\]
Indeed, condition on the number chosen from the fixed part. From \(L=2p+b-a\) positions choose \(j\le p\) uniformly, requiring \(s\) specified positions in and \(s\) others out. Requiring only the first three in gives \((p/L)^3\). Alternatively require one in and one out three times. With \(u\) positions left the probability each time is at most \(u/(4(u-1))\). Since \(u\ge2(640-19)-4>1000\) the product is below \(1/60\).

For \(g\le7\) put \(\alpha=1.5\), and otherwise use \(1.1\). In all cases
\[
 \alpha(1-\alpha B\epsilon/2)>1 .
\]
For \(x\le20\) we have \(B\epsilon\le25.8/60=0.43\). For \(x\ge20\) the quantity \(B/(2+x/10)^3\) decreases from a value below \(0.41\). For \(g\ge8\) we have \(x>105\), making that bound less than \(0.06\). If \(u=\lceil\alpha B\rceil\) blocks could be accepted, applying \((1-\epsilon)^i\ge1-i\epsilon\) successively would give a total decrease at least the entry weight times
\[
 u(1-(u-1)\epsilon/2)\ge\alpha B(1-\alpha B\epsilon/2)>B
\]
This is impossible. Thus the accepted count at each order is strictly below \(\alpha B\).

To avoid circularity consider the first operation that would exceed the count or position bound. If neither has yet failed, the points used by accepted blocks over all orders, excluding Section 4, number less than
\[
 \alpha B ((2g+1)(2g+2)-6)\le453x .
\]
For the last inequality substitute \(g=3,\ldots,9\) and \(x\ge\max(1,6(2^{g-1}-5)/7)\). The rounded-up bounds for the left side divided by \(x\) are \(453,377,297,332,400,359,438\) respectively. By (2) we currently have \(a<b/6+453b/640<9b/10\). Another trial fits since \(q-2h\ge b/10>38\). The decrease estimate shows that this trial also respects the count bound, so the total budget still holds after acceptance. This closes the induction. Finally \(2t\le h/14<b/10\) leaves enough free points and Section 3 completes the proof.

## 7. Finite reduction

The later note `CHAINS.md` gives a proposed computer-assisted proof for the remaining range. We retain the reduction independent of that calculation.

Combining `CENTRAL.md`, `LINEAR.md` and `FIVEFOLD.md`, any counterexample to existence without a prescribed block must satisfy
\[
 6\le H\le639,\qquad \max(33,H+1)\le b<382H,\qquad k\le245375 .
\]
The first parameters still open at this stage are \(k=45,H=6\). The reduction leaves the absence of gaps in this finite range to be proved. It works independently of the fifth-order result if the lower bound 6 is reduced to 2.

Assuming these proposed proofs, the integer decision problem for ordinary binary input \((k,h_{\rm orig},T)\) lies in **P**. First check admissibility. Comparing with the binomial upper bound takes polynomial time since \(2^H\le\binom{k}{H}\). If \(H\) is at least the bit length of the positive integer \(T\), the bound holds. Otherwise at most that many multiplications and divisions suffice. Accept directly in the proved ranges. The remaining \(k\) have an absolute upper bound, so rational subspace enumeration from Section 5 of `RESEARCH.md` decides them in time bounded by a constant independent of input length. This huge constant requires no advance knowledge of the answers. The argument concerns decision alone. It gives no polynomial output bound for witnesses in terms of binary input length and does not unconditionally rule out NP-completeness. Transfer to groups of unbounded exponent uses only the original one-way embedding argument.

## 8. Checks

Run `python3 scripts/check_counter.py`. First enumerate the \(3^7\) sign vectors of the seven-point set. For the two cores with \(t=6,7\), decode the actual integers, enumerate all 27 coefficient patterns per triple and accumulate the distribution on the shared coordinate, checking 834 target vectors. Direct subset sums on 35 small sets check losses at all orders. The budget table is recomputed with rational arithmetic. Six larger examples construct outside points and use the weight recurrence to check the target and each digit bound without enumerating all subsets. These checks help catch errors. The general proof still needs independent review.
