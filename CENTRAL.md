# Alternating extreme points to cover every size near the middle order

2026-12-13. Sections 10–13 give the Lean-verified argument covering all \(b\le32\) and long blocks with \(b\le7m-19\). Sections 1–9 retain an alternative approach. The script `scripts/check_central.py` implements its constructions, checks finite comparisons and independently recomputes witnesses.

**Proposition.** Let \(H=\min(h,k-h)\). If \(k-2H\le32\), then for each \(0\le m\le k\), as \(A\) ranges over \(k\)-element integer sets containing \(I_m=\{0,\ldots,m-1\}\), the values of \(|S_h(A)|\) run through
\[
 [h(k-h)+1,U_h(m,k-m)]\cap\mathbb Z,\qquad
 U_h(m,r)=[z^h]F_{I_m}(z)(1+z)^r,\qquad
 F_A(z)=\sum_j |S_j(A)|z^j .
\]
Here \(S_j\) uses distinct elements only. In particular \(m=0\) gives existence in Nathanson's Problem 5 for these thirty-three excesses. Section 3 also applies for any \(m\ge6,\ k-2H\le7m-19\) and retains the case \(m=5,\ k-2H\le6\).

The proof uses two repeatable local calculations. With a sufficiently long block, read the overlap directly from intervals at the ends of the sumsets. With a short block, fix two small sets of five and six or seven and eight points. Every subsequent pair of steps reduces to a calculation on these sets. The local tables are independent of \(h,k\).

## 1. Reduction and accounting

By complementation take \(h=H\) and write \(b=k-2h\). Assume \(h\ge2\) since smaller orders are immediate. A strictly increasing chain obtained by advancing indices gives the lower bound. Classifying by the chosen subset outside the block gives the upper bound. The sumset \(S_j(I_m)\) is an integer interval of length \(j(m-j)+1\) for \(0\le j\le m\). See the original manuscript and `RestrictedSums/Bounds.lean`. Write \(U(m)=U_h(m,k-m)\). Fix \(k,h\) and descend from longer to shorter blocks. For \(m<k\) it suffices to cover
\[
 U(m+1)<T\le U(m).
\]
Equal-size subsets of \(I_3\) have distinct sums, so \(m<3\) introduces no new targets. Start with \(I_m\) and insert a point at one end at each step, spending exactly the initial deficit \(U(m)-T\).

Before insertion number \(n\) the set is \(A=\{a_1<\cdots<a_{n-1}\}\). For a left insertion reflect to \(-A\) and reflect back afterwards. Thus consider only a right endpoint \(y>a_{n-1}\). Write
\[
 M_j=\max S_j(A),\qquad \mu_j=\min S_{j-1}(A),\qquad D_j=M_j-\mu_j.
\]
The index of \(\mu_j\) exceeds the number chosen by one. We have
\[
 D_1=\max A,\quad D_{n-j}=D_j,\quad
 D_{j+1}-D_j=a_{n-1-j}-a_j\quad(1\le j\le n-2).
\]
Thus \(D_j\) increases strictly toward the middle, with equal middle values for odd \(n\). Write
\[
 E_j(y)=|S_j(A)\cap(y+S_{j-1}(A))|,\qquad E(z)=\sum_j E_j(y)z^j .
\]
Then \(F_{A\cup\{y\}}=(1+z)F_A-E\). The intersection lies in \([y+\mu_j,M_j]\), so \(E_j\le(D_j+1-y)_+\). Equality holds if the sumsets at both ends contain that entire interval. Complementation gives \(E_j=E_{n-j}\). The contribution of step \(n\) to the final deficit is
\[
 [z^h]E(z)(1+z)^{k-n}.
\]
This identity follows by iteration. Later steps need no actual free insertions. Binomial coefficients with out-of-range indices are zero.

**Joining intervals.** Suppose later steps cover \([0,R]\) and the available contributions at this step start at 0 with adjacent gaps at most \(R+1\). Then starting at this step we cover \([0,R+\max\text{contribution at this step}]\). In forward construction take the largest available contribution within the current deficit. Every choice below works for all preceding constructions allowed by the rules.

## 2. Two general choices

* Taking \(y=D_{\lfloor n/2\rfloor}+1\) gives zero loss. For \(n\ge2h\) take \(y=D_h\) to get no loss below order \(h\) and exactly one lost sum at order \(h\). Thus each step from here on can contribute 0 or 1.
* When \(n=2s,\ s\ge3\) take \(y=D_{s-1}\) to obtain
\[
 E=z^{s-1}(1+z)^2 .
\]
Each of the adjacent orders \(s-1,s+1\) loses one. The possible middle overlap has length \(g+1\) with \(g=a_s-a_{s-1}>0\). The first drop from the largest \(s\)-term sum is exactly \(g\), and the first rise from the smallest \(s-1\)-term sum is also \(g\). Hence the intersection consists exactly of the two endpoints. This works for every starting set.

## 3. At least five consecutive points

First assume \(m\ge5,\ b\le3m-9\). Starting with \(I_m\) alternate right and left insertions. At the start of a round there are \(i\) outside points on each side. Denote a right step by A and a left step by B. The last round may contain only A.

**Step A.** Here \(n=m+1+2i\). Take \(y\ge D_{i+1}+1\). Loss occurs only at orders \(i+j,\ 2\le j\le m-1\). For \(y=D_{i+1}+1+t,\ t\ge0\) the exact loss is
\[
 \big((j-1)(m-j)-t\big)_+ .
\]
**Step B.** Here \(n=m+2+2i\). After reflection there are \(i\) upper and \(i+1\) lower outside points. Translate the block back to \(I_m\) for the calculation. Take \(y=D_{i+2}+t,\ t\ge0\). Loss occurs only at orders \(i+j,\ 2\le j\le m\) with exact value
\[
 \big((j-2)(m-j)+1-t\big)_+ .
\]
Summing the adjacent differences of Section 1 gives the possible overlap lengths in both formulas. Taking all upper outside points and \(j\) block points gives an interval ending at the maximum sum, of length \(j(m-j)+1\). For A or B take all lower outside points and respectively \(j-1\) or \(j-2\) block points, then add \(y\) for an interval starting at the other end. Each length is at least the possible overlap. Thus the formulas are independent of the outside choices.

Let \(P_x=(x+1)(m-2-x)\) for \(0\le x\le m-3\) and \(Q_x=x(m-2-x)+1\) for \(0\le x\le m-2\). These are the maximum loss sequences for A and B respectively, both starting at order \(i+2\). Decrease \(t\) by units from a sufficiently large value to zero. The largest jump in final contribution is bounded by replacing each sequence entry with 1 and extracting the coefficient as in Section 1. If the maximum contribution is zero and \(n\ge2h\), use 0 or 1 from Section 2, keeping the direction unchanged.

**Checking the joins.** The last jump is at most 1. If B follows A, one Pascal expansion of the jump coefficients of A gives \((1,2,\ldots,2,1)\), bounded termwise by \(Q\). The maximum contribution of B suffices.

Consider B followed by A. Put \(N=k-n-1,\ p=h-i-2\), so \(2p=N+m-1-b\). Write \(C_x=\binom N{p-x}\) for the weights. Subtracting the maximum contribution of the next A computed with \(P\) from the jump bound of B gives
\[
 C_0+C_{m-1}-\sum_{x=1}^{m-2}(P_{x-1}-2)C_x .
\]
Since \(p-m+1\) is at least two places left of the middle of the binomial row, \(C_{m-1}\le C_{m-2}\). Interior multipliers are at least \(m-4\ge1\). For \(p\le0\) or \(p>N\) the expression is at most 1. Assume \(1\le p\le N\). The ratio at the left end is
\[
 C_0/C_1=1+(b-m+2)/p\le 1+(2m-7)/p.
\]
There are \(N\) steps left. The maximum contribution of the B immediately after A is at least
\(\binom{N-1}{p-1}+(m-2)\binom{N-1}{p-2}\ge C_1\).

* For \(p\ge3\) the left ratio is at most \(m-3\). After deducting \(m-4\) the next B suffices.
* For \(p=2\) the ratio is at most \(m-5/2\). Deducting \(m-4\) leaves at most \(3N/2\). The next B reaches \(N+m-3\) and the expression also permits deducting \((2m-8)C_2=2m-8\) at \(x=2\). Since \(N\le2m-3\) and \(m\ge5\), the two together plus 1 suffice.
* For \(p=1\) we have \(C_0=N\) and currently \(n=2h+m-4\ge2h\). Each of the remaining \(N\) steps has maximum contribution at least 1.

Backward induction therefore gives a gapless interval. The first A with \(t=0\) extends \(I_m\) to \(I_{m+1}\), so its maximum contribution already equals \(U(m)-U(m+1)\). This proves all new targets in the stated range.

**Extension to \(m\ge6,\ b\le7m-19\).** Assume \(3m-8\le b\le7m-19\). For \(h=2\) the first step realizes every second-order loss \(0,\ldots,m-2\). Add free points thereafter. Assume \(h\ge3\) below. Steps A and B of a round share \(p=h-i-2\). Make two adjustments.

* Stop alternating before A at \(p=0\). There are now \(m+2h-4\) points, with \(h-2\) points on each side of \(I_m\). Add all remaining \(b-m+4\) points on the right. Section 5 gives the attainable interval starting at 0.
* For B with \(p\ge3\) use only \(t\ge1\), subtracting one from \(Q_x\). This removes jumps caused by the first and last coefficients. The initial block extension remains available for A.

Work backwards, writing \(L=R+1\) for the length covered by later steps, initialized in Section 5. For \(p=1,\ldots,h-2\) compute B then A. Write \(\sigma=1,0\) for B and A respectively and \(d_x\) for the adjusted \(Q_x,P_x\). Put
\[
 c_x=\binom{2p+b+3-m-\sigma}{p-x},\qquad
 J=\sum_{d_x>0}c_x,\qquad L\longleftarrow L+\sum_x d_xc_x.
\]
Require \(L-J\ge0\) before each update. Write \(f=b-m+4\), so \(2m-4\le f\le6m-15\).

For \(p\ge3\) one Pascal expansion of the B jump gives multipliers \((0,1,2,\ldots,2,1)\), bounded termwise from index 1 by \(P\) for the next A. For A at \(p\ge4\) use the weights \(C_x=\binom{f+2p-3}{p-x}\) two steps later. Two expansions give multipliers beginning \(1,3\), at most 4 inside, and 1 at the last index \(m-1\). The combined maxima of B in the same round and A in the next have multiplier \(2m-5\) on \(C_1\) and at least \(2m-5\) on each of \(C_2,\ldots,C_{m-2}\). Since \(C_{m-1}\le C_{m-2}\), it suffices that
\[
 C_0/C_1=1+(b-m+2)/p\le1+(6m-17)/p\le2m-8.
\]
This holds for \(m\ge10,\ p\ge4\) or \(m\ge6,\ p\ge7\).

**First three rounds for \(m\ge10\).** Section 5 gives initial tail length at least \((2m-6)(b+2)\), already above both first-round jumps \(f+1,f+2\). Denote the length bound after round one by
\[
 L_1=(2m-6)(f+m-2)+(m-1)f+4m-10 .
\]
In round two the B jump is \(\binom{f+3}2+1\) and its maximum contribution \(B_2\) already exceeds the difference \(f+3\) between the A and B jumps. In round three only A needs checking. Write
\[
\begin{aligned}
 B_2&=\binom{f+2}2+(m-2)(f+2)+2m-7,\\
 A_2&=(m-2)\binom{f+3}2+2(m-3)(f+3)+3(m-4),\\
 B_3&=(m-3)\binom{f+4}2+2(m-4)(f+4)+3(m-5),\\
 H_2&=L_1-\binom{f+3}2-1,\qquad
 H_3=L_1+B_2+A_2+B_3-\binom{f+6}3-f-6 .
\end{aligned}
\]
We need \(H_2,H_3\ge0\). Their second derivatives in \(f\) are respectively \(-1,2m-4-(f+5)\), both negative, so checking the endpoints suffices. The table gives coefficients in the basis \(\binom{m-8}{j}\) from \(j=0\) through 3. Successive differences of four consecutive values verify them.

| \(f\) | \(H_2\) | \(H_3\) |
|:---|:---|:---|
| \(2m-4\) | 180, 73, 12, 0 | 1165, 589, 152, 16 |
| \(6m-15\) | 12, 16, 4, 0 | 66, 113, 28, 0 |

**Remaining small blocks.** For \(6\le m\le9\) use the actual tail length from Section 5 in this recurrence. Each cell gives the minimum corresponding \(L-J\) over \(3m-8\le b\le7m-19\), first B then A. Only the prefix \(p\le h-2\) is needed.

| \(m\) | \(p=1\) | 2 | 3 | 4 | 5 | 6 |
|---:|:---|:---|:---|:---|:---|:---|
| 6 | 73, 84 | 80, 159 | 439, 23 | 1992, 1588 | 10339, 11515 | 52111, 61342 |
| 7 | 121, 135 | 127, 251 | 740, 108 | 3861, 4404 | 22276, 27786 | 122102, 160329 |
| 8 | 181, 198 | 167, 363 | 1139, 221 | 6681, 8107 | 42183, 55703 | 248797, 344749 |
| 9 | 253, 273 | 211, 495 | 1648, 362 | 10715, 13511 | 73305, 100198 | 462068, 661147 |

For \(m=7,\ b=31,32\) also use the first \(\min(h,6)\) small losses from Section 5. For \(h=3,4,5,\ h\ge6\) respectively take comparisons through \(p\le\min(h-2,6)\). The minimum margins over both \(b\) values are \(366,272,47,146\) respectively. For \(p\ge7\) we still have \(1+(b-5)/p\le6=2m-8\). Thus \(m=7\) extends separately through \(b=32\).

## 4. From five- and six-point calculations to losses at every order

Assume \(3\le m\le5,\ 0\le b\le22\). Write \(W_a=\binom{2a+b}{a}\), in particular \(W_{-1}=0\). First suppose \(h\ge4\). Each pair inserts a left endpoint then a right endpoint at steps \(2s,2s+1\) with \(3\le s\le h\). If \(b=0\) the last pair uses only the left step. Write
\[
 a=h-s,\quad W=W_a,\quad V=W_{a+1},\quad X=V-3W .
\]

**First seven points.** Fix \(B=\{0,1,2,x,y\}\), take \(l<0\) as point six and write \(C=B\cup\{l\}\). Take \(z_0=x+y-l+3-c,\ c=0,1,2\) as point seven. Here \(D_3=x+y-l+2,\ D_2=x+y-l\). Orders three and four each lose \(c\), contributing \(cW_{h-3}\). This follows directly from the middle three points \(0,1,2\). Below put \(V=W_{h-2},W=W_{h-3}\).

* For \(m=3\) we have \(U(3)-U(4)=V\). Take \((x,y,l)=(4,7,-7)\). Steps four through six contribute zero.
* For \(m=4\) we have \(U(4)-U(5)=2V\). Take \((3,6,-7)\) or \((3,5,-6)\). The combined contributions of steps five and six are \(0,V\) respectively.
* For \(m=5\) we have \(U(5)-U(6)=3V-2W\). Take \((x,y)=(3,4)\). The sixth points \(l=-5,-4,-3,-2,-1\) contribute \(0,W,V,2V-W,3V-2W\) respectively.

These values follow from the identity in Section 1 or direct enumeration of \(B\). Covering \(0,\ldots,V-2W-1\) from step eight onward suffices in all three cases. Indeed \(V\ge3W\), so including \(0,W,2W\) from step seven covers \(0,\ldots,V-1\). The earlier six steps have spacings at most \(V\).

**Transferring a small-set insertion to a larger set.** Let the current set consist of a middle set \(K\) with \(i\) outside points on each side. Translate so the upper points are positive and the lower points negative. Let \(P\) be the upper sum minus the lower sum and \(\lambda\) the least absolute value of an outside point. Given \(v>\max K\), if
\[
 v+\lambda>\sum_{u\in K}|u|,
\]
then the loss polynomial for inserting \(P+v\) equals the loss polynomial on \(K\) alone for insertion of \(v\) multiplied by \(z^i\). Indeed a coincidence requires two old subsets with sum difference \(P+v\) and size difference 1. Unless all outside signs are optimal, the inside must contribute at least \(v+\lambda\), which is impossible. Thus each side has \(i\) fixed outside points. Removing them gives a bijection on intersection elements, counting distinct sums. Reflect first for a left step.

Now \(s\ge4,\ i=s-3\). Before each left step \(B\) has \(i\) points on either side. Before each right step \(C\) likewise has \(i\) points on either side. Use the following choices, with local points shown before translation.

* For a left step choose \(-t,\ 1\le t\le y+2\) on \(B\). The actual point is \(-P-t\). Under \(u\mapsto2-u\) the internal absolute values sum to \(x+y-1\), the local point becomes \(2+t\) and the least outside absolute value is at least \(\min(2-l,z_0-2)\). Substitution of the eight openings leaves possible equality only for \((x,y,l,t)=(3,4,-1,1)\). The inside is then \(\{-2,-1,0,1,2\}\). Reaching absolute sum 6 requires the sizes of the two internal subsets to differ by at most 1. The only outside omission possible is the positive point 3, requiring internal size difference 2, a contradiction.
* For a right step choose \(v=y+1,\ldots,x+y-l+3\) on \(C\). The actual point is \(P+v\). The internal absolute values sum to \(x+y-l+3\). Positive outside points are at least \(z_0\) and negative ones have absolute value at least \(z_0\) since point eight has absolute value \(z_0-l+t\). Thus the strict inequality holds.

Each actual point lies outside the old set, preserving the outside bounds. In particular the choices from step eight onwards are independent.

**Local table.** For a left step write \(p,q\) for the second- and third-order overlaps when inserting \(-t\) into \(B\). For a right step inserting \(v\) into \(C\) write \(p',q'\). Complement symmetry gives sequences \((p,q,p)\) and \((p',q',q',p')\) over the possible nonzero range. Multiply by \(z^i\) and take coefficients as in Section 1 to get the combined contribution
\[
 p(V-2W)+qW+p'(V-3W)+q'W
 =dX+eW,\qquad d=p+p',\quad e=p+q+q'.
\]
For example the coefficient of \(p\) in the left step comes from \(\binom{2a+b}{a+1}+\binom{2a+b}{a-1}=V-2W\).

Each column fixes \(d\) and each cell is the closed interval of available \(e\). To check it, list one-, two- and three-term sums for the five- and six-point sets, compute \(E_j=|S_j\cap(v+S_{j-1})|\) and add the ordered pairs for the two steps. In `scripts/check_central.py` these operations are implemented by `local_moves` and `pair_moves`.

| \((x,y,l)\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|:---|:---|:---|:---|:---|:---|:---|:---|:---|
| \(4,7,-7\) | 0–4 | 3–7 | 6–10 | 9–13 | 12–15 | 15–17 | 18–19 | |
| \(3,6,-7\) | 0–3 | 3–7 | 6–11 | 8–13 | 11–15 | 15–16 | 17–18 | |
| \(3,5,-6\) | 0–3 | 3–7 | 6–10 | 8–12 | 11–14 | 14–15 | 16–17 | |
| \(3,4,-5\) | 0–3 | 3–7 | 5–9 | 7–11 | 10–13 | 13–14 | 15–16 | |
| \(3,4,-4\) | 0–3 | 3–7 | 5–9 | 7–11 | 9–13 | 12–14 | 14–15 | 16 |
| \(3,4,-3\) | 0–3 | 3–6 | 5–8 | 7–10 | 8–12 | 11–13 | 13–14 | 15 |
| \(3,4,-2\) | 0–3 | 3–5 | 5–7 | 6–9 | 7–11 | 10–12 | 12–13 | 14 |
| \(3,4,-1\) | 0–3 | 3–5 | 4–7 | 5–9 | 6–10 | 9–11 | 11–12 | 13 |

For \(X\ge0\) each row admits a path from \((0,0)\) to the maximum in the rightmost column, increasing each of \(d,e\) by 0 or 1 per step. Indeed each next lower endpoint is at least the current lower endpoint and at most one above the current upper endpoint. Thus the largest jump is at most \(X+W=V-2W\) and the total contribution reaches at least
\[
 \min(6X+16W,7X+13W)=\min(6V-2W,7V-8W).
\]
For \(x=4\) the first row gives the larger \(6X+19W=6V+W\). If \(b=a=0\) only the left step occurs, and the middle losses computed directly on \(B\) include \(0,1,2\).

## 5. A tail of right insertions only

The extension in Section 3 and the construction for \(b\ge1\) in Section 4 switch to right insertions alone when 0 is in position \(h-1\). Just before insertion let \(M\) be the consecutive segment of the ordered list from 0 through the smallest point \(u\) selected in the largest \(h\)-term sum, namely indices \(h-1\) through \(n-h\). Initially \(M=I_{m-1}\) in Section 3 or \(M=(0,1,2,x)\) in Section 4. Each later step adds one more point on the right to the segment. Put \(\mathcal V=S_{h-1}(A)-\mu_h\) and choose
\[
 D_{h-1}+\epsilon,\qquad 0\le\epsilon\le u
\]
The loss at order \(h\) is then
\[
 c_M(\epsilon)=\#\{v\in M:v\ge\epsilon,\ v-\epsilon\in\mathcal V\}.
\]
Indeed \(D_h-D_{h-1}=u\). Consider only distances at most \(h\) below the largest \(u\)-term sum. They are exactly \(u-v,\ v\in M\). For \(M=[0,u]\) these exhaust all possible distances. In Section 4 if \(u=x=4\) then replacing \(y=7\) loses at least 5. Otherwise the immediate successor of \(u\) is at least \(u\) plus its predecessor, so replacing this successor or a larger point loses at least \(u\). Equality in distance is already realized by replacing \(u\) with 0. This growth condition need only be checked from the second right outside point in Section 3 and from \(z_0\) in Section 4. Each is at least the current \(D_2\) and the old minimum is nonpositive. For a right step in Section 4 with \(i=1\) use \(v>y\). For \(i\ge2\) the upper outside points already include the largest two. The downward and upward distances must sum to \(u-\epsilon\), giving the formula.

If \(\epsilon=0\) then every \(v\) can replace 0, hence \(c_M(0)=|M|=n-2h+2\). One additional overlap at order \(h-1\) gives total contribution exactly \(W_1=b+2\). For \(\epsilon>0\) there is no lower-order overlap. After a right insertion \(\mathcal V\) stays unchanged through the old \(u\) because the new point exceeds \(u\) and the replaced point is nonpositive. Thus for fixed positive \(\epsilon\) the value \(c_M(\epsilon)\) increases by 0 or 1 per step.

**Tail for Section 3.** The first two values of \(M\) are \(I_{m-1},I_m\) respectively. For \(M=[0,u]\) taking \(1\le\epsilon\le u\) gives every loss \(1,\ldots,u\), and zero is also available. At step three take \(\epsilon=1\) to get \(m-1\) or \(m\) by monotonicity, with 0 and 1 also available. The required segments \(M\) for these steps contain at most \(m+1\) points already present before the tail starts. Joining increases the covered upper endpoint successively by \(m-2,m-1,m-1\).

Set \(f=b-m+4\) and let \(r=0,\ldots,f\) steps contribute \(b+2\) each. Of the remaining \(u'=f-r\) steps use the small losses above for the first \(t=\min(3,u')\) and choose 0 or 1 elsewhere. The length of the initial contiguous segment of the union of the following integer intervals gives the starting value \(L\) in Section 3.
\[
 [r(b+2),\,r(b+2)+u'-t+t(m-1)-\mathbf1_{t>0}].
\]
For example \(m=6,b=22\) gives \(f=20\) and initial length \(L=239\).

For \(2m-4\le f\le6m-15\) take \(0\le r\le2m-7\), giving \(u'\ge3\). Each interval has length \(b+2m-2-r\ge b+2\), hence \(L\ge(2m-6)(b+2)\). In the separate cases \(m=7,\ b=31,32\) replace \(t\) by \(\min(6,h,u')\). The first \(h\) steps need at most \(m+h-2\) points starting at 0, already present at the start of the tail. Continue with \(\epsilon=1\). At step \(j\ge3\) the loss lies between \(m-1\) and \(m+j-3\), with 0 and 1 also available. Thus it joins the interval starting at zero from the first \(j-1\) steps, of length at least \((j-1)(m-1)\).

**Tail for Section 4.** Suppose \(t\le h\). All segments \(M\) needed for the first \(t\) steps are present after step \(2h+1\) since there are already \(h+3\) points starting at 0. Thus the small losses are independent. The first \(t\) steps cover \([0,G_x(t)]\) where
\[
 G_3(t)=3t,\qquad G_4(t)=3t-\min(2,t).
\]

* For \(x=3\) the first step gives \(0,1,2,3\). Thereafter \(\epsilon=1\) gives a value between 3 and \(j+2\) at step \(j\). Together with 0 or 1 this suffices by induction.
* For \(x=4\) take \(\epsilon=2\) at the first step to obtain 2. Keeping 2 at the second gives at least 2 and at most 3. At step three \(u=z_0\). Take \(\epsilon=z_0-x-y+l\in\{1,2,3\}\). Exactly two pairs in \(0,1,2,4,7\) have that difference. Replacing \(l,0\) by \(x,y\) also gives distance \(z_0-\epsilon\), hence \(c_M(\epsilon)\ge3\). Keep this \(\epsilon\) thereafter. At step \(j\ge3\) we have \(3\le c_M(\epsilon)\le j+2\), with the upper bound from the size of \(M\) after removing 0. The largest jump is at most \(j+1\le G_4(j-1)+1\), sufficient for joining.

Take \(r=0,\ldots,b-1\). Reserve \(r\) steps for \(\epsilon=0\). Of the remaining \(u'=b-1-r\) steps use the previous choices for the first \(t=\min(5,h,u')\) (replacing 5 by 6 for \(b\ge20\)) and take 0 or 1 elsewhere. The attainable interval is
\[
 [r(b+2),\,r(b+2)+u'-t+G_x(t)].
\]
Let \(L_0\) be the length of the initial contiguous segment of the union of these integer intervals. For \(b=0\) put \(L_0=1\).

## 6. Joining the remaining pairs

First take \(0\le b\le19\). Suppose before processing \(a\) we have a contiguous interval of length \(L_a\) starting at zero. Note that
\[
 \frac{W_{a+1}}{W_a}=4+\frac{(b+1)(b-2)-2a}{(a+1)(a+b+1)}\ge3
 \qquad (a\ge0,\ a+b>0).
\]
Thus \(X\ge0\) and by Section 4 it suffices that
\[
 L_a\ge J_a:=\max(W_a,W_{a+1}-2W_a),\qquad
 L_{a+1}=L_a+
 \begin{cases}
 \min(6V-2W,7V-8W)&x=3,\\
 6V+W&x=4.
 \end{cases}
\]
The exception is \(a=b=0\), where we set \(L_1=3\) directly. The left number in each cell is the smallest \(L_a\) among openings needing this comparison. The right is \(J_a\). To check the table compute four recurrences for \(x=3,4\) and \(h=4,\ h\ge5\) separately and take the minimum in each column. For \(h=4\) only the first two columns are needed. For \(h\ge5\) the initial value is independent of \(h\).

| \(b\) | \(a=0\) | \(a=1\) | \(a=2\) | \(a=3\) |
|---:|---:|---:|---:|---:|
| 0 | 1 / 1 | 3 / 2 | 29 / 8 | 121 / 30 |
| 1 | 1 / 1 | 14 / 4 | 60 / 15 | 225 / 56 |
| 2 | 3 / 2 | 25 / 7 | 98 / 26 | 370 / 98 |
| 3 | 8 / 3 | 36 / 11 | 143 / 42 | 563 / 162 |
| 4 | 11 / 4 | 48 / 16 | 198 / 64 | 814 / 255 |
| 5 | 19 / 5 | 62 / 22 | 261 / 93 | 1128 / 385 |
| 6 | 29 / 6 | 77 / 29 | 328 / 130 | 1508 / 561 |
| 7 | 35 / 7 | 90 / 37 | 407 / 176 | 1969 / 793 |
| 8 | 48 / 8 | 109 / 46 | 491 / 232 | 2511 / 1092 |
| 9 | 63 / 9 | 129 / 56 | 575 / 299 | 3136 / 1470 |
| 10 | 71 / 10 | 144 / 67 | 674 / 378 | 3852 / 1940 |
| 11 | 77 / 11 | 156 / 79 | 781 / 470 | 4651 / 2516 |
| 12 | 83 / 12 | 168 / 92 | 885 / 576 | 5541 / 3213 |
| 13 | 89 / 13 | 180 / 106 | 1007 / 697 | 6549 / 4047 |
| 14 | 95 / 14 | 192 / 121 | 1137 / 834 | 7671 / 5035 |
| 15 | 101 / 15 | 204 / 137 | 1261 / 988 | 8899 / 6195 |
| 16 | 107 / 16 | 216 / 154 | 1389 / 1160 | 10249 / 7546 |
| 17 | 113 / 17 | 228 / 172 | 1523 / 1351 | 11729 / 9108 |
| 18 | 119 / 18 | 240 / 191 | 1663 / 1562 | 13345 / 10902 |
| 19 | 125 / 19 | 252 / 211 | 1809 / 1794 | 15103 / 12950 |

For \(a\ge3\) put \(j=a+1\ge4\). In the ratio formula the positive correction increases with \(b\) for fixed \(j\) and decreases with \(j\) for fixed \(b\). Its maximum occurs at \(b=19,j=4\). Thus \(W_{a+2}/W_{a+1}\le4+332/120<7\). Also \(V/W\ge4-2/(a+1)\ge7/2\), with the first lower bound attained at \(b=0\). If \(L_a\ge J_a\) then
\[
 L_{a+1}\ge V-2W+\min(6V-2W,7V-8W)
 \ge \tfrac{36}{7}V>5V\ge J_{a+1}.
\]
This closes the induction. Use the two steps of Section 4 only for \(0\le a\le h-4\). The length available after step seven is \(L_{h-3}\ge W_{h-2}-2W_{h-3}\), exactly the estimate needed for the first seven points of Section 4.

**Small orders.** This argument applies for all \(0\le b\le22\). For \(h=3,\ b\ge1\) take \(0,1,2\) at step seven and 0 or 1 at each of the remaining \(b-1\) steps to cover through \(b+1=W_1-1\). If \(h=3,\ b=0\), step six for \(m=5\) already covers \(0,\ldots,4\). For \(m=3,4\) at most 1 remains after step five. When 1 remains change \(l\) to \(-8,-y\) respectively. For \(h=2\) only zero loss is needed for \(m=3\). For \(m=4\) take 6 or 5 as point five. For \(m=5\) take \(-5,-3,-2\) as point six. These fill the respective new deficits, followed by free points.

## 7. The first four levels for excesses 20–22

Suppose \(20\le b\le22,\ h\ge4\). Retain the contiguous prefix at each level and give the sixth point one further choice when \(h=5,6\).

**Three additional openings.** Use these only for \(h=5,6\) and write \(W=W_{h-3},V=W_{h-2}\). For \(m=3,4\) the remainder after steps four and five is below \(V\). If below \(W\) keep \(l\) from Section 4. Otherwise replace \((4,7,-7),(3,6,-7),(3,5,-6)\) respectively by \((4,7,-8),(3,6,-6),(3,5,-5)\) to contribute exactly \(W\) more. For \(l=-8\) we may also take \(z_0=18=x+y-l-1\) as point seven. The second- and third-order overlaps on \(C\) are then \(0,3\), giving the extra choice \(3W\).

These openings satisfy the outside-point inequalities of Section 4. In particular for \(z_0=18\) the right step satisfies \(v+\lambda\ge8+18>22=\sum_{u\in C}|u|\) and \(z_0\ge x+y\), preserving the growth required in Section 5. For the third small loss in Section 5 use \(\epsilon=1\). Replacing \(l,0\) with \(2,y\) gives distance \(z_0-1\). Add three rows to the local table of Section 4. The three values in braces are discrete choices.

| \((x,y,l)\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|:---|:---|:---|:---|:---|:---|:---|:---|:---|
| \(4,7,-8\) | 0–4 | 3–7 | 6–10 | 8–12 | 11–15 | \(\{14,15,17\}\) | 17 | |
| \(3,6,-6\) | 0–3 | 3–7 | 6–11 | 8–13 | 9–15 | 12–16 | 16–17 | 18 |
| \(3,5,-5\) | 0–3 | 3–7 | 6–10 | 8–12 | 9–14 | 12–15 | 15–16 | 17 |

**Finite comparisons.** Fix an opening and start with \(L_0\) from Section 5. For \(a=0,\ldots,\min(h-4,3)\) in succession sort the entries \(d(W_{a+1}-3W_a)+eW_a\) of this row in increasing order. Take the longest prefix starting at zero with adjacent differences at most \(L_a\). Set \(L_{a+1}\) equal to \(L_a\) plus the prefix maximum. This applies the interval argument of Section 1 directly. Large jumps later in the row still allow use of earlier digits.

Put \(j=\min(h-3,4),\ W=W_j,\ V=W_{j+1}\). The table gives the minimum of \(L_j\) minus the required length over all applicable openings. Each cell needs at most four such sorts. In `scripts/check_central.py` the function `check_short` checks this rule.

| \(b\) | \(h=4\) | \(h=5\) | \(h=6\) | \(h\ge7\) |
|---:|---:|---:|---:|---:|
| 20 | 32 | 349 | 5482 | 12948 |
| 21 | 22 | 273 | 5443 | 9911 |
| 22 | 11 | 181 | 2659 | 5569 |

* For \(h=4\) or \(h\ge7\) use the original eight rows and required length \(V-2W\). For \(h=4\) this completes the first seven points. For \(h\ge7\) the tail uses small losses only at the first six steps, so the fourth comparison is independent of \(h\). For \(a\ge4\) we have \(W_{a+2}/W_{a+1}\le4+450/168<7\). The induction of Section 6 handles all later levels.
* For \(h=5,6\) the original openings for \(m=3,4\) and the opening \(m=5,l=-5\) require only length \(W\) because the next choice at point six adds \(W\). For other openings the remainder after step six is below \(V-W\). This includes \(m=5\) since point six takes the largest affordable contribution and adjacent gaps are at most \(V-W\). Point seven contributes \(0,W,2W\), with \(3W\) also available for \(l=-8\). Thus length \(V-3W\) suffices, or just \(V-4W\) for \(l=-8\). All these lengths are at least \(W\).

Together with Section 3 this proves the proposition for \(b\le22\).

## 8. Seven- and eight-point cores for excesses 23–32

Here a finite calculation handles \(23\le b\le32,\ 3\le m\le6\). For \(h=2,3\) and \(m\le5\) use the small orders of Section 6. For \(m=6\) order two uses the first step, and order three needs only \(p=1\) of Section 3. The tail using 0 and 1 alone has length \(f+1\), enough to join B, whose maximum suffices to join A. Assume \(h\ge4\) hereafter.

**Nine-point openings.** Write \(\|K\|=\sum_{v\in K}|v|\). Choose the seven-point set \(K=(l,0,1,2,x,y,w)\) by the following rules.

* For \(3\le m\le5\) use the original openings for \(m\) from Section 4, taking \(w=x+y-l+d,\ d=1,2,3\) in each row. This gives 3, 6 and 15 seven-point sets respectively.
* For \(m=6\) use \(K=(l,0,1,2,3,4,5),\ -7\le l\le-2\). Only for \(h\le12\) also allow \(K=(-1,0,1,2,3,4,w),\ 5\le w\le13\). The latter contain \([-1,4]\). Translate the entire set by 1 at the end if necessary.

Points eight and nine, \(u\) and \(v\), satisfy
\[
 -\|K\|-1\le u<l,\quad C=K\cup\{u\},\qquad
 w+y\le v\le\|C\|+1 .
\]
For \(h\ge5\) require also \(v\ge\|C\|-w\). For \(h\ge7\) use only \(u=-\|K\|-1\) and for \(h\ge13\) further fix \(v=\|C\|+1\). Both fixed choices give zero loss at their respective steps. Write \(A_9=C\cup\{v\}\). The initial contribution is
\[
 D=U(m)-[z^h]F_{A_9}(z)(1+z)^{k-9}.
\]

**Three local loss coefficients.** At steps \(2s,2s+1\) with \(5\le s\le h\) put \(i=s-4,\ a=h-s\). For the left step on \(K\) choose local point \(q\) and for the right step on \(C\) choose \(r\) subject to
\[
 -\|K\|-1\le q<l,\qquad -q-u>\|K\|,\qquad
 w<r\le\|C\|+1 .
\]
The actual insertions are \(q-P,r+P'\). At each step the corresponding \(P,P'\) are the sum of the \(i\) upper outside points minus the sum of the \(i\) lower ones. Before the left step the least outside absolute value is \(-u\) since \(v\ge\|C\|-w\ge-u\). Before the right step it is \(v\) since point ten already has absolute value greater than \(v\). Thus \(-q-u>\|K\|\) and \(r+v>\|C\|\) give exactly the outside conditions of Section 4. Every step expands the outside range, so the local losses are multiplied exactly by \(z^i\) and the choices are independent.

For local steps \(n=8,9\) expand the loss polynomial by complement symmetry as
\[
 E(z)=\sum_{j=2}^4 g_j z^j(1+z)^{n-2j},\qquad
 g_j=E_j-\sum_{t=2}^{j-1}g_t\binom{n-2t}{j-t}.
\]
Both sides agree coefficientwise in the lower half and are symmetric about \(n/2\). Here \(g_j\) may be negative. Add componentwise over the two steps to obtain \(G=(G_2,G_3,G_4)\). Coefficient extraction as in Section 1 gives the final contribution of the pair
\[
 F_a(G)=G_2 W_{a+2}+G_3 W_{a+1}+G_4 W_a.
\]
The function `local_coefficients` enumerates only local sums of at most four terms. The function `wide_pairs` adds the tables. The same expansion gives the contribution of point nine to \(D\) by taking \(i=0,\ a=h-4\).

**Tail.** After step \(2h+1\), zero remains in position \(h-1\). Use the \(b-1\) steps of Section 5. Here \(v\ge w+y\), the right point at step eleven exceeds \(v+w\) and later right steps include the two largest points in the outside sum. The case \(w<y+x\) is possible only in openings for \(m=6\), where the points from 0 through \(y=4\) already form an interval. Thus the proof for \(c_M\) in Section 5 still applies. Compute small losses for the first \(t=\min(h,6,b-1-r_0)\) steps as there, reserving \(r_0\) steps for full contributions of \(b+2\). For \(y=4\) use increment bounds of 3 initially and 4 thereafter. Step two already gives \(0,1,2,3,4\). Subsequently \(\epsilon=1\) gives a loss between 4 and \(j+2\), which still joins the first \(j-1\) steps.

**Finite verification.** Take the initial tail length \(L_0\) from Section 5. For \(a=0,\ldots,h-5\) perform the following steps.

1. Sort \(F_a(G)\) and take the longest prefix starting at zero with adjacent gaps at most \(L_a\). Let its maximum be \(d_a\).
2. Set \(L_{a+1}=L_a+d_a\).

Thus the opening realizes at least every integer deficit in \([D,D+L_{h-4})\). For \(4\le h\le12\) the functions `wide_bands` and `check_wide` check \(9\cdot10\cdot4=360\) parameter choices individually. Omit openings whose contribution after step eight already reaches \(U(m)-U(m+1)\), then sort by \(D\). Start at \(R=0\) and whenever \(D\le R\) set \(R=\max(R,D+L_{h-4})\). Require reaching \(U(m)-U(m+1)\) before the first gap. For each \(h\), scanning to the first gap or the end gives the following minima of \(R-(U(m)-U(m+1))\) over all \(b,m\).
\[
 816,\ 4580,\ 18494,\ 193849,\ 1544320,\ 10881923,\ 70181295,\ 423254686,\ 2421679520 .
\]

**Arbitrarily large orders.** For \(h\ge13\) the 30 fixed seven-point sets and 10 values of \(b\) give tail and local tables independent of \(h\). The function `check_wide` uses nine iterations to check all 300 starting cases
\[
 L_9\ge W_{11}-2W_{10}.
\]
Suppose \(a\ge9,\ L_a\ge W_{a+2}-2W_{a+1}\) and put \(X=W_{a+1}/W_a,\ Y=W_{a+2}/W_{a+1}\). The ratio formula in Section 6 gives \(3.9\le X,Y\le7\) and \(W_{a+3}/W_{a+2}<6\). The negative correction has magnitude at most \(2/(a+b+1)\). The positive corrections are bounded by \(990/(10\cdot42)\) and \(990/(12\cdot44)\) respectively, using monotonicity in \(b\).

Visit the triples in lexicographic order starting at zero. Put \(f(G)=G_2XY+G_3X+G_4\). The function `check_ladder` verifies that each increase is at most \(XY-2X\) until one entry satisfies \(f(G)\ge4XY\) throughout the rectangle. Only the four corners need checking because every difference is affine in each variable separately. The code multiplies by 100 and checks with integers. Numerical decreases in lexicographic order merely return to the interval already covered. Hence
\[
 L_{a+1}\ge L_a+4W_{a+2}\ge W_{a+3}-2W_{a+2}.
\]
This proves \(L_{h-4}\ge W_{h-2}-2W_{h-3}\). For \(m=3,4,5\) the first seven points in Section 4 finish the argument. For \(m=6\) move the left outside point of \(I_6\) from \(-7\) to \(-1\), going from zero loss to \(U(6)-U(7)\) with jumps at most
\[
 \sum_{j=2}^5\binom{k-7}{h-j}=W_{h-2}-2W_{h-3}.
\]
The endpoint \(-1\) itself is unnecessary. Together with \(m\ge7\) in Section 3 this completes the proposition.

## 9. Checks and boundary cases

The command `python3 scripts/check_central.py --example 35 6 1525209 --block 5` gives an integer set directly. For each target use the longest block allowed by its upper bound. The command `python3 scripts/check_central.py --limit 19 --bounds 90 --boundary` checks 2811 actual insertion combinations from Sections 4 and 7 with the corresponding last four small losses, the 360 intervals and 300 induction seeds of Section 8, and eight recurrences from `BATCH.md`. It also independently recomputes 554213 targets for \(2\le h\le k/2,\ k\le19\), checks 103513 long-block parameters through \(k=90\) and checks the five- and six-point core recurrences through \(a=90\).

The option `--boundary` additionally enumerates all subset sums directly for 1871 examples. For 1242 larger examples `recount` removes the point of largest absolute value repeatedly until the coordinate span is at most 100000, then recomputes the small-set counts by bitsets. On restoring each point it enumerates subset sums only where the two sumsets can intersect and uses the union formula order by order, independently of the local loss table. Recounting samples helps catch errors. The finite interval checks in Section 8 form part of the proposed proof.

For example at \(b=23,\ h=6,\ (x,y,l)=(3,4,-5)\) the estimate of Section 7 gives \(L_3=3556<W_3=3654\). Section 8 covers this case, including \(U_6(5,30)-3556=1525209\). For larger excesses `BATCH.md` extends alternating insertion to unequal outside counts on the two sides.

## 10. A shorter formalized proof

Run `lake build RestrictedSums.CentralSpectrum` to check Sections 10–12. Put \(b=k-2H\) with \(H=\min(h,k-h)\). The theorem `central_spectrum` allows any prescribed block for \(b\le32\), and `central_unrestricted` gives the version without a prescribed block. At order \(H\), `long_spectrum` covers \(m\ge4,\ b\le2m-5\) and `wide_spectrum` covers \(m\ge5,\ b\le\max(10,3m-7)\), also giving order \(k-H\). These results allow every set size and block origin.

**Long blocks.** The file `BlockEdges.lean` records left intervals for the set and its reflection \(x\mapsto m-1-x\). In `BlockOverlap.lean`, `Edges.insertion` intersects two intervals to give the all-order formula of Section 3. In `BlockSchedule.lean`, `block_interval` proves gapless coverage of deficits when each jump is no larger than the interval length available later. This admits any tail valid uniformly for the fixed sets in question.

The files `BlockJumps.lean` and `LongBlock.lean` use a two-step estimate. The A jump is at most the next B peak. Thus the available length starting at A is at least its own peak plus its jump plus 1. The last step has only its peak plus 1 and needs separate treatment. For B with at least two successors use \(N,p,C_x\) from Section 3. After Pascal expansion its jump has interior coefficients 2, covered by the next A peak, with \(m-4\) extra copies available in the first interior position. The A jump also includes \(C_1+C_{m-2}\). Thus it suffices that
\[
 C_0+C_{m-1}\le (m-3)C_1+C_{m-2}+1 .
\]
The right boundary follows from \(C_{m-1}\le C_{m-2}\). On the left calculate directly for \(p=0,1\) and for \(p\ge2\) use \(N-p+1\le p+m-3\le(m-3)p\), whose last inequality requires \(m\ge5\). For \(m=4,b\le2\) we have \(N-p+1\le p\). Only \(m=4,b=3\) remains, giving \(N=2p\). Check \(p\le2\) directly. For \(p\ge3\) we have
\[
 (p-1)p(p+3)(C_1+C_2-C_0-C_3)
   =(4(p-3)^2+14(p-3))C_2\ge0 .
\]
If \(p<0\) or \(p>N\) then \(C_0=0\). Zero displacement at the first step extends the block, so the available capacity covers every initial deficit.

**Three-point blocks.** In `CompactInterval.lean`, `compact_band` covers \(U(4)<T\le U(3)\) for \(H\ge3,\ 1\le b\le6\). Use the five-point core \(0,1,2,4,7\) containing \(I_3\) after translation. From order three, two steps with supports \(4,3\) give \(0,\ldots,7\) at each order with weights \(W_a=\binom{2a+b}a,\ a=H-j\). Since \(W_{a+1}\le8W_a\), successive division with remainder suffices for initial deficit below \(W_{H-2}\). For \(b=1\) only one step remains at the final order. Support 4 gives 0 through 3, which suffices.

**Two-level tail.** Let \(h=H\ge3\) with \(h-2\) outside points on each side and \(f=b-m+4\ge2\) positions left. In `UnitTail.lean`, `unit_finish` allows loss 0 or 1 at each remaining position for any set with at least \(2h-1\) points. Indeed for any \(j<h\) and any pair of subsets of sizes \(j,j-1\) choose two distinct points outside their union. Adding the larger to the left and the smaller to the right strictly increases the sum difference. Thus choosing \(D_h\) gives exactly one overlap at order \(h\) and zero loss below.

In `paired_tail` the first point may give zero loss or be \(D_{h-1}\). By the endpoint intervals the latter gives overlaps \(1,m-1\) at orders \(h-1,h\) respectively, with no lower loss, hence contribution \(f-1+m-1=b+2\). Continue right with the updated \(D_h+1-d\) for \(0\le d\le m-1\). Both endpoints now give all \(m\) values, producing exactly \(d\) overlaps and no lower loss. Add \(f-2\) unit positions. The later part covers \(0,\ldots,b+1\), for combined length \(2(b+2)\) across the two levels.

**Four-point blocks for \(4\le b\le6\).** The file `FourBlock.lean` writes the A and B peak sequences as \((2,2),(1,2,1)\). Start at tail length \(L_0=2(b+2)\). In round \(a\ge1\) the B jump is \(W_a-W_{a-1}\) and the A jump equals the B peak \(W_a\). We need only \(W_a-W_{a-1}\le L_{a-1}\), after which \(L_a=L_{a-1}+3W_a\). The table gives the margins for the first three comparisons.

| \(b\) | \(a=1\) | \(a=2\) | \(a=3\) |
|---:|---:|---:|---:|
| 4 | 7 | 8 | 22 |
| 5 | 8 | 6 | 14 |
| 6 | 9 | 3 | 0 |

For \(a\ge2\) the ratio formula in Section 6 gives \(3W_a\le W_{a+1}\) and \(3W_{a+2}\le14W_{a+1}\). Thus \(W_{a+2}+W_a\le5W_{a+1}\), sufficient for induction over rounds.

**Stronger long-block bound.** The file `WideBlock.lean` takes \(m\ge5,\ b\le3m-7\). Outside the earlier long-block range we have \(2\le f\le2m-3\). In addition to the A peak and jump, retain \(2(f+1)\) positions in every round. The final peak and jump are \(m-2,1\) and the tail length satisfies \(2(m+f-2)\ge m-1+2(f+1)\). The next B peak always covers the A jump. In the Pascal expansion for B the second interior coefficient \(P_1=2(m-3)\ge4\) covers two further copies of \(C_2\). With \(N=f+2p-3,\ C_j=\binom N{p-j}\) we need only
\[
 C_0\le(m-3)C_1+2C_2+2(f+1).
\]
For \(p=1\) we have \(C_0=f-1\). For \(p=2\) we have \(N=f+1\le2m-2\), hence \(C_0\le(m-1)N\). For \(p\ge3\), if \(f-2\le(m-4)p\) then \(C_0/C_1\le m-3\). Substitute the remaining \((m,f,p)=(5,6,3),(5,7,3),(5,7,4),(6,9,3)\) directly. The bound \(3m-7\) also covers \(b=7,8\) for five-point blocks.

For five-point blocks at \(b=9,10\) we have \(f=8,9\). Removing one outside point on each side and lowering the order by one preserves all peaks and jumps. Thus `capacity_drop` reduces round \(p\) to capacity at order \(p+2\) with no initial outside points. The lemma `five_start_checked` checks the capacity bound directly for \(0\le p\le6\). Thereafter \(f-2\le p\).

**Short blocks for \(7\le b\le10\).** Fix \(A\supseteq I_m\), put \(e=b-|A|\ge0\) and use a five-point core chain on \(2h+e\) separated points. In `CompactTail.lean`, `compact_extension` gives independent digit combinations
\[
 D=\sum_{a=0}^{h-3}d_a V_a,\qquad
 V_a=[z^a]F_A(z)(1+z)^{2a+e}.
\]
Measure \(D\) from the free extension bound for \(A\). For \(a\ge1\) each digit ranges over \(0,\ldots,7\). The final digit has maxima \(0,3\) for \(e=0,1\) respectively and \(7+(e-2)=e+5\) for \(e\ge2\), since after adjoining \(A\) the remaining \(e-2\) points admit `unit_finish`.

For \(A=I_3,I_4\) we have \(V_1=b+2\le e+6\) and \(V_2\le\binom{b+4}2\le8V_1\). For \(a\ge2\) the lemma `previous_weight` gives
\[
 V_{a+1}/V_a\le4+(b-2)/(a+1)+a/(a+e+1)\le8 .
\]
Joining successive digits covers the interval from zero to the maximum deficit. For a three-point block \(V_a=W_a\) suffices for all new targets. For a four-point block \(V_a=W_a-W_{a-2}\) with negative indices zero. Put \(p=h-2\). The maximum deficit is
\[
 7(W_{p-1}+W_{p-2})+b-6.
\]
For \(h\ge13\) the adjacent ratio formula gives \(8W_{p-1}\le35W_{p-2}\) and \(10W_p\le43W_{p-1}\), hence \(2W_p\le7(W_{p-1}+W_{p-2})\). This is `four_large_enough` in `CompactBands.lean`.

For \(5\le h\le12\) the file `CompactMasks.lean` takes \(A=I_4\cup E\) with
\[
 E=\varnothing,\{-2\},\{-11,-7\},\{-11,13\},\{-11,-9\},
 \{-11,-6,9\},\{-12,15\},\{-12,-8,8\}.
\]
Initialize the bitset by the last digit range. For each \(a\ge1\) shift left successively by \(V_a,2V_a,4V_a\) bits, taking the union with the previous bitset after each shift. Shift the result for each set by \(U(4)-[z^h]F_A(z)(1+z)^{2h+e}\) and take the union. The kernel checks via `four_checked` that the lowest \(2W_p\) bits are all set for all 32 parameter choices. The lemma `familyMask_sound` recovers actual sets from set bits.

For \(1\le b\le10\) combine by descending block length. For \(b=0\) use `central_of_previous` from the preceding odd size. This proof is independent of the opening tables in Sections 4–8.

## 11. An eight-point core and symmetric interval sums in Lean through \(b=23\)

Take \(h=H\ge5,\ 11\le b\le23\). Retain \(e=b-|A|\) and \(V_a\) from Section 10. Fix a nonnegative integer set \(A\) with \(|A|\le9,\ e\ge4\).

**Attainable deficits.** The file `Octet.lean` translates \(\{0,2,4,7,12,18,29,66\}\) by 1024. All subset sums are distinct. Add a free point first. At order three use support 4 for digits \(0,\ldots,6\). At each later order supports 5 and 4 give \(0,\ldots,8\) and \(0,\ldots,6\) respectively. At the last order another \(e-4\) positions each allow a unit. Thus the last digit reaches \(e+10\ge b+1=V_1-1\). For \(a\ge1\) the lemma `previous_weight` gives
\[
 \frac{V_{a+1}}{V_a}\le\frac{b+4a+2}{a+1}+\frac{a}{a+e+1}
 \le\frac{b+5a+2}{a+1}\le15 .
\]
The 15 choices per digit therefore join into an interval. Using only the capacity of the first three digits, `octet_interval` fills every deficit from zero through \(6V_{h-3}+14V_{h-4}+14V_{h-5}\).

**Propagation to every higher order.** For \(3\le m\le8,\ m+5\le b\) take \(A=I_m\cup\{m+t\}\) with \(t\ge1\). As \(t\) increases, all counts are nondecreasing. Subtract the one-step jump bound from capacity at \(t=1\). Write \(D_j\) for the coefficient difference at relative order \(j\), defined in `OctetWindow.lean` by `octetRow`. Fix \(b,m\). Going from \(h\) to \(h+1\) adds two free points. Each term is multiplied by \((1+z)^2\) and the center moves one place right, so
\[
 D'_j=D_{j-1}+2D_j+D_{j+1}.
\]
Even if individual \(D_j\) are negative, for \(S_r=\sum_{j=-r}^rD_j\) we still have
\[
 S'_0=S_0+S_1,\qquad S'_r=S_{r-1}+2S_r+S_{r+1}\quad(r\ge1).
\]
Having every \(S_r\ge0\) at the initial order guarantees \(S_0\ge0\) at the center of every later order. Checking through \(r=h+b\) suffices since larger intervals add only zeros. In `PascalWindow.lean`, `window_stable` and `windowCheck_sound` prove these steps.

**Starting orders and joins.** For \(b=11,\ldots,14\), \(15,\ldots,18\) and \(19,\ldots,23\) start at \(h=5,6,7\) respectively. The lemma `octet_windows_checked` verifies 78 starting cases and `octet_band` fills \(U(m+1)<T\le U(m)\) using the moving point and the corrections above. For orders five and six below their starting orders, `OctetSeeds.lean` checks joins between fixed sets in 84 cases. If \(m+5>b\) then \(m\ge7,\ b\le3m-7\) here and long blocks apply.

For nine-point blocks only \(b=21,22,23\) remains. The lemma `nine_start_checked` checks \(0\le p\le3\) for \(f=16,17,18\). Thereafter \(f-2\le5p\). For \(m\ge10\) we already have \(3m-7\ge23\). Descending in block length, complementing and translating gives `central_spectrum`. The theorem `covered_spectrum` adds low orders, long blocks and the sixth-order 45-point case. If \(k\le33\) and \(H\ge5\) then \(b\le23\), so `covered_thirty_three` covers every \(k\le33\).

## 12. The same family of fixed sets covers \(24\le b\le32\)

Take \(h=H\ge5\). Fix a nonnegative integer set \(A\) with \(|A|\le13\) and retain \(e=b-|A|\) and \(V_a=[z^a]F_A(z)(1+z)^{2a+e}\). Then \(e\ge11\) and \(V_1=b+2\).

**Eight-point core.** The file `BridgeDigits.lean` translates \(0,4,8,13,31,43,49,55\) by 1024. All subset sums are distinct. Insert a free point first. At order three use support 4 for \(0,\ldots,5\). Later support 5 gives \(0,5,8,12\) and adding support 4 gives all \(0,\ldots,17\). One extra step of support 3 gives 0 or 4, raising the maximum to 21.

**Last two digits.** For a remainder below \(18V_1\) choose the quotient at the penultimate order using supports 5 and 4, then use supports 5, 4 and 3 plus \(e-5\) units at the final order. The last digit reaches \(e+16\ge V_1-1\). For a remainder at least \(18V_1\) use supports 5, 4 and 3 for \(14+4=18\) at the penultimate order. The last order then uses support 4 and \(e-4\) units, reaching \(e+1\). Combining the two ranges put
\[
 R_0=18V_1+e+1,\qquad R_{j+1}=17V_{j+2}+R_j.
\]
From \(b\le32,\ |A|\le13\) we get \(V_2\le\binom{b+4}2\le R_0+1\). For \(a\ge2\) we have \(b+5a+2\le18(a+1)\) and `compact_ratio_bound` gives \(V_{a+1}\le18V_a\). Thus \(V_{j+2}\le R_j+1\) and successive digits join without gaps. The theorem `Bridge.interval` therefore guarantees all deficits from zero to \(5V_{h-3}+17V_{h-4}+17V_{h-5}\).

**Joining fixed sets.** For \(3\le m\le11\) the path `bridgePath` starts at \(I_m\) and uses successive groups of outside points from the table to form different fixed sets, ending at \(I_{m+1}\). Write \(P_A(z)=F_A(z)(1+z)^{k-|A|}\). For each adjacent pair \(A,B\) take
\[
 D_j=[z^{h+j}]\left(P_B-P_A+
 F_A\sum_{s=3}^5 c_s z^s(1+z)^{k-|A|-2s}\right),\qquad(c_3,c_4,c_5)=(5,17,17).
\]
Check all symmetric interval sums for nonnegativity at \(h=5\). The recurrence of Section 11 gives \(D_0\ge0\) at every higher order. If the target is at most the upper bound for \(B\) leave it to the later sets. Otherwise use \(A\) to fill the deficit. This allows increases between adjacent upper bounds.

**Kernel verification.** The file `BridgeCheck.lean` checks 29,682 interval sums for 873 transitions. At the initial order \(k\le42\), each nonnegative coefficient after multiplication is at most \(2^{42}\), so evaluating at \(2^{48}\) allows extraction by division by powers and taking remainders. In `BridgeWindow.lean`, `read_coeff` proves this by recursively dropping the constant term and dividing by \(z\). Then form signed weighted sums of the extracted coefficients. The theorem `Bridge.band` yields actual sets at arbitrarily high orders. The command `python3 scripts/check_octet.py` independently checks by subset enumeration and binomial convolution.

**Long blocks.** For \(m=12,\ b=30,31,32\) the lemma `twelve_start_checked` checks \(f=22,23,24\) and \(0\le p\le2\). Thereafter \(f-2\le8p\). For \(m\ge13\) we have \(3m-7\ge32\). This completes the central excesses \(0,\ldots,32\). Together with low orders `covered_forty_two` covers all \(k\le42\).

## 13. A uniform proof of the long-block extension

It remains to consider \(h=H\ge5,\ b\ge33,\ 3m-6\le b\le7m-19\), so \(m\ge8\). Keep \(p,P,Q\) from Section 3 and write \(f=b-m+4\). Then \(2m-2\le f\le6m-15\). In `SeventhBlock.lean`, `seventh_band` proves this new band. Together with `wide_band` and `central_interval` it yields the entire long-block range of `covered_spectrum`.

**Invariant near the maximum sum.** With \(a\) right outside points, for \(0\le j\le a\) put
\[
 T_j=\max S_j(A),\qquad M_j=\{v\ge0:T_j+v\in S_{j+1}(A)\}.
\]
The file `BlockSlice.lean` simultaneously maintains \(I_m\subseteq M_j\subseteq A,\ |M_j|=m+a-j\). A new negative point affects neither the maximum sums nor these differences. Inserting a right point \(y\) above all old points gives \(T'_{j+1}=y+T_j\). If \(y\ge\max S_2(A)\), remove two terms from an old \(j+2\)-term sum. The remainder is at most \(T_j\), so \(M'_{j+1}=M_j\). The first right insertion requires only \(y\ge m\) since any excess of an old pair sum over \(y\) is already in \(I_m\). When alternating, track only the right side in the original coordinates, reflecting back after a left step.

**Tail.** With \(h-2\) outside points on each side use A to realize \(0,\ldots,m-2\). From the second right step take \(j=h-1\), put \(u=\min S_{h-2}(A)\) and insert \(y=T_j-u+\epsilon\). Strict growth of the differences gives \(y>\max S_2(A)\). The translated intersection at order \(h\) is exactly
\[
 \{v\in M_j:u+v-\epsilon\in S_{h-1}(A)\}.
\]
When \(\epsilon=0\) the positive points lie outside the subset attaining \(u\), so they can be added. The block endpoint interval supplies zero. Including one overlap at the preceding order gives exactly \(b+2\). For \(\epsilon>0\) only order \(h\) has a loss. If \(M_j\) has \(e\) points beyond the block the loss is between \((m-\epsilon)_+\) and \((m-\epsilon)_++e\). Thus step two gives exactly the choices \(0,\ldots,m-1\) and step three with \(\epsilon=1\) gives \(m-1\) or \(m\).

Write the target as \(r(b+2)+d\) with \(r\le2m-7,\ 0\le d<b+2\). For a small remainder \(d<m\) use the first two steps alone. Otherwise spend \(\min(d-m,2m-3)\) on the first two steps and then use the third. Spend \(b+2\) at each of \(r\) steps. At most \(f-r-3\) further units suffice since \(f-r-3\ge2\) and \(d\le3m-4+f-r-3\). Thus the third choice may depend on the first two. The files `RightSteps.lean` and `LongTail.lean` still give initial length \((2m-6)(b+2)\).

**First three rounds.** The file `LongStart.lean` uses \(H_2,H_3\) from Section 3. Put \(x=m-8,\ y=f-2m+2,\ g=6m-15-f,\ t=2x+y\), all four nonnegative. Clearing denominators and expanding directly gives
\[
\begin{aligned}
6H_2&=12x^2+84x+72+g(3t+54),\\
6H_3&=84x^2+594x+396+g(t^2+68x+40y+390).
\end{aligned}
\]
This handles blocks of eight, nine and more points together.

**Remaining rounds.** From \(p=3\) set the minimum B displacement to 1. The A step of the next round covers the B jump. For A at \(p\ge4\) expand the jump twice by Pascal's identity. In addition to the \(C_1\) margin of Section 3 retain 9 copies at \(C_2\). Indeed the combined multiplier there over two steps is \(2(m-4)+(m-3)+2(m-3)=5m-17\) and the jump multiplier is at most 4. We need only
\[
 C_0\le(2m-8)C_1+9C_2,\qquad C_j=\binom{f+2p-3}{p-j}.
\]
The first term alone can fail only for \(p=4,\ m=8,9\). For eight points \(4C_0\le35C_1,\ 3C_1\le36C_2\) and for nine \(4C_0\le41C_1,\ 3C_1\le42C_2\). Thus `double_left` and `double_jump` require no small-block tables. Work backwards to the first A, whose peak is still \(U(m)-U(m+1)\).
