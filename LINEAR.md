# A linear threshold for the restricted sumset spectrum via orthogonal sign vectors

2026-12-13. This proposed proof awaits Lean verification and peer review. See `scripts/check_linear.py` for small checks. The proof itself requires no finite search.

**Proposition.** Let \(k=m+r,\ 0\le h\le k,\ H=\min(h,k-h)\). If \(k\ge384H\), then among \(k\)-element integer sets \(A\) containing \(I_m=\{0,\ldots,m-1\}\), the sizes \(|S_h(A)|\) run through
\[
 [h(k-h)+1,\ U_h(m,r)]\cap\mathbb Z,\qquad
 U_h(m,r)=[z^h]F_{I_m}(z)(1+z)^r,\quad
 F_A(z)=\sum_j |S_j(A)|z^j .
\]
Here \(S_j\) consists of sums of \(j\) distinct elements. In particular \(m=0\) gives a uniform range for Nathanson's Problem 5. We have made no attempt to optimize the constant.

We retain the moving point and the order-by-order choice of relations from `RESEARCH.md`. Several relations share basis vectors, and the actual decrease determines whether to add another point. We use the long-block result of Section 3 of `CENTRAL.md`. In Section 5 of the earlier draft, \(u\sqrt c\le4C\) and \(\sqrt c-\sqrt{c'}\ge2C/(5\sqrt c)\) give only the constant 10, leaving the claimed 5 unjustified. Here separate estimates by tag size establish the budget afresh. All vectors below admit integer encodings.

## 1. Initial deficit and weights

After complementation suppose \(2\le h\le k/2\). Smaller orders are immediate. See `RESEARCH.md` for the bounds and the reduction from long to short blocks. By Section 3 of `CENTRAL.md` only the following new targets with \(3\le m,\ 7m-19<k-2h\) remain.
\[
 U_h(m+1,r-1)<T\le U_h(m,r).
\]
Put \(q=r-1,\ K=k+3h\). Then
\[
 q\ge(6k+2h-25)/7\ge327.6h,\qquad K\le1.19q.
\]
Use a moving point to find \(B=I_m\cup\{v\}\) such that
\[
 0\le D=[z^h]F_B(z)(1+z)^q-T
 <\sum_{a=0}^{h-2}\binom qa .
\]
Fix \(B\) and vary only the \(q\) free points. Define the weight at order \(s\) by
\[
 V_s=[z^{h-s}]F_B(z)(1+z)^{q-2s}\quad(2\le s\le h),\qquad
 \rho=h/(q-2h) .
\]
In particular \(V_h=1\). An equality between sums of two disjoint \(s\)-element sets, with the other \(q-2s\) points free, has exactly \(V_s\) extensions to order \(h\).

Write \(P_j(N)=[z^j]F_B(z)(1+z)^N\), with negative indices giving zero. If \(q-2h\le N\le q,\ 1\le j\le h\) then
\[
 P_{j-1}(N)\le \frac{j}{N-j+1} P_j(N),
 \qquad jP_j(N)\le (N+m+1)P_{j-1}(N).
\]
The first inequality compares binomial coefficients termwise. For \(N=q-2s,\ j\le h-s\) below the fraction is at most \((h-s)/(q-2h)\le\rho\), and for \(N=q\) it is also at most \(\rho\). The second inequality holds for any set of \(N+m+1\) points. Choose a representation of each \(j\)-term sum, mark a point and record the sum after deletion together with the deleted point. This is injective. Apply it to the separated union of \(B\) and \(N\) free points.

Initially \(D\le 2\binom q{h-2}\le 2(1+\rho)^4V_2\le3V_2\). The second inequality splits off four factors from \((1+z)^q\) and uses adjacent coefficient ratios. For \(3\le s\le h\) let \(i=h-s,\ N=q-2s\). Then
\[
 \frac{V_{s-1}}{V_s}
 =\frac{P_{i+1}(N)+2P_i(N)+P_{i-1}(N)}{P_i(N)}
 \le\frac{k-2s}{i+1}+2+\rho\le\frac{K}{i+1}.
\]
Thus if the previous order ends with deficit below its weight, the deficit on entering order \(s\) in units of \(V_s\) is at most \(B_s=K/(h-s+1)\). This includes \(s=2\).

## 2. Sharing basis vectors

Group the orders \(s\) into ranges \(d\le s-1<2d\) with \(d\) a power of two. Give each range eight columns and create groups in each column as needed. Each group has \(2d-1\) points given by independent basis vectors \(e_1,\ldots,e_{2d-1}\), distinct across groups. A group can hold up to \(b_d=\max(1,d-1)\) additional points, called marked points.

Assign a distinct sign row to each marked point in a group. For \(d=1\) use \((1)\). For \(d\ge2\) take nonconstant rows of the Sylvester matrix, starting with \((1)\) and iterating
\[
 M\longmapsto\begin{pmatrix}M&M\\M&-M\end{pmatrix}.
\]
The rows are pairwise orthogonal with squared length \(d\), and nonconstant rows sum to zero. For a point of order \(s\) extend the row to \(s-1\) entries by appending \(+1,-1,+1,-1,\ldots\), with zero coefficients on the remaining basis vectors. Denote the vector by \(\sigma\). Its coordinate sum depends only on \(s\).

An operation chooses a fresh tag \(\omega\), an independent basis vector, and inserts \(u\ge2\) marked points of the same order of the form
\[
 \omega+\sum_{j=1}^{s-1}\sigma_j e_j .
\]
Each operation starts in the first column and cycles through all eight one point at a time. Fill the current group in each column before opening another. A group may contain points of different operations and orders. An operation may span arbitrarily many groups. The tag occupies no position. Each new basis point or marked point occupies one free position. Fill unused positions with independent basis vectors.

All points are distinct. For each element \(x\) of \(B\) use a private coordinate for the set and a common counting coordinate, giving \((x,1)\). All other points have zeros there. Give the first coordinate weight 1 and encode the others by successive powers of a sufficiently large integer base, so sums of at most \(h\) terms agree exactly when the vector sums agree. This also works with negative coordinates by choosing a base larger than any absolute coordinate of a difference of sums. Finally translate the whole set to remove the constant from the counting coordinate of \(B\) and recover \(I_m\). Translation preserves all equalities at a fixed order.

## 3. Characterizing all coincidences

Form a graph. A vertex records a count and corresponding sum from \(B\) and a subset of the other \(q\) positions, using exactly \(h\) points in all. The vertex count is always \(P_h(q)\) since equal sums within \(B\) are already identified. We describe the edges next.

Within one group temporarily ignore the tag coordinates. If two choices have identical basis coordinates, let \(\epsilon_\ell\in\{-1,0,1\}\) be the differences of the marked-point indicators. On the first \(d\) coordinates each basis point can occur at most once, so
\[
 d\sum_\ell\epsilon_\ell^2
 =\left\|\sum_\ell\epsilon_\ell\sigma_{\ell,[1,d]}\right\|_2^2
 \le d .
\]
Thus at most one marked point changes. If it does, this point and its first \(s-1\) basis points switch between two states while all other positions stay fixed.

* State \(+\) selects the marked point and all basis points with negative signs.
* State \(-\) selects only the basis points with positive signs.

Each state selects at least \(\lfloor s/2\rfloor\) points, and the two together select \(s\). For a given choice in a group at most one marked point can switch. The pattern on the first \(d\) basis points determines the sign row up to global sign, and distinct rows are orthogonal.

For two marked points with the same tag in different groups, one in state \(+\) and one in state \(-\), allow a simultaneous switch and draw an undirected edge. Each endpoint selects exactly \(s\) of these \(2s\) positions. The endpoints have equal order and sum. Conversely, vertices with equal sums have identical records for \(B\) and identical unused independent positions, and each group switches at most once. Equality of tag coordinates balances the two switch directions within each tag. Pair them and switch along edges in succession. Hence **the number of connected components is exactly the current number of sums of order \(h\)**.

Every operation preserves old edges. Even in an existing group an old edge switches only the specified marked point and its associated basis points. For a new tag let \(C\) count unordered pairs of marked points in different groups. Pairs across columns always qualify. Let \(r'\) be the remainder of \(u\) modulo 8. Column counts differ by at most one, so
\[
 \tfrac7{16}u^2-1\le\tfrac7{16}u^2-\tfrac{r'(8-r')}{16}\le C\le\binom u2 .
\]
For \(u\le8\) we have \(C=\binom u2\), giving \(C\ge u^2/3\) whenever \(u\ge3\). Each pair yields exactly \(V_s\) edges since fixing an orientation leaves all other positions free. Different pairs change different marked points and yield distinct edges. Thus the actual decrease \(E\) satisfies \(E\le C V_s\). Adding marked point number \(u+1\) creates at most \(uV_s\) edges. The actual decrease is therefore nondecreasing with increments at most \(uV_s\). For a lower bound count new edges whose endpoints have no other incident edge after insertion. Each merges two previously isolated vertices.

## 4. At least seventeen twentieths of the new edges contribute independently

Fix a new pair and consider its \(V_s\) completions. Requiring \(a\) specified additional points leaves a fraction at most \(((h-s)/(q-2h))^a\le\rho^a\) since ignoring other restrictions bounds the numerator by \(P_{h-s-a}(q-2s)\). Let \(C_t\) count all eligible pairs of order \(t\) through the current operation, including the trial insertion. Assume
\[
 C_t\le\frac{2q}{h-t+1},\qquad
 u\le 1.9\sqrt{\frac{q}{h-s+1}},\qquad u\le4\ \text{if }s=2 .
\]
Section 5 verifies these conditions simultaneously.

An endpoint can have another incident edge in only two ways.

1. The other pair uses disjoint groups and has order \(t\). It requires \(t\) specified points in either of two orientations. The original endpoints agree on these groups, giving total fraction at most \(2\sum_{t=2}^h C_t\rho^t\).
2. The other pair shares a group with the original pair. Uniqueness of the switchable marked point forces it to use the same marked point in that group, hence the same tag. Sharing both groups would give the same edge. Otherwise another marked point in a third group must be switchable. Take the union over at most \(u\) candidates and both states. For \(s=2\) each state needs one point, giving a fraction at most \(8\rho\). For \(s\ge3\) at least one state requires two specified points, giving a fraction at most \(u(h-s)(1+\rho)/(q-2h)\).

Using \(h/(h-t+1)\le t\) bounds the first contribution by
\[
 \frac{4q}{h}\sum_{t\ge2}t\rho^t\le
 \frac{12q}{h}\rho^2=\frac{12qh}{(q-2h)^2}.
\]
In both cases the second contribution is at most \(1.9(1+\rho)\sqrt{qh}/(q-2h)\). Both bounds decrease with \(q/h\ge327\). At 327 their sum is below \(0.144<3/20\). Thus
\[
 \boxed{\tfrac{17}{20} C V_s\le E\le C V_s}.
\]

## 5. Choosing operations and budgeting points

Process \(s=2,\ldots,h\) in order. Write \(c\) for the current deficit divided by \(V_s\), with \(c\le B_s\) on entry. While \(c\ge1\), open a fresh tag. Insert two points, then try one more at a time until the next would make the actual decrease exceed the deficit. The first two are in different groups and create only \(V_s\) edges, so they always fit. Let \(u\) be the final accepted count. Fix the operation, update the deficit and then decide whether to open another tag. The increment bound in Section 3 gives
\[
 0\le c'=c-E/V_s<u,\qquad c<\binom{u+1}{2}.
\]
The second inequality uses the upper bound for the rejected trial. For the accepted prefix the lower bounds in Sections 3 and 4 give
\[
 u^2\le \frac{16}7\left(\frac{20}{17}c+1\right).
\]

**Marked points at one order.** Use only estimates from Section 4 already established. With remainder \(c\) when opening a new tag, the total number of marked points subsequently accepted at this order is at most \(4\sqrt c\), including a partially completed final tag. Induct on the number of tags processed.

* For a single tag still being tested use \(c\ge17C/20\) and \(C\ge u^2/3\) directly, checking \(u=2\) separately. For a completed tag of size \(u\ge4\) we have \(C\ge3u^2/8\). Use \(\binom u2\) for \(4\le u\le8\) and the eight-column estimate for larger sizes. Since \(c'<u\),
\[
 c-c'\ge51u^2/160\ge u^2/16+(u/2)\sqrt{c'}.
\]
  The last step uses \(u\ge4\). Thus \(u+4\sqrt{c'}\le4\sqrt c\) and we can apply the inductive bound to the remaining tags.
* For \(u=2,3\) we have \(c'<u\le3\). With remainder below 3 only tags of size 2 or 3 can be accepted. Size 3 consumes at least \(51/20\) and leaves too little for another tag. Size 2 consumes at least \(17/20\) and starting a tag requires at least 1. Thus for \(c'\) in \([0,1),[1,1.85),[1.85,2.70),[2.70,3)\) the subsequent point counts are bounded respectively by \(0,2,4,6\). Write \(a\) for the corresponding left endpoint and \(v\) for the point bound. Substitution gives \(u+v\le4\sqrt{a+0.85\binom u2}\le4\sqrt c\), omitting the last interval for \(u=2\).

Now induct on trial insertions assuming the Section 4 estimates for all earlier trials. Let \(u_*\) be the tag size after the trial, testing two points together initially. The quadratic bound for accepted prefixes and \(B_s\ge387\) give
\[
 u_*\le 1.65\sqrt{B_s}+1\le1.9\sqrt{q/(h-s+1)} .
\]
At order two \(c\le3\), so a four-point tag cannot be accepted and \(u_*\le4\). Previously accepted eligible pairs at order \(s\) number at most \(20B_s/17\), since decreases summed over tags cannot exceed the entry deficit. Count the accepted prefix of the pending tag only once. A trial adds at most \(u_*\) pairs, bounding the total by
\[
 \left(\frac{20}{17}\cdot1.19+1.9/\sqrt{327}\right)q/(h-s+1)<2q/(h-s+1).
\]
Completed orders obey the same estimate and unstarted orders contribute zero. This verifies both assumptions of Section 4 for the proposed trial.

**All positions.** The first tag at each order accepts at most \(1.65\sqrt{B_s}\) points. Once completed, it leaves a remainder smaller than its size. Applying the total bound for this order shows that the accepted marked points at order \(s\) number at most
\[
 f(B_s),\qquad f(x)=1.65\sqrt x+4\sqrt{1.65}\,x^{1/4}.
\]
In a full group a marked point including its share of basis points costs \(w_d=1+(2d-1)/b_d\) positions. We have \(w_1=2\) and otherwise \(w_d=3+1/(d-1)\). Only \(d=2,4,8\) exceed 3.1. Each range contains at most \(d\) orders, so the total excess is bounded by
\[
 f(K)\sum_{d=2,4,8}d(w_d-3.1)<3.1f(K).
\]
The sum runs only over the three indicated values of \(d\). Each range has at most one incomplete group per column, costing fewer than \(\sum_{d\le h-1,\ d=2^j}16d<32(h-1)\) extra basis points altogether. A trial adds at most two marked points, so \(w_d\le4\) allows 8 more positions.

For \(0<\alpha<1\) integrate the convex function \(x^{-\alpha}\) over the unit interval centered at each integer to obtain
\[
 \sum_{i=1}^{h-1}i^{-\alpha}
 \le\frac{h^{1-\alpha}-2^{\alpha-1}}{1-\alpha}.
\]
For \(\alpha=1/2,1/4\) the subtracted constants on the right exceed 1.4 and 0.79 respectively. These terms offset the extra \(f(K)\) because
\(0.4\cdot1.65\sqrt K\ge0.21\cdot4\sqrt{1.65}\,K^{1/4}\) holds for \(K\ge774\). Combining the estimates, the total number of positions including the trial is strictly less than
\[
 32h+3.1\left(3.30\sqrt{Kh}+\tfrac{16}{3}\sqrt{1.65}\,K^{1/4}h^{3/4}\right)<q .
\]
Finally put \(x=k/h\ge384\), divide both sides by \(h\) and use \(q/h\ge(6x-10.5)/7\). Dividing again by \(x\) makes the left side decreasing and the right side increasing. At 384, after division by \(h\), the left side is below 327.5 and the right above 327.6. This can be checked using \(\sqrt{387}<19.673,\ 387^{1/4}<4.436,\ \sqrt{1.65}<1.285\). Thus the trial fits, establishing the Section 4 estimates and closing the induction. The quadratic bound on the accepted count forces termination.

Each operation strictly decreases a nonnegative integer deficit. Every order ends with deficit below \(V_s\), maintaining the entry condition of Section 1. Finally \(V_h=1\) forces deficit zero. Descending induction on block length proves the proposition.

## 6. Computing the exact number of sums at each step

We can avoid building the entire graph of Section 3. For a tag \(\omega\) of order \(s\) let the monomials for the two state sizes be \(X=z^{\lfloor s/2\rfloor},Y=z^{\lceil s/2\rceil}\) in either order. Write
\[
 H_j(X,Y)=\sum_{i=0}^j X^iY^{j-i}.
\]
If exactly \(j\) marked points of this tag are switchable, the \(j\) independent choices of state contribute \((X+Y)^j\). Identifying equal sums gives \(H_j(X,Y)\). Indeed, each group still has only the original switchable point after switching, and within a tag only the number in the first state matters. Different tags act independently.

Take a subset \(M\) of marked points with at most one per group. Let tag \(\omega\) occur \(t_\omega\) times. The exact number of sums is
\[
 [z^h]F_B(z)(1+z)^q
 \sum_M\prod_\omega
 \frac{D_{t_\omega}(X_\omega,Y_\omega)}
 {(1+z)^{s_\omega t_\omega}},
\quad
 D_0=1,\quad D_1=0,\quad
 D_t=(-1)^{t+1}XYH_{t-2}(X,Y)\ (t\ge2).
\]
Coefficient extraction applies to the entire product. To verify the formula first use binomial inversion
\[
 H_j=\sum_{t=0}^j\binom jt (X+Y)^{j-t}D_t,\qquad
 D_t=\sum_{i=0}^t(-1)^{t-i}\binom ti(X+Y)^{t-i}H_i .
\]
Substituting \((X-Y)H_i=X^{i+1}-Y^{i+1}\) gives the displayed \(D_t\). This polynomial identity holds also for \(X=Y\). For each tag select \(t\) actually switchable marked points for inversion. Once fixed, the two states replace the \(s\) positions of each selected marked point, removing a free factor \((1+z)^s\). Other positions are arbitrary. Uniqueness of the switchable point within each group gives precisely the restriction on \(M\). Interchanging sums proves the formula.

In `scripts/check_linear.py` the function `count_sums` truncates all series at order \(h\). Scanning tags in operation order requires remembering only which groups needed later have already been selected and the number selected for the current tag. Within a range each column shares at most one group between the processed and unprocessed parts. Different ranges share none. Thus the Section 5 order leaves at most eight group flags after each tag. Within a group containing \(a\) points with this tag there are \(a\) ways to select one. This computes each actual count in polynomially many integer operations in \(q,h\). Here \(q\) is a numerical parameter, so this gives no complexity bound in terms of binary input length for the general problem.

Run `python3 scripts/check_linear.py`. Using rational arithmetic, `verify_budget` checks the constants for small tags, adjacent edges and point counts. The final average bound per order compares with the available budget as \(491248633/1500000<4587/14\). The first eight cases enumerate vector sums directly for \(12\le q\le27\), check each switch, count components and compare with the exact formula. The last four use \(h=4,7,10,16\) and \(k=384h,\ m=\lfloor(k-2h+18)/7\rfloor,\ v=2m-2\) with target one above the bound at the preceding moving-point position. Each step skips the prefix guaranteed by \(\binom u2\le c\) and then tests one point at a time, checking the Section 4 bounds and every remainder. These cases used 352, 579, 1277 and 1838 positions respectively. The finite checks serve only to catch errors.

## 7. Range still open at this stage

Combining `FIVEFOLD.md` and `CENTRAL.md`, any counterexample to the prescribed-block spectrum can be reduced by complementation and selection of a band containing a gap to
\[
 h\ge6,\qquad 2h+33\le k<384h,\qquad
 3\le m<(k-2h+19)/7.
\]
A counterexample without a prescribed block must also satisfy the first two conditions. Infinitely many parameters remain here. In a band with a gap we already have \(q\ge(6k+2h-25)/7\), enough for a pair realizing a relation of order \(h\) when \(k\ge2h+33\). The difficulty is to afford relations at several orders simultaneously and control their interactions.
