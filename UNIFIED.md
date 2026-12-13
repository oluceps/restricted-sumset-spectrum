# The complete restricted sumset spectrum and Nathanson's Problem 5

2026-12-13. The theorem `RestrictedSums.full_spectrum` proves the complete integer interval for every \(0\le h\le k\). The stronger `full_block_spectrum` allows any prescribed block of consecutive integers. The theorems `problem_five` and `ordered_problem_five` transfer existence to the groups in the problem. Section 1 gives the reduction and Sections 5–7 describe the Lean proof. Sections 2–4 preserve an alternative computer-assisted argument for cross-checking.

**Key idea.** Shorten a long block one point at a time, filling only the gap between successive upper bounds. Move one point to reduce the remainder, then add sufficiently separated sets so that adjustments at successive orders fit together. Each set supplies an interval of integer digits at a given order. Bounding the largest weight drop caused by the other sets ensures that the intervals join. For the last 372 parameter pairs, different sets handle different orders, with orders three and four sharing an eleven-point table.

## 1. Common starting point

Put \(h=\min(h_{\rm orig},k-h_{\rm orig})\) and \(b=k-2h\). The goal is the prescribed-block spectrum stated at the start of `CHAINS.md`. For \(h\le3\) see `Threefold.lean`. Order four shares the central recurrence in `CentralSpectrum.lean` with higher orders. For \(b\ge7\), `FourthFill.lean` handles long blocks first and then writes the remainder after moving a point as \(x(b+2)+y\). Products of two cubic losses have degree at least six, so at order four the contributions simply add. The remaining position count \(q=k-m-1\) is at least ten. For \(q\ge20\) reuse the fourteen-point table, for \(11\le q\le19\) reuse the eleven-point table, and for \(q=10\) supplement the chain with a five-point core by six ten-point sets. See `paper/sections/low.typ`.

For \(h\ge5\), `CENTRAL.md` covers \(b\le32\) and long blocks, leaving only new targets for \(b\ge33,\ 3\le m\le(b+18)/7\). The argument from the moving point to (2) in Section 1 of `CHAINS.md` uses only this block-length range and applies also at order five. Thus
\[
 0\le D<V_2,\qquad q-2h\ge B(b)=b-\max(11,\lfloor(b+25)/7\rfloor).
\]
Throughout we have \(B(b)\ge b/2\). For \(b\ge200\) we also have \(B(b)\ge5b/6\) and \(B(b)\ge6b/7-4\).

**Lean reduction.** In `InitialBudget.lean`, `prepare_short` proves this initial budget. In `GapReduction.lean`, `unrestricted_of_gaps` reduces integer existence for all parameters to `RemainingGaps`. The lemma `gaps_of_filling` permits the uniform choice \(L=\max(11,\lfloor(b+25)/7\rfloor)\). Then \(m\ge L\) implies \(b\le7m-19\), the long-block range proved in Section 13 of `CENTRAL.md`. The condition `GapFilling` requires realizing every \(0\le D<V_2\) for any nonnegative fixed set of at most \(L\) points. The lemmas `Fifth.filling` and `Sixth.filling` establish this at orders five and six, as explained in `FIVEFOLD.md`. Section 5 describes the Lean treatment of the other orders. Sections 2–4 retain a computer-assisted route that also includes five and six.

Continue to write \(p=h-s\) and \(V_s=[z^{h-s}]F_A(1+z)^{q-2s}\). If currently \(q-2h\ge B\ge0\), then (3) and (4) of `CHAINS.md` and the same selection count give
\[
 \frac{V_{s-1}}{V_s}\le K_s=4+\frac{b-2}{p+1}+\frac p{p+B+1},
 \qquad \frac{V_{s+1}}{V_s}\le\frac p{2p+B}\quad(p>0).        \tag{1}
\]
The second bound requires one specified point in and drops the requirement that another be out. For fixed \(B\) the right side increases with \(p\). Set \(V_j,\ j>h\) to zero throughout. Both infinite ranges below use (5)–(7) of `CHAINS.md`. At each order we need only reduce the incoming deficit below \(V_s\).

## 2. The range \(h\ge200,\ b\ge33\)

Set
\[
 x=b/h,\qquad c=\lceil5x/13\rceil,\qquad
 t=\lceil\log_2\min(b+2,4h)\rceil .
\]
Use \(c\) chains with identical schedules. Each has a seven-point group, a six-point group (prefixes of \(0,1,2,4,7,13,24\)) and a binary construction with \(t\) digits, for \(13+6t\) internal points. Take one step per order starting at 3, with support size
\[
 r=\min(s+1,4t+13).
\]
Once the cap is reached, add a free outside point before each increase in order. The directions alternate as in Section 3 of `CHAINS.md`, so even support requires sign sum \(-2\) and odd support requires \(+1\).

**Digits.** The small groups use independent coordinates. The function `check_high_orders` enumerates all signed sums separately, combines them and checks three facts under the specified sign sums.

* Each support size \(1,\ldots,13\) admits a vector with exactly one representation.
* Support 4 supplies every digit \(0,\ldots,6\).
* Supports \(5,\ldots,11\) supply every digit \(0,\ldots,7\).

The binary part uses the triples at the start of Section 1 of `COUNTER.md`. Each bit \(i\) uses two triples \(a,a+c',a+2c'+2^i w\) with private basis vectors \(a,c'\) and shared basis vector \(w\). Private coordinates \((0,0)\) force all coefficients to vanish, while \((0,1)\) give exactly the two representations \((-1,1,0),(0,-1,1)\). Activate both triples in the lowest \(j\) bits and set the shared coordinate to \(d-1\). For \(1\le d\le2^j\) exactly \(d\) pairs of nonnegative integers sum to \(d-1\), each entry below \(2^j\). Thus all representations have support size \(4j\) and sign sum zero. For support 12 use support 10 from the small groups plus one triple with private coordinates \((0,2)\), uniquely forcing \((-1,0,1)\). Adjust the shared coordinate accordingly. The digits still reach 7.

For \(r\ge13\) take \(j=\min(t,\lfloor(r-1)/4\rfloor)\). Use the small groups for a unique representation of support \(r-4j\in[1,13]\), preserving parity. Hence \(s\ge12\) allows at least 8 and \(s\ge4t\) allows \(2^t\). A free point always supplies digit zero. The origin in each group has only the zero representation, as required for independence.

**Point count.** We have \(t\le h/20\). For \(200\le h\le256\) use \(t\le10\). Thereafter the right side grows sufficiently each time \(4h\) crosses a power of two (from \(h=257\) we can also use \(1+\log_2(4h)\le h/20\)). Thus the final order reaches the support cap and each chain uses exactly \(2h+2t\) points. For \(c=1\) we have \(2t\le b/2\) by \(2(1+\log_2(b+2))\le b/2\) for \(b\ge33\). For \(c\ge2\) we have \(b>13(c-1)h/5\), hence
\[
 q\ge2h+6b/7-4>2h+78(c-1)h/35-4\ge 2.1ch .
\]
The last inequality already holds at \(c=2,h=200\), and the left side grows faster with each unit increase of \(c\).

**Weights.** For a single chain take \(\alpha=1\). For several take \(\alpha=4/5\). Then \(x>13/5\), and we use \(B=B(b)\) and \(\rho=1/(2+5x/6)\le6/25\). By (1) the ratio for each shift forward by one order is at most \(\rho\). For \(3\le s\le h-3\) we have \((s-2)(h-s+1)\ge h-2\), hence \(K_s\le5+1.02(s-2)x\). Therefore
\[
 R_*=\sum_{s=3}^{h-3}K_s\rho^s
 \le \frac{\rho^3}{1-\rho}\left(5+\frac{1.02 x}{1-\rho}\right)<0.18 .
\]
The right side decreases for \(x\ge13/5\) since \(\rho\) and \(x\rho^3\) both decrease. Substitute \(x=13/5,\ \rho=6/25\) at the left endpoint. The script checks this with fractions, giving \(\alpha^2+2R_*\le1\).

**Capacity.** Each chain supplies the digits \(0,\ldots,d\) at this order, so in units of \(V_s\) the length is at least \(1+\alpha cd\). We check that it reaches \(K_s\) in each range.

* For \(s=3\) take \(d=6\). If \(x\le1\) then \(K_3\le5+100/99<7\). If \(x>1\) then \(B\ge5b/6\), so \(K_3\le4+100x/99+1/(1+5x/6)\). This expression increases. Substitution of \(x=13c/5\) gives at most \(4.32+2.63c\), below 7 for one chain and below \(1+4.8c\) for several.
* For \(4\le s\le11\) take \(d=7\). Since \(p+1\ge0.95h\), we have \(K_s\le5+2.74c\), below 8 for one chain and below \(1+5.6c\) for several.
* For \(12\le s<4t\) take \(d=8\). Since \(p+1\ge0.8h\), we have \(K_s\le5+3.25c\), below 9 for one chain and below \(1+6.4c\) for several.
* For \(s\ge4t\) take \(d=2^t\). If \(b+2\le4h\) then \(K_h=b+2\), all other orders satisfy \(K_s\le5+(b-2)/2\le b+2\) and \(\alpha c\ge1\). Otherwise \(1+\alpha cd\ge1+3.2ch>5+b\).

The quadratic budget and interval argument leave a final deficit strictly below \(V_h=1\), hence zero.

## 3. The range \(5\le h\le199,\ b\ge382h\)

Take \(n=\lceil b/(32h)\rceil\ge12\). Then \(29nh<b\le32nh\) and \(B(b)\ge24nh\). Reserve \(n\) batches of 14 points followed by \(n\) batches of 16 points. Even after using them all, \(q-2h\ge18nh\). At each step (1) gives \(V_{i+1}/V_i\le1/(18n)\le1/216\).

**Two types of small sets.** For \(s=3,4\) use (8) of `CHAINS.md` to describe the effect on the fixed part. The function `check_blocks` recomputes the coefficients from actual sets, requires \(g_i=0\) for \(3\le i<s\) and \(g_s=d\), and checks
\[
 \sum_{i>s}|g_i|216^{s-i}\le\epsilon_s .
\]
Each integer from 1 to the upper endpoint of each row has a witness. Use only free points for digit zero.

| \(s\) | Points per batch | Maximum \(d\) | \(\epsilon_s\) | Exit condition \(D<\lambda_s V_s\) |
|---|---:|---:|---:|---:|
| 3 | 14 | 56 | 0.01 | \(\lambda_3=1.1\) |
| 4 | 16 | 95 | 0.30 | \(\lambda_4=1.7\) |

Write \(E\) for the actual cost of the batch and \(V'_s\) for the updated weight. By (8) and the ratio bound,
\[
 |E/V_s-d|\le\epsilon_s,\qquad V'_s/V_s\ge1-J,\qquad J=96/(18n)^3 .
\]
Upon entering the two orders, \(D/V_s\) is below \(54n,89n\) respectively. Indeed \(K_3\le5+160n/3\), \(1.1K_4\le1.1(5+80n)\) and \(n\ge12\).

Choose the largest affordable digit at each batch. If it is below the maximum, the next digit overshoots. Hence \(D'/V'_s<(1+2\epsilon_s)/(1-J)<\lambda_s\) and the remaining batches can be free. If the maximum \(d\) is taken, write \(u=D/V_s\le89n\). Then
\[
 u-D'/V'_s\ge(d-\epsilon_s-uJ)/(1-J)>d-1,
\]
Here \(89nJ<0.02\). The current ratio therefore cannot grow and neither order can take the maximum \(n\) times in succession. This proves both exit conditions in the table.

**Replicating chains.** We now have \(D<1.7V_4\). From order five onwards let
\[
 A_s=\left(1+\frac{32h}{h-s+1}\right)
 \begin{cases}1.7&s=5,\\1&s>5.\end{cases}
\]
By (1) and \(5\le n\) the required entry length at each order is at most \(nA_s\). Take \(\alpha=0.99,\ \rho=1/(18n)\). Then
\[
 R_*\le 2(32\cdot199+1)n\,\rho^5/(1-\rho).
\]
The right side decreases with \(n\) and already satisfies \(\alpha^2+2R_*<1\) at 12.

**Four fixed chains.** Before replication each chain has a seven-point group and \(j\) five-point groups. Start order five at support 8. Take the prescribed number of consecutive steps at each order, decreasing support by one per step and adding two when changing order. The table gives steps per chain.

| \(h\) | \(j\) | Steps per order |
|---|---:|---|
| 5 | 1 | 5 steps |
| 6, 7 | 1 | 3 at the final order, 2 elsewhere |
| 8, 9 | 4 | 1 at orders six and seven, 2 elsewhere |
| 10–199 | 4 | 1 at orders five through twelve, 2 from thirteen onwards, stopping at \(h\) |

The function `gain` computes the length gain of four chains backwards using fractions and the lower bound \(0.99\) at every step, including exact-weight steps. Only 14 distinct local calculations occur. In the last row the gains at orders five through twelve are \(93.06,172.26,235.62,314.82,599.94,758.34,991.98,991.98\). From order thirteen the supports \(16,15\) repeat and the gain stays at \(7074.54>1+32\cdot199\). For each \(h=5,\ldots,199\), `check_scaled_chains` checks at every order that the gain is at least \(A_s\) and the point count at most \(18h\).

Now replicate each chain \(n\) times, repeating each batch of operations at a given support \(n\) times consecutively. The length available on entering the backward calculation is at least the original length, so every repetition can use the original digit prefix. Each order gains at least \(n\) times its original gain and the total length is at least \(1+nA_s\). The order within each chain is unchanged and the total number of points is at most \(18nh\le q\). This handles unbounded \(b\).

## 4. Remaining finite checks and conclusion

Only \(5\le h\le199,\ 33\le b<382h\) remains. Run the following commands.

```bash
python3 scripts/check_unified.py
python3 scripts/check_chains_boundary.py
python3 scripts/check_central.py --limit 19 --bounds 90 --boundary
lake build RestrictedSums.FiniteReduction
```

The first command checks the tables, constants and four-chain schedule in Sections 2 and 3, then applies the interval method of `CHAINS.md` to the remaining range. The 6,093 closed intervals cover \(\sum_{h=5}^{199}(382h-33)=7\,591\,545\) parameter pairs. Direct chains cover 7,579,431 pairs. Reserving one, two or four batches covers 2,331, 629 and 9,154 respectively. The second command independently checks boundary cases and the third checks the central calculation.

The last command verifies the reduction in Section 1, central excesses \(b\le32\), long blocks \(b\le7m-19\), the fifth- and sixth-order spectra for every set size and the multi-chain construction in Section 5. In `ChainWeights.lean` the lemmas `previous_weight` and `next_weight` clear the denominators in (1) with \(B=q-2h\). A smaller lower bound for the budget only weakens the estimates. The first lemma uses nonnegative integer sets, so translate the fixed part first. The lemma `next_weight_sharp` also gives the bound requiring one specified point in and another out for finite checks. See Section 6 of `CHAINS.md` for alternating outside points, (5), (6), the quadratic budget and the conditional integer theorem.

**Boundary simplification.** For \(k=45,h=6\) use two chains starting at orders 3 and 4 after moving a point. Cross terms start at order seven, so the sixth-order digits add exactly. In `ChainBands.lean`, `band_45` obtains the new bands for \(m\le14\) from two chain lengths. The file `SixthSpectrum.lean` covers the remaining lengths by alternating block extensions and a tail of 20-point chains. The theorem `sixth_spectrum_45` proves the full interval for every block origin and length. The theorem `full_45` retains \(I_3\) and realizes \([235,8\,145\,060]\) simultaneously at orders six and 39, giving 8,144,826 targets. This proof is independent of reserved small sets and Python certificates.

Together these three ranges handle short blocks for \(h\ge5,\ b\ge33\). With the low orders and central range in Section 1 this gives a proposed proof of the prescribed-block spectrum for all parameters. The signed corrections and large interval checks in this approach are only partly formalized. The Lean proof below avoids both steps.

## 5. Simplified Lean proof and finite reduction

Suppose there are \(c\) chains, each allowing \(0,\ldots,d_s\) at order \(s\). Other digits on the same chain leave the current weight unchanged. Taking all digits on other chains at their maxima, `ChainRows.lean` gives the uniform upper bound on the deduction
\[
 (c-1)\sum_{j=3}^h d_j V_{s+j}.
\]
If each chain uses at least \(2h\) positions, (1) gives \(2c V_{i+1}\le V_i\). When \(c\ge2,\ d_3\le6,\ d_j\le8\cdot2^{j-4}\ (j\ge4)\), the sum from order four onwards is at most \(16V_{s+4}\), bounding the total deduction by \(10(c-1)V_{s+3}\). Use \(\lambda=1\) for a single chain. For several use \(\lambda=1-1/n\) with \(10(c-1)n\le(2c)^3\). The actual weight lies in \([\lambda V_s,V_s]\). The theorem `Binary.Template.scaled` joins ranges backwards from \(V_h=1\), requiring only
\[
 V_{s-1}\le (1+c\,d_s\lambda)V_s.
\]
Put \(a=|A|\) and \(C_p(u)=[z^p]F_A(1+z)^u\). Induction on the number of free points in `FreeDeletion.lean` gives
\[
 (p+1)C_{p+1}(u)+pC_p(u)\le u C_p(u)+aC_p(u+1).
\]
Taking \(p=h-s,\ u=2p+b-a\) and using \(2a\le b\) yields \((p+1)V_{s-1}\le(b+4p+2)V_s\). This allows natural-number checks of capacity at every order.

* For \(h\ge45\) use an eight-point group, seven powers of three and a binary counter of \(t=\min(\lfloor(h+3)/6\rfloor,\lfloor b/4\rfloor)\) bits. The theorem `Binary.filling` takes \(c=\lceil3b/(10h)\rceil\).
* For \(17\le h\le44\) use two eight-point groups with common prefix \(0,2,4,7,12,18,29\) and final points 66 and 51. The theorem `Twin.filling` takes \(c=\lceil2b/(7h-11)\rceil\) with three steps at the final order. Both constructions allow \(\lambda=5/6\) for multiple chains.
* For \(7\le h\le16\) use the first eight-point group and \(0,1,2,4\). Once support reaches \(\min(h-1,8)\) take two steps per order and three or four at the final order. Put \(R=\max(28,3h+6)\). If \(b>11R\) then \(c=\lceil b/R\rceil\ge12\). The theorem `Sparse.filling` checks capacity at \(c=12\) and scales the linear inequalities with \(\lambda=99/100\) throughout. For the other 4,146 pairs, `Sparse.trial` takes the maximum number of chains that fit, using the largest admissible integer \(n\) for multiple chains.

The theorem `remaining_iff` identifies the complement of `Covered` without a prescribed block as an explicit finite set. The theorem `remaining_count` verifies that it contains 372 pairs, all with \(47\le k\le269\). The theorem `integer_iff_finite` makes integer existence equivalent to realizing every integer of the interval for each of these pairs. Independently, `python3 scripts/check_remaining.py` reconstructs schedules from signed sums and tests candidate completions. The Lean reduction in this section is independent of the script.

## 6. Two types of sets cover the last 372 pairs

**Eleven-point groups.** For each pair \(0\le x,y\le13\), in `MixedGrid.lean` the construction `starter` supplies an eleven-point integer set \(G\) with
\[
 F_G(z)=(1+z)^{11}-x z^3(1+z)^5-y z^4(1+z)^3.
\]
In `data/mixed_grid.txt`, zero-based row \(14x+y\) gives the coordinates. The theorem `grid_checked` checks distinctness and all twelve coefficients. The two digits are independent, eliminating the need to reserve slack for errors at orders five and above.

**Tail chains.** The file `MixedTail.lean` combines the eight-point group \(0,2,4,7,12,18,29,66\) with the five-point group \(0,1,2,4,7\). The first outside point is free. Starting at \(s=5\) use supports \(8,7\) in sequence at each order, adding \(6,5\) at the final order. By `digits_checked` two steps give \(0,\ldots,48\) and four give \(0,\ldots,72\). For \(h\ge7\) this uses \(13+1+2(h-5)+4=2h+8\) positions.

**Common budget.** With \(u\) eleven-point groups and \(v\) tail chains check \(11u+(2h+8)v\le 2h+b-L\). Fill unused positions in the first tail chain with free points. The total digit bounds are
\[
 D_0=D_1=D_2=0,\quad D_3=D_4=13u,\quad
 D_5=\cdots=D_{h-1}=48v,\quad D_h=72v .
\]
When changing one digit at order \(s\) the weight drop is at most \(\sum_{j=3}^hD_jV_{s+j}\) even including the current chain. Put \(r=h-3,\ w=2r+b-L,\ M=10^4\). For \(i\ge3\), (1) gives \(wV_{i+1}\le rV_i\). Set \(E_{h+1}=0\) and compute backwards
\[
 E_j=M D_j+\left\lfloor rE_{j+1}/w\right\rfloor+1,\qquad j=h,\ldots,0.
\]
Induction gives \(M\sum_{i=j}^hD_iV_{s+i}\le E_jV_{s+j}\). Its step uses only \(rE_{j+1}\le w(\lfloor rE_{j+1}/w\rfloor+1)\). Thus take \(\lambda=(M-E_0)/M\). The file `MixedBudget.lean` reduces the check to \(E_0\le M\) and the integer inequality at each order
\[
 M(b+4p+2)\le(p+1)\big(M+D_s(M-E_0)\big),\qquad p=h-s,\quad 3\le s\le h.
\]
Each order uses only the sets assigned to it. Maximizing digits on the other sets gives the lower bound, while leaving positions free gives the upper bound. Consecutive digits at the same order differ in cost by at most \(V_s\). The later steps handle every nonnegative integer deficit below \(V_s\), so each digit adds at least \(\lambda d_sV_s\) of capacity. Start from \(V_h=1\) and work back to \(V_2\).

In `MixedCheck.lean` the theorem `checked` checks that at least one of the following ten pairs works for each parameter choice.
\[
 (u,v)\in\{(1,1),(2,1),(1,2),(2,2),(3,2),(3,3),(4,3),(5,3),(5,4),(6,4)\}.
\]
The file `MixedRows.lean` proves that all order adjustments can be made on the same family of integer sets. Thus `Mixed.filling` proves `GapFilling` for all 372 pairs. The file `ProblemFive.lean` gives `remaining_gaps`, `integer_problem` and both full spectrum theorems. Only the parameters and schedules are checked individually. The recurrence proves existence throughout the target interval.

## 7. Groups and the decision problem

**Group transfer.** Given an integer witness \(A\) let \(M\) be the largest absolute difference on \(A\cup S_{h_{\rm orig}}(A)\). Unbounded exponent gives \(M!g\ne0\). If distinct elements \(x,y\) satisfy \(xg=yg\), then \(0<|x-y|\le M\) and hence \(M!g=0\), a contradiction. Thus \(x\mapsto xg\) is injective on the points and sums together and preserves subset sums. In `GroupTransfer.lean`, `problem_five` proves that every target in the problem occurs. The theorem `ordered_problem_five_iff` gives the exact condition for ordered groups, and `ordered_spectrum` shows that the integer interval is the exact spectrum in every nontrivial linearly ordered abelian group. Its lower bound `lower_bound_ordered` adds a new largest point, whose \(h\) new sums exceed every earlier sum. Nontrivial ordered abelian groups are torsion-free and the trivial group lacks three distinct elements. Groups with torsion can have sizes below the stated lower bound.

**Promised inputs.** Under the promise \(3\le h_{\rm orig}\le k,\ h_{\rm orig}(k-h_{\rm orig})+1\le t\le\binom{k}{h_{\rm orig}}\) every answer is affirmative. The theorem `Decision.no_promise_reduction` proves that if a reduction must output admissible instances, no problem with a negative instance has an answer-preserving map. Thus the promise problem cannot be NP-hard under such many-one reductions.

**The ordinary language rejecting invalid inputs.** The theorem `Decision.accepts_iff` shows that the decision procedure need only check the parameters. For positive target \(t\) let its bit length be \(d=\lfloor\log_2t\rfloor+1\). Since \(h=\min(h_{\rm orig},k-h_{\rm orig})\) we have \(\binom kh\ge2^h\). If \(d\le h\), the upper bound holds automatically. Otherwise compare \(h!t\) with \(k(k-1)\cdots(k-h+1)\). For input length \(n\) this takes \(O(n)\) multiplications of integers with at most \(O(n^2)\) bits, so the binary language lies in P. It has affirmative admissible instances and rejected invalid inputs. Hence it is NP-complete under polynomial-time many-one reductions exactly when P = NP. Lean proves equivalence of the decision procedure with the problem statement. `Decision.accepts_bits` bounds the bit lengths of the products above. `Decision.acceptsCosted_snd_le` bounds the schoolbook bit cost of an instrumented copy of the procedure, which returns the same answers, by \(20(N+1)^4\) for \(N\) input bits. `Decision.promise_linear_time` uses Mathlib's multi-stack TM2 model with two stacks: the machine pops its input without inspecting it and answers yes, which solves the promise problem in \(n+1\) steps. The Turing machine bound for the full language and the complexity-class conclusions are paper arguments.

**Checks.** After the default `lake build` run the following commands. The Lean script restates the results directly in terms of sums of fixed-size subsets. The Python script independently enumerates subsets of the eleven-point sets and signed sums of the tail-chain core.

```bash
lake env lean scripts/check_problem_five.lean
python3 scripts/check_mixed.py
```
