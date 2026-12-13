# Reviewing and extending the restricted sumset spectrum

2026-12-13. These are research notes. The original theorems, additional finite certificates and paper arguments below have different levels of verification. The latter two were left outside `Solution.lean`.

**Lean proof for all parameters.** Let \(H=\min(h,k-h)\) and \(b=k-2H\). The file `ProblemFive.lean` proves integer existence and the complete spectrum for any prescribed block. The file `GroupTransfer.lean` proves existence in abelian groups of unbounded exponent and nontrivial ordered abelian groups. The file `Decision.lean` proves existence for every admissible input and correctness of a decision procedure rejecting invalid inputs. See Sections 1 and 5–7 of `UNIFIED.md` for the current proof and `PROGRESS.md` for key ideas and verification records.

**Two computational approaches.** The file `FiniteReduction.lean` first reduces integer existence equivalently to 372 pairs \((H,b)\). The file `MixedFill.lean` handles all 372 using eleven-point groups and chains starting at order five. The script `scripts/check_mixed.py` provides an independent check. For \(5\le H\le199,\ 33\le b<382H\) the earlier proposed proof checks 6,093 intervals containing 7,591,545 pairs, as described in Sections 2–4 of `UNIFIED.md`. For comparison, `scripts/check_remaining.py` reruns the old criterion on the 372 pairs.

**Earlier approach.** Combining `COUNTER.md` with `CENTRAL.md`, `LINEAR.md`, `FIVEFOLD.md` and the existing low orders confines possible gaps to \(6\le H\le639,\ \max(33,H+1)\le b<382H\). The updated `scripts/check_chains.py` checks sufficient conditions on 17,060 intervals covering these 77,900,180 pairs \((H,b)\). We retain the derivation and weaker results independent of the final step.

## Results and sources

Write \(I_m=[0,m-1]\cap\mathbb Z\), \(k=m+r\),
\(F_A(z)=\sum_j |S_j(A)|z^j\),
\(U_h(m,r)=[z^h]F_{I_m}(z)\,(1+z)^r\). We often omit the argument of \(F\), so \(F_B(1+z)^q\) denotes a product.
Write \(P(h,m,r)\) for the assertion that among \(k\)-element integer sets containing \(I_m\), the attainable sizes are exactly the integers in
\([h(k-h)+1,U_h(m,r)]\). Translation allows any starting point.

* The original project proved \(P\) for \(\min(h,k-h)\le4\) or \(k\le12\). Taking \(m=0\) gives the theorem without a prescribed block. The earlier third-order project handled only the unrestricted choice of set. The fourth-order project already allowed a prescribed block. The combined manuscript substantially strengthened the third-order result.
* Two general paper arguments follow. Let \(H=\min(h,k-h)\). The first gives \(P\) for **\(m\ge r\)**. Together they give \(P\) for every \(m\) when **\(k\ge 20000H^3\)**. The constants deliberately leave slack. Both arguments await Lean verification and peer review.
* The script `scripts/check_thirteen.py` handles \(k=13,14\) at \(h=5,6\). The certificate for \(k=13,h=6\) and the central reduction in `RestrictedSums/Central.lean` yield \(k=14,h=7\). Together with the original results and complementation this extends Lean verification through \(k=14\). This central reduction only derives the middle order at an even size from the preceding odd size.
* The note `DENSE.md` uses an integer projection to control equal sums at all orders. For fixed \(b=k-2h\ge1\) it covers an interval below \(\binom kh\) whose length grows exponentially in \(h\). The alternative construction in `CENTRAL.md` covers the entire interval for \(b\le32\) and retains a prescribed block.

The search covered arXiv for “restricted sumset(s)”, “sumset sizes” and “sizes of sumsets”, and GitHub for relevant titles, theorem names and source code. It found no stronger theorem covering all parameters of the original project. A search cannot establish priority.

1. Nathanson, arXiv:2411.02365v5, Problems 1, 3, 5 and 18. Problem 5 asks about existence for a given value in the interval and about complexity. Problem 3 asks for the interval length needed for witnesses. Problem 18 concerns ordinary and restricted sums on the same set.
2. Rajagopal, arXiv:2510.23022v3, Theorems 1.4 and 1.7 and §5.3. Ordinary sums allow repetitions. Section 5.3 separately poses the restricted case. Wang, arXiv:2610.25073, studies lower bounds under a diameter condition. Neither work directly implies the complete spectrum here.
3. `KnowledgeSense/math`, commit `b95a52a54597e8b01c1a28486f2a9b29a3a54c58`, preprint of 2026-10-12, *Ordinary and restricted sumset sizes beyond a polynomial threshold*, Theorem 1.1 and `SumsetRanges/RestrictedMain.lean`. The paper gives the interval without a prescribed block for \(h\ge2,\ k\ge(2h)^{80}\) and polynomially bounded witnesses. We use \(H^\wedge_{s,u}\) from Definition 4.1(ii) and the row switches of §4 for counting. The construction also works at odd orders. Here we fix the block length, choose several independent copies of \(H^\wedge_{s,u}\) order by order and estimate the points used. We did not rebuild the external Lean project.
4. The repository `google-deepmind/formal-papers` contains the second-order restricted spectrum in `PaperLib/Combinatorics/Additive/SumsetSizes.lean`. In `google-deepmind/formal-papers-2026`, the file `arxiv/2607.20571/README.md` at commit `704d409a` lists Theorem 1 equating the restricted spectra over integers and integer lattices. That equivalence alone supplies no witnesses for every intermediate size. The work by `lean4human`, *Nathanson’s Problem 18b on the joint spectrum of ordinary and restricted sumset sizes*, commit `eac7ce08`, gives a finite enumeration with bound \((k-1)!\,h^{k-1}\). Absence of gaps still needs proof after projection. A follow-up question on \((|S_2|,|S_3|)\) should explicitly request a structural characterization.
5. The earlier manuscripts have Zenodo DOIs `10.5281/zenodo.24640093` and `10.5281/zenodo.24691289` respectively. Wolfram MathWorld's *Sumset* entry lists them as Ng (2026a) and Ng (2026b) and explicitly mentions the fourth-order prescribed-block spectrum. This records the earlier work publicly. The combined manuscript still needs independent peer review.

## Common reduction

By complement symmetry in the original manuscript assume \(2\le h\le k/2\). Smaller orders are immediate. Use the original bounds, separated union and moving-point lemmas. Separated union uses independent coordinates and records the number chosen from each set, so generating polynomials multiply. A sufficiently large base encodes finite vectors as integers while preserving \(I_m\) in the first coordinate. An independent point contributes a factor \(1+z\) and is called a free point.

Fix \(k\) and descend from \(m=k\). For \(r\ge1\) it suffices to fill
\[
 U_h(m+1,r-1)<t\le U_h(m,r)
\]
This band is empty for \(m\le2\). Henceforth assume \(m\ge3,\ q=r-1,\ B=I_m\cup\{v\}\). By the original moving-point lemma take the least \(v\ge m\) such that
\[
 W_h=[z^h]F_B(1+z)^q\ge t.
\]
Put \(W_i=[z^i]F_B(1+z)^q\) and \(L_b(n)=\sum_{a=0}^b\binom na\). Then
\[
 0\le D=W_h-t<L_{h-2}(q).
\]
We need only preserve the point count and \(I_m\) while reducing the coefficient of order \(h\) by \(D\). Lower coefficients may change.

## 1. At least half the points are consecutive

Suppose \(m\ge r\), hence \(m\ge h\). At a given step we have \(A=I_m\cup X\) with \(|X|=\ell\ge1\), all outside points above \(m-1\), and \(n=r-\ell\) free points. Initially \(X=\{v\}\). Write the remaining deficit as
\[
 d=[z^h]F_A(1+z)^n-t,\qquad 0\le d<L_{h-\ell}(n).
\]
This holds initially. If \(n=0\) or \(\ell=h\) then \(d=0\). Otherwise replace one free point by \(y\).

Write \(M_j=\max S_j(A)\), \(\mu_j=\min S_{j-1}(A)\) and \(D_j=M_j-\mu_j\).
Take \(y\ge D_\ell+1\). For \(j\le\ell\) we have \(D_j\le D_\ell\) since from order \(j\) to \(j+1\) the maximum gains the \(j+1\)-th largest element, greater than the \(j\)-th smallest added to the minimum. In particular \(y>\max A\).
When \(j=\ell+s\le h,\ s\ge1\),
\[
 D_j-D_\ell=sm-\binom{s+1}{2}-\binom{j-1}{2}+\binom{\ell-1}{2}
             =s(m-j+1).
\]
The intersection \(S_j(A)\cap(y+S_{j-1}(A))\) lies in \([y+\mu_j,M_j]\) and has length at most \(s(m-j+1)\). Taking all of \(X\) and \(s\) block points gives an interval ending at \(M_j\) of length \(s(m-s)+1\). Taking only \(j-1\) block points and adding \(y\) gives an interval starting at \(y+\mu_j\) of length \((j-1)(m-j+1)+1\). Both cover the entire possible overlap. The coefficient at order \(h\) therefore falls by exactly
\[
 R(y)=\sum_{j=\ell+1}^h\binom{n-1}{h-j}(D_j+1-y)_+ .
\]
Move \(y\) down from a sufficiently large value. Then \(R\) starts at zero with increments at most \(L_{h-\ell-1}(n-1)\). At the minimum \(y=D_\ell+1\) each positive part is at least \(m-\ell\) since
\(s(m-j+1)-(m-\ell)=(s-1)(m-j)\ge0\). Thus
\[
 R(D_\ell+1)\ge n L_{h-\ell-1}(n-1)\ge L_{h-\ell}(n)-1\ge d .
\]
The second inequality follows by marking an element of each nonempty subset. Choose the largest attainable \(R\) at most \(d\). The remainder is strictly below \(L_{h-\ell-1}(n-1)\), preserving the invariant for the next step. Iteration terminates. Every longer block still satisfies \(m\ge r\), so the reduction proves the full \(P\).

**Implications for the earlier fourth-order proof.** Retaining the original pure-deficit theorem for \(r\ge18\) would require short-block certificates only for \(3\le m<r\le17\), or \(\sum_{r=4}^{17}(r-3)=105\) pairs. Handling order four independently for \(k\le12\) would leave just 93 pairs with \(m+r\ge13\). The current `FourthFill.lean` replaces this branch, including the old small certificates, with central induction, long blocks and shared tables.

## 2. Fewer than half the points are consecutive

This argument requires only \(m<r,\ q=r-1\ge10000h^3\). In particular \(m\le q\). Polynomial comparisons are coefficientwise. Negative indices give zero coefficients.

### Two coefficient bounds

Let \(b_j=|S_j(B)|\). We have \(b_1=m+1\) and for \(2\le j\le h\) we have \(b_j\le3 b_{j-1}\). Indeed \(b_j\le |S_j(I_m)|+|S_{j-1}(I_m)|\), and the interval formula shows that the first summand is at most twice the second. Hence \(j b_j\le 2q b_{j-1}\). Counting separately for convolution indices \(i=j+a\) gives
\[
 i W_i\le 3q W_{i-1},\qquad
 W_{i-1}\le \rho W_i,\quad \rho=\frac{h}{q-h+1}\le\frac{2h}{q}
 \qquad(1\le i\le h).
\]
For the second inequality compare adjacent binomial coefficients for each \(j\).

### Cost of a block with relations

Use Knowledge Sense's \(H^\wedge_{s,u}\) with \(2\le s\le h,\ u\ge2\). Take independent coordinates \(\omega,\beta_{a,b}\). Row \(a\) consists of \(s-1\) points \(\beta_{a,b}\) and one point
\(\alpha_a=\sum_{b=1}^{s-1}\beta_{a,b}-\omega\), with \(u\) rows in total. Let \(G\) denote the generating polynomial. Put \(p=su,\ C=\binom u2\). Then
\[
 C z^s\ \le\ (1+z)^p-G\ \le\ C z^s(1+z)^{p-2s}.
\]
Each row's \(\beta\) coordinates determine its selected points except for the ambiguity between selecting only \(\alpha\) and selecting all \(\beta\). The coordinate \(\omega\) determines how many ambiguous rows use the first state. Hence equal-size subsets of equal sum are connected by exchanging these states between rows. A component of \(a\) vertices costs just \(a-1\), at most its edge count. For each pair of rows the generating polynomial for edges by order is \(z^s(1+z)^{p-2s}\). At order \(s\) each edge forms its own two-vertex component, giving the lower bound.

Replace \(p\) free points by such an independent block. Write \(R\) for the polynomial of the remaining part, so the polynomials before and after replacement are \(R(1+z)^p,RG\) respectively. Put \(i=h-s\). The decrease at order \(h\), denoted by \(E\), satisfies
\[
 C[z^i]R\le E\le C W_i .
\]
Similarly the decrease at order \(j\) is at most \(C W_{j-s}\). The upper bound uses only that the other coefficients are bounded by their free values. Below we ensure \([z^i]R\ge W_i/2\) at every step.

### Choosing blocks order by order

Process \(s=2,\dots,h\) in order. Write \(d\) for the current excess of the order-\(h\) coefficient over \(t\). On entering order \(s\),
\[
 c=d/W_i\le 3q/(i+1).
\]
Initially \(D<L_{h-2}(q)\le2\binom q{h-2}\le2W_{h-2}\) since the adjacent ratio is at most \(\rho\le1/2\). Thereafter use \(d<W_{i+1}\) from the end of the preceding order and the coefficient bound.

While \(c\ge1\) take the largest \(u\) with \(C=\binom u2\le c\) and replace one block. Since \(c<\binom{u+1}2\le3C\), the lower bound above implies
\[
 d/6\le E\le d.
\]
Update \(d\leftarrow d-E\) and continue. At the end of the order \(d<W_i\), and finally \(W_0=1\) forces zero deficit.

### Simultaneous induction on the point budget and lower bound

Consider any proposed replacement assuming the previous ones satisfy these estimates. Each earlier step reduced \(c\) at its order to at most \(5/6\) of its old value, with \(u\le2\sqrt c\). Therefore the total number of rows required at order \(s\), including the proposed replacement, is at most
\[
 \frac{2}{1-\sqrt{5/6}}\sqrt{\frac{3q}{i+1}}
 \le 24\sqrt{\frac{3q}{i+1}} .
\]
The total point count over all orders is at most \(24\sqrt{3q}\,h\sum_{a=1}^{h-1}a^{-1/2}\le48\sqrt{3q}\,h^{3/2}<q\). Enough free points remain. At each order the sum of \(C\) over all blocks used is at most half the square of the total row count at that order, hence at most \(864q\).

Write the polynomial just before replacement as \(F=R(1+z)^p\). Summing the losses at order \(i\) from earlier replacements gives
\[
 W_i-[z^i]F\le864q\sum_{a=2}^h W_{i-a}
 \le864q\frac{\rho^2}{1-\rho}W_i .
\]
Temporarily delete from \(F\) the \(p\) free points proposed for use. Each deletion reduces the coefficient at order \(i\) by at most \(W_{i-1}\). For \(i\ge1\) use the sharper ratio \(W_{i-1}/W_i\le i/(q-i+1)\), again from adjacent binomial coefficients. Thus
\[
 [z^i]F-[z^i]R
 \le \frac{2pi}{q} W_i
 \le \frac{4\sqrt3\,h^{3/2}}{\sqrt q}W_i .
\]
For \(i=0\) this loss vanishes. Since \(q\ge10000h^3,\ h\ge2,\ \rho\le1/2\), the two relative losses sum to at most
\(6912h^2/q+4\sqrt3/100<1/2\). The proposed replacement therefore also satisfies \([z^i]R\ge W_i/2\), closing the induction.

Finally if \(k\ge20000h^3\) then every \(m<r\) gives \(q\ge\lfloor k/2\rfloor\ge10000h^3\). Section 1 covers the other lengths. Descending in block length at fixed \(k\) proves the result.

## 3. A common treatment of pure deficits

The following independent argument retains the original pure-deficit approach. It gives a fixed-order asymptotic result with weaker constants than the explicit threshold in Section 2. Fix \(h\ge2\). Let \(f_h(d)\) be the fewest points realizing pure deficit \(d\), meaning that all subset sums at each order \(j<h\) are distinct and there are exactly \(\binom nh-d\) distinct sums at order \(h\). Then
\[
 f_h(d)=(h!d)^{1/h}+O_h\bigl(d^{(h-1)/h^2}\bigr)\qquad(d\to\infty).
\]

The lower bound follows from \(d\le\binom nh\). One \(H^\wedge_{h,2}\) realizes pure deficit 1. Separated union adds pure deficits, so every \(d\) has a finite witness and \(f_h(0)=0\).

For sufficiently large \(n\) choose a prime \(n<p<2n\) and use \(n\) distinct \(x\in\mathbb F_p\). Take the coordinates of
\((x,x^2,\ldots,x^{h-1})\) as least nonnegative representatives. Encode in base \(hp\) to prevent carries in sums of at most \(h\) terms. If two subsets of the same size \(j<h\) have equal sums, their first \(j\) power sums agree modulo \(p\). Newton's identities and \(p>h\) give identical monic polynomials and hence identical subsets. Meanwhile the number of sums of order \(h\) is at most \((hp)^{h-1}\). The Bose–Chowla construction cited in the original manuscript also works.

Let \(x_0=(h!d)^{1/h}\). Take \(n=\lceil x_0\rceil+C_h\) with \(C_h\) sufficiently large depending only on \(h\) so that \(\binom nh-(2hn)^{h-1}>d\). Indeed, for fixed \(C_h\) the coefficient of \(x_0^{h-1}\) in the excess of \(\binom nh\) over \(d\) grows arbitrarily large with \(C_h\). Insert the points one at a time. The pure deficit is nondecreasing and increases by at most \(\binom{n-1}{h-1}\) per step since old sums persist. Take the prefix just before the deficit first exceeds \(d\). The remainder is \(e=O_h(d^{(h-1)/h})\). Separated union gives
\[
 f_h(d)\le x_0+O_h(1)+f_h(e).
\]
Strong induction on \(d\) first gives \(f_h(d)\le K_h d^{1/h}\). For sufficiently large \(d\) we have \(e^{1/h}\le d^{1/h}/2\). Choose \(K_h\) large enough to absorb the leading term and finitely many initial values. Substituting this rough bound back gives the stated estimate.

In particular for \(0\le d\le\Delta_h(q)\) at most \(O_h(1+q^{1-2/h})\) points suffice, followed by free padding. At order five only \(O(q^{3/5})\) points are needed for any required cubic-scale pure deficit when \(q\) is sufficiently large. This avoids the parity restriction of the earlier paired construction. The smallest usable \(q\) remains undetermined. Together with Section 1, a sufficiently small computable starting point would allow direct enumeration of the finite part for \(m<r\).

## 4. Witness size and further work

The first two sections also bound the diameter. For fixed \(h\ge2\) and sufficiently large \(k\), every prescribed-block spectrum with the block starting at zero has witnesses in \([0,O_h(k^{2h-1})]\).

Section 1 adds at most \(h-1\) adjustable points, each at most \(\max_j D_j+1\), so these values are \(O_h(k)\). In Section 2 we have \(v\le hm\). Keep the dense part in the first integer coordinate and place free points and relation blocks in independent coordinates. The blocks need no extra count tags. The \(\omega\) coordinate gives the number of selected \(\alpha\) points. Summing the \(\beta\) coordinates then recovers the number of selected \(\beta\) points. At fixed total order this determines how many points came from the dense part.

Choose integer weights for the extra coordinates successively, preserving distinct vector sums at each order \(1,\dots,h\). First choose all \(\omega\) weights. Each step reduces the remainder at its order by at least a sixth, giving \(O_h(\log k)\) coordinates \(\omega\). There are at most \(O_h(k(1+\log k)^{2h})\) difference vectors involving only these coordinates and the dense part since the \(\omega\) component has absolute coordinate sum at most \(2h\). Then choose all \(\beta\) and free-point weights in turn. Each such coordinate occurs in at most two points. A pair of subsets differing there uses at least one of them, so each coordinate involves only \(O_h(k^{2h-1})\) pairs. Each nonzero difference forbids at most one integer weight when its last nonzero extra coordinate is processed. Differences confined to the dense part automatically stay nonzero. For sufficiently large \(N=C_h k^{2h-1}\) choose all \(\omega\) weights in \([1,N]\) and the others in \([2N,3N]\). Every point is then nonnegative and \(O_h(N)\).

A gap remains between this bound and the original counting lower bound \(\Omega_h(k^h)\).

## 5. A uniform interval at every order and the decision problem

**Lower interval.** Write \(N=\binom{k}{H}\). Assuming the proposed proofs above, for every \(0\le h\le k\) the attainable sizes without a prescribed block include
\[
 \boxed{\quad h(k-h)+1\le t\le\lfloor N^{23/24}\rfloor .\quad}
\]
The assertion is vacuous when the upper endpoint is smaller than the lower one. A block always attains the minimum. This derivation requires only the original fourth-order result and Sections 1–7 of `CENTRAL.md`. It is independent of the seven- and eight-point certificates, the fifth-order certificates and the linear threshold.

We need consider only \(H\ge5,\ b=k-2H\ge23\). Put
\[
 m_0=\lceil(b+19)/7\rceil,\qquad n=k-m_0+4.
\]
Then \(m_0\ge6\) and Section 3 of `CENTRAL.md` gives the full spectrum for sets containing \(I_{m_0}\). Use five block points in place of four free points. Coefficientwise,
\[
 F_{I_{m_0}}\ge F_{I_5}=1+5z+7z^2+7z^3+5z^4+z^5\ge(1+z)^4,
 \qquad U_H(m_0,k-m_0)\ge\binom nH .
\]
From \(m_0\le(b+25)/7\) we get \(n\ge(6k+2H+3)/7\). For \(0\le j<H\) apply the weighted arithmetic–geometric mean inequality to obtain
\[
 n-j\ge \frac{23}{24}\frac{144}{161}(k-j)+\frac1{24}\frac{24}7(2H+3-j)
 \ge\bigl(c(k-j)^{23}(2H+3-j)\bigr)^{1/24},
 \qquad c=\left(\frac{144}{161}\right)^{23}\frac{24}7>\frac5{19}.
\]
Dividing by \(H-j\) and multiplying gives
\[
 \left(\binom nH\right)^{24}\ge N^{23} A_H,\qquad
 A_H=c^H\binom{2H+3}H .
\]
The successive ratio of the latter binomial coefficient is \((2H+5)(2H+4)/((H+1)(H+4))>19/5\), hence \(A_H>A_0=1\). Thus \(U_H(m_0,k-m_0)>N^{23/24}\). In practice use this stronger upper endpoint directly. The interval also retains \(m_0\) consecutive points.

**Asymptotic improvement.** The note `BATCH.md` gives another long-block condition. A surplus of points on the right followed by batches on the left allows repeated adjustment at a single order. For \(H\ge1\) the two lower intervals together reach at least
\[
 \left\lfloor\max\left(N^{23/24},\,N\exp(-4\sqrt{H\log(2H)})\right)\right\rfloor .
\]
Here \(\log\) denotes the natural logarithm. For \(b\ge33\) let \(m_1\) be the minimum of \(m_0\) and any shorter lengths satisfying the batch condition, computed by `batch_start`. We can then use \(U_H(m_1,k-m_1)\) directly.

**Finite reduction before outside chains.** Combining the proposed proofs for order five, the central region, the linear threshold and `COUNTER.md`, any counterexample to existence in the original Problem 5 must satisfy
\[
 6\le H\le639,\qquad \max(2H+33,3H+1)\le k<384H,\qquad
 U_H(m_1,k-m_1)<t\le N .
\]
Thus the first parameters still open at this stage are \(k=45,\ H=6\). Here \(m_0=m_1=8\), \(U_6(8,37)=6806792\) and \(N=8145060\). The script `scripts/check_chains_boundary.py` independently recomputes this case with actual subset sums and exact intervals. For a gap in the prescribed-block spectrum take the largest length \(m\) satisfying \(U_H(m,k-m)\ge t\). Again \(3\le m<m_1\). From \(m\le(b+18)/7\) we get a free point count of \(q=k-m-1\ge(6k+2H-25)/7>2H\) after moving one point. See `CHAINS.md` for simultaneous adjustments at several orders with finitely many points.

**Decision over the integers.** The inputs satisfy \(h(k-h)+1\le t\le N\). Answer affirmatively in the covered ranges. For the remaining inputs,
\[
 N<t^{24/23},\qquad k<47\log_2 t .
\]
The second inequality follows from \(N\ge(k/H)^H\) and \(\log_2 x/x\ge(\log_2 384)/384\) for \(2\le x\le384\). Thus \(O(\log^2 t)\) bits describe all equalities we need to guess, and verification takes time polynomial in \(t\).

Specifically let \(e_i\) be the standard basis of \(\mathbb Q^k\). Enumerate families of at most \(k\) vectors, each the difference of indicator vectors of two \(H\)-element subsets. Let \(R\) be their rational span. Discard it if \(e_i-e_j\in R\) for some \(i\ne j\). Otherwise classify the \(N\) indicator vectors modulo \(R\) and accept exactly when there are \(t\) classes.

* For completeness choose a basis of all equal-sum differences of a genuine witness. Every vector in their span is orthogonal to the witness coordinate vector, so distinct sums and distinct points stay distinct.
* For soundness clear denominators in the images in \(\mathbb Q^k/R\) of the \(e_i\) and encode them in a sufficiently large integer base, preserving equalities among points and among all \(H\)-term sums. Every accepted space gives an integer witness. The same argument applies to nontrivial ordered abelian groups since torsion-freeness allows cancellation of nonzero integer multiples after clearing denominators in rational deductions. For general groups of unbounded exponent use only the one-way transfer from integer witnesses.

The space takes \(O(k^2)\) bits to describe, giving at most \(2^{O(k^2)}\) candidates. Reduce each indicator to a canonical remainder by rational elimination and sort. Matrix minors have \(O(k\log k)\) bits, so checking one candidate costs \(O(N\operatorname{poly}(\log t))\) bit operations. The initial integer test \(t\le U_H(m_1,k-m_1)\) leaves cases with \(N<t\exp(4\sqrt{H\log(2H)})\). Since \(H=O(\log t)\), each candidate takes just \(t\exp(O(\sqrt{\log t\log\log t}))=t^{1+o(1)}\) bit operations. Without the new finite reduction the overall deterministic time bound is \(2^{O(\log^2 t)}\). This bound alone does not imply polynomial time for binary inputs.

**Effect of the finite reduction.** Section 7 of `COUNTER.md` bounds the \(k\) requiring enumeration by \(384\cdot639-1=245375\). Assuming these proposed proofs, integer decision on ordinary binary inputs lies in P. First check both bounds. When the bit length of positive \(t\) is at most \(H\) we have \(N\ge2^H>t\). Otherwise polynomially many multiplications and divisions in the input length suffice. Accept covered parameters directly. Enumeration for all remaining parameters has an absolute constant time bound, impractical for exhaustive computation. Excluding NP-completeness from membership in P requires a further assumption.

## Verification commands

```bash
lake build
lake build RestrictedSums.Central
lake env lean scripts/check_problem_five.lean
python3 scripts/check_mixed.py
python3 scripts/check_remaining.py
python3 scripts/check_octet.py
python3 scripts/check_thirteen.py
python3 scripts/check_thirteen.py --total 14
set -o pipefail
for total in 13 14; do
  for order in 5 6; do
    python3 scripts/check_thirteen.py --total "$total" --lean "$order" | lake env lean -j1 --stdin || exit 1
  done
done
python3 scripts/check_extensions.py
python3 check_fivefold.py
python3 scripts/check_linear.py
python3 scripts/check_dense.py
python3 scripts/check_central.py --limit 19 --bounds 90 --boundary
python3 scripts/check_counter.py
python3 scripts/check_chains.py
python3 scripts/check_chains_boundary.py
python3 scripts/check_unified.py
```

See Sections 4–7 of `UNIFIED.md` for the scope of the unified checks. In `CentralSpectrum.lean`, `covered_spectrum` combines low orders, the central region, long blocks, large orders and sparse ranges. See the start of `FIVEFOLD.md` for orders five and six. The file `SixthSpectrum.lean` preserves the independent 45-point proof. See Sections 10–13 of `CENTRAL.md` for central excesses and long blocks. The theorem `remaining_gaps` establishes a sufficient condition for filling the prescribed-block spectrum. Both `full_spectrum` and `full_block_spectrum` have no extra range restrictions. The file `RestrictedSums.lean` imports these modules.

The script `check_thirteen.py` searches with a fixed seed and bitsets, retaining witnesses only for the new band at each \(m\) and independently enumerating subsets to check the entire interval. In Lean mode it passes certificates directly to the original `checkBand`, `checkTable` and `exists_of_checkTable`, proving existence for blocks starting at zero when \(m+r=13,14\). Complementation and translation follow the original argument. The script `check_extensions.py` checks 9134 targets in the new long-block bands for \(k\le14\), enumerates small row-block examples and checks 360 polynomial calculations for \(3\le h\le12\) and \(q=10000h^3\). Other checks are described in `FIVEFOLD.md`, `LINEAR.md`, `DENSE.md`, `CENTRAL.md`, `COUNTER.md` and `CHAINS.md`.

In this run the original `lake build` and the additional `lake build RestrictedSums.Central` passed using existing dependencies and build caches. All four original Python checks passed. Running `#print axioms` on the original `RestrictedSums.block_spectrum` and `RestrictedSums.spectrum` and the newly generated `exists_sums_5_thirteen`, `exists_sums_6_thirteen`, `exists_sums_5_fourteen`, `exists_sums_6_fourteen` and `exists_sums_7_fourteen` listed only `propext`, `Classical.choice` and `Quot.sound`. Palomar Comparator was not rerun during this check. On machines without Elan configured, `export ELAN_HOME="$PWD/.lake/elan"` selects the Lean 4.36.0 cached in the workspace for this run.
