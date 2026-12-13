# Adding outside points in batches and an asymptotic lower interval at every order

2026-12-13. This proposed proof awaits Lean verification and peer review. We use the notation of Section 1 of `CENTRAL.md`. Put \(h=H=\min(h_{\rm orig},k-h_{\rm orig})\) and \(b=k-2h,\ N=\binom kh\). All logarithms are natural.

**Result.** For \(h\ge1\), without a prescribed block, the attainable sizes include
\[
 \boxed{\quad h(k-h)+1\le T\le
 \left\lfloor N\exp\bigl(-4\sqrt{h\log(2h)}\bigr)\right\rfloor .\quad}
\]
As \(h\) grows, this upper endpoint is \(N^{1-o(1)}\) since \(\log N\ge h\log2\). The ratio of logarithms tends to 1, which leaves open the proportion of the spectrum covered. In practice we can take the larger of this endpoint and \(N^{23/24}\) from Section 5 of `RESEARCH.md`. The prescribed-block result below gives a stronger computable bound.

## 1. A condition on the prescribed block

Suppose \(m\ge80,\ b\ge4m\). Define
\[
 P=\left\lceil\frac{3b}{m}\right\rceil,\qquad
 c_p=\left\lceil\frac{3b}{m(p+1)}\right\rceil\quad(1\le p\le P),\qquad
 D=2+\sum_{p=1}^P(c_p-1).
\]
If
\[
 \boxed{\qquad D+2\le m/2,\qquad h\ge P+D+2,\qquad}
\]
then the restricted sumset sizes of \(k\)-element integer sets containing \(I_m=\{0,\ldots,m-1\}\) run through
\[
 [h(k-h)+1,U(m)]\cap\mathbb Z,\qquad
 U(m)=[z^h]F_{I_m}(z)(1+z)^{k-m}.
\]
It suffices to cover the new band \(U(m+1)<T\le U(m)\). As \(m\) increases, both \(P,D\) are nonincreasing. If \(b<4m\) then \(b\le7m-19\), so Section 3 of `CENTRAL.md` applies.

Alternating insertions usually give just two chances to adjust each order. Instead, first build up a surplus of \(D\) points on the right, then add points on the left in batches. While the number on the right stays fixed, the first order with a loss can stay the same throughout a batch. The batch size \(c_p\) is inversely proportional to \(p+1\), so a harmonic sum bounds the total number of extra positions.

## 2. A local formula for unequal side counts

Start with \(I_m\) and suppose there are already \(i,j\) outside points on the left and right respectively, with \(d=j-i\ge0\). Insert point number \(n=m+i+j+1\). For a left step first reflect by \(x\mapsto m-1-x\), keeping \(I_m\) as the middle block. Let \(a,c\) count the upper and lower outside points after reflection. For a right step take \(a=j,c=i\) directly. Put
\[
 t=\max(a+1,c+2),\qquad w=n-2t+1 .
\]
For \(w\ge1\) choose the right endpoint \(D_{t-1}+1+v,\ v\ge0\), where \(D_s=\max S_s-\min S_{s-1}\). The entire loss vector is
\[
 E_{t+x}=\big((x+1)(w-x)-v\big)_+\quad(0\le x<w),
 \qquad E_s=0\quad(s<t\ \text{or}\ s>n-t).
\]
Indeed, the largest and smallest old sums use all upper and all lower outside points respectively, requiring \(r=t+x-a,\ s=t+x-1-c\) points of the block. The smaller count is \(x+1\) and the larger is \(m-w+x\). Summing successive differences of \(D_s\) gives
\[
 D_{t+x}-D_{t-1}=\sum_{\nu=0}^x(w-2\nu)=(x+1)(w-x).
\]
The two intervals of sums inside the block have lengths \(r(m-r)+1,s(m-s)+1\), each at least the possible overlap. Monotonicity of \(D_s\) and complementation give zero loss outside this range. In particular the counts are independent of the outside coordinates. A sufficiently large \(v\) gives a free step.

Put \(p=h-t,\ M=k-n\). The contribution of this point to the final deficit ranges from zero to its maximum with jumps at most
\[
 S_w(M,p)=\sum_{x=0}^{w-1}\binom M{p-x},
\]
The maximum is at least \(w S_w(M,p)\) since each depth satisfies \((x+1)(w-x)\ge w\). Here \(S_w(M,p)\) denotes only a binomial sum. We can choose the losses for different points in any order and then construct the integers in the original insertion order.

## 3. Insertion order

Let \(j_0=h-P-2\ge D\). A right step \(R_j\) adds a right point when \(j\) right outside points are present. A left step \(L_j\) adds a left point when the right count is \(j\).

1. Perform \(R_0\). Then for \(j=1,\ldots,j_0-1\) perform \(R_j\), followed immediately by a free left step if \(j\le j_0-D\). With \(j_0\) right points we now have exactly \(d=D\).
2. For \(j=j_0,\ldots,h-3\) put \(p=h-j-2\), perform \(c_p\) consecutive steps \(L_j\) and then perform \(R_j\). Only \(R_{j_0}\) is adjustable among these right steps. All later right steps are free.
3. Perform two further steps \(L_{h-2}\). Each side now has \(h-2\) points. Each of the remaining \(f=b-m+4\) steps can contribute 0 or 1 by Section 2 of `CENTRAL.md`.

Each batch in stage two together with the following right step decreases \(d\) by \(c_p-1\). At the end \(d=2\), and after the left steps of each batch \(d\ge1\). The table gives the parameters of all adjustable steps, using the value of \(d\) immediately before each step.

| Step | \(t\) | \(w\) | \(M-2p\), where \(p=h-t\) |
|:---|:---|:---|:---|
| \(R_0\) | \(2\) | \(m-2\) | \(b-m+3\) |
| \(R_j,\ 1\le j\le j_0\) | \(j+1\) | \(m-d\) | \(b-m+d+1\) |
| \(L_j\) | \(j+2\) | \(m-d-2\) | \(b-m+d+3\) |

The hypotheses give \(a_0=\lceil m/2\rceil\le w\le m\) and \(b-m+2p\le M\le b+2p\). Taking \(v=0\) in the first step \(R_0\) simply extends the block, so the maximum contribution already equals \(U(m)-U(m+1)\).

## 4. Comparing jumps

Order the adjustable steps by decreasing \(p\), breaking ties at each \(p\) by insertion order. The first two steps \(R_0,R_1\) both have \(p=h-2\). Then there is one right step per level through \(R_{j_0}\) at \(p=P+1\). Each of \(p=P,\ldots,1\) has \(c_p\) left steps, and finally \(p=0\) has two. When choosing losses, \(R_{j_0}\) precedes \(L_{j_0}\), although it follows them in the insertion order.

The jump at each step need only be bounded by the length of the interval covered by later steps. Work backwards as in Section 1 of `CENTRAL.md`. We use that \(S_r(M,q)\) is nondecreasing in \(M\) and that for \(M\ge2q\) the summands are nonincreasing in \(x\). In particular, \(S_m\le2S_{a_0},\ S_{m+1}\le3S_{a_0}\).

* **Within a level.** Consecutive steps are also consecutive in insertion order, so the next parameter is \(M'=M-1\). Pascal's identity gives \(S_m(M,p)\le2S_{m+1}(M',p)\le6S_{a_0}(M',p)\), and the maximum contribution of the next step suffices. The last level \(p=0\) has jumps at most 1.
* **From 1 to 0.** Before the last left step at \(p=1\) we have \(d=2\), hence \(M=b-m+7\). The jump is at most \(M+1\). The two left steps at \(p=0\) contribute at most \(m-4,m-3\) respectively. Adding \(f\) units and one to these maxima suffices.
* **From \(p\) to \(p-1\) for \(p\ge P+2\).** Both steps at the boundary are right steps. At most one left step intervenes since \(c_P=1\) and no free left step from stage one follows \(R_{j_0-1}\). If the next parameter is \(M'\) then \(M\le M'+2\). Expanding twice gives
\[
 S_m(M,p)\le\binom{M'}p+4S_{m+1}(M',p-1)
 \le(13+b/p)S_{a_0}(M',p-1).
\]
  The ratio of the first term to \(\binom{M'}{p-1}\) is at most \(1+b/p\). Since \(p\ge P+2,\ m\ge80\), we have \(13+b/p\le13+m/3\le m/2\).
* **From \(p\) to \(p-1\) for \(2\le p\le P+1\).** Let \(M'\) be the smallest number of remaining points in the next batch of \(c_{p-1}\) left steps. Then
\[
 (M-M')_+\le1+c_{p-1}\le2+\frac{3b}{mp}.
\]
  For \(p=P+1\) the left side is zero. Otherwise exactly one right step separates the two batches. For \(0\le q\le p\) successive comparison of binomial coefficients gives
\[
 \frac{\binom Mq}{\binom{M'}q}
 \le \exp\left(\frac{(M-M')_+p}{M'-p+1}\right)
 \le \exp\left(\frac{2p+3b/m}{b-m}\right)
 \le e^{1/6}<6/5 .
\]
  The last inequality uses \(p\le3b/m+2\le3.5b/m,\ b\ge4m,\ m\ge80\). Thus the jump at this step is at most
\[
 \frac65 S_m(M',p)
 \le\frac65(3+b/p)S_{a_0}(M',p-1)
 \le c_{p-1}\,\frac m2\, S_{a_0}(M',p-1).
\]
  The last step uses \(b/p\ge m/3.5\ge12\). The right side is bounded by the sum of the maximum contributions of the entire batch.

All successive ranges therefore join, proving the prescribed-block result.

## 5. Estimating the required block length

Consider only \(b\ge33\), using `CENTRAL.md` otherwise. First take \(m_0=\lceil(b+19)/7\rceil\). For \(h\ge256\) take the smaller of this value and the expression below, calling the resulting length \(m\). For smaller orders take \(m=m_0\).
\[
 L=\log(2h),\qquad m_*=\left\lceil\max\left(80,\ 4\sqrt{bL},\ \frac{12bL}{h}\right)\right\rceil .
\]
If \(m_*<m_0\) then \(b>7m_*-19\ge4m_*\). Now \(3b/m\le h/(4L)\), hence \(P+1\le h/(4L)+2\le2h\). The harmonic sum bound gives
\[
 D\le2+\frac{3b}{m}\sum_{p=1}^P\frac1{p+1}
 \le2+\frac{3bL}{m}\le2+\min(h/4,3m/16).
\]
This gives \(D+2\le m/2\) and \(P+D+2\le h\), so Section 1 applies. If \(m=m_0\) use the long-block result directly.

Count only sums that use no point of the block. Since \(m\le(b+25)/7\le b/3\),
\[
 \log\frac{N}{U(m)}
 \le\sum_{j=0}^{h-1}-\log\left(1-\frac m{k-j}\right)
 \le\frac{3hm}{2(h+b)}\le h/2.
\]
For \(1\le h\le256\) we have \(h\le64\log(2h)\) by concavity and the two endpoint checks. For \(h\ge256\), using \(m\le m_*\) and \(2\sqrt{hb}\le h+b\) gives the alternative upper bound
\[
 \frac32+\max(120,\ 3\sqrt{hL},\ 18L)\le4\sqrt{hL}.
\]
The last inequality uses \(\sqrt{hL}\ge39\) and \(L/h\le\log(512)/256<1/36\). Both cases yield the interval stated at the outset.

## 6. Checks

In `scripts/check_central.py`, `batch_start` uses binary search on the integer conditions to find the shortest block sufficient under either long-block guarantee. The function `batch_stages` generates the insertion order and the order for choosing losses. The function `batch_witness` first works greedily in the latter order and then inserts integers in the former. The function `check_batches` independently checks the point count, first order of loss and each jump. For \((k,h)=(1122,81),(1200,100),(2300,150),(11000,500)\) the sufficient block lengths are \(120,125,182,455\) respectively. In the last example the original bound \(\lceil(b+19)/7\rceil\) was 1432. The checks also recompute 44 witnesses for four small parameter choices below the sufficient conditions of this section that pass the stepwise jump tests. The large examples omit exhaustive subset enumeration.
