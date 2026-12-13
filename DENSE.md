# An interval below the maximum near the middle order

2026-12-13. This proposed proof has yet to undergo Lean verification or peer review. We consider integer sets without a prescribed block and write \(S_h\) for the restricted sumset. The short-block case in `LINEAR.md` requires many free points. Here a single relation may use all but one position.

## 1. Prescribing several relations simultaneously

Let \(d\ge1\) and choose the least nonnegative integer \(a\) such that \(L=2^a>d\). Given integers \(s_1,\ldots,s_d\), with repetitions allowed, satisfying
\[
 L+d+1\le 2s_i\le k-1.
\]
there is a single \(k\)-element set \(A\) of integers such that for every \(0\le j\le k\),
\[
 \boxed{\displaystyle
 |S_j(A)|=\binom kj-\sum_{i=1}^{d}\binom{k-2s_i}{j-s_i}} .
\]
A binomial coefficient with an out-of-range lower index is zero.

**Construction.** On \(k\) positions construct \(d\) row vectors \(r_i\in\{-1,0,1\}^k\). Number positions from zero and rows \(i\) from one.

1. For the first \(L\) positions use distinct nonconstant rows of the Sylvester matrix in Section 2 of `LINEAR.md`. They are pairwise orthogonal, have sum zero and start with \(1\).
2. Denote the next \(d\) positions by \(p_1,\ldots,p_d\). Put \(\eta_a=(-1)^{a-1}\). In row \(i\) put \(\eta_a\) at \(p_a\), except for a zero at \(p_i\).
3. Each row sum now has absolute value at most 2. Fill another \(n_i=2s_i-L-d+1\) positions with signs that bring the sum to zero and put zeros elsewhere. This is possible because \(2\le n_i\le k-L-d\) and the current sum has the same parity as \(n_i\). The row has \(s_i\) signs of each kind.

Define the integer linear maps
\[
 c_i(x)=x_0-\eta_i x_{p_i},\qquad
 P(x)=x-\sum_i c_i(x)r_i .
\]
Step 2 gives \(c_i(r_a)=\mathbf1_{i=a}\), hence \(P(r_i)=0\). If \(x\in\{-1,0,1\}^k\) and \(P(x)=0\), the first \(L\) positions alone give
\[
 L\sum_i c_i(x)^2=\sum_{a=0}^{L-1}x_a^2\le L.
\]
Since the \(c_i(x)\) are integers, either \(x=0\) or \(x=\pm r_i\). Integrality is essential here. Orthogonality over the reals alone would allow fractional coefficients.

Take the \(k\) points \(P(e_a)\), where the \(e_a\) are standard basis vectors. They are distinct since the difference of two distinct basis vectors has only two nonzero positions. Encode the vectors as integers in base \(2d+3\). A difference of subset sums has the form \(P(x)\) with each coordinate bounded in absolute value by \(1+2d\). Successive reduction modulo the base, starting at the lowest digit, shows that the encoding introduces no new coincidences.

**Counting.** Two distinct subsets have equal sums exactly when their indicator vectors differ by \(\pm r_i\). Three distinct subsets cannot have the same sum. Otherwise the difference of two distinct nonzero difference vectors would also equal some \(\pm r_i\), yet exactly one of its \(c_i\) coordinates would have to be \(\pm1\) with all the others zero. Each unordered pair with equal sums therefore costs one sum. For a fixed difference \(r_i\), each side must contain \(s_i\) prescribed points. From the remaining \(k-2s_i\) positions choose \(j-s_i\) for the common part, giving the formula.

## 2. An interval near the maximum

Suppose \(k=2h+b,\ b\ge1\). Write
\[
 A_b=\max(3,b+1),\qquad
 J=\left\lfloor\frac{2h+1}{3A_b+2}\right\rfloor,\qquad
 W_a=\binom{2a+b}{a}.
\]
The attainable sizes include the entire interval
\[
 \boxed{\displaystyle
 \left[\binom kh-W_J+1,\ \binom kh\right]\cap\mathbb Z }.
\]

For deficit zero use distinct powers of two. Given \(0<D<W_J\), proceed from \(a=J-1\) down to zero, taking as many copies of \(W_a\) as the remainder allows. The representation is exact since \(W_0=1\). The estimate
\[
 \frac{W_{a+1}}{W_a}
 =4+\frac{(b+1)(b-2)-2a}{(a+1)(a+b+1)}
 \le \max(4,b+2)
\]
bounds each coefficient by \(A_b\), since the remainder upon entering step \(a\) is strictly below \(W_{a+1}\). For every copy of \(W_a\) record one relation \(s_i=h-a\). There are \(d\le A_bJ\) relations in total. Since \(L\le2d\),
\[
 L+d+1\le3A_bJ+1\le2h-2J+2\le2s_i\le k-1 .
\]
At order \(h\) the loss in Section 1 is exactly the desired \(D\).

For both \(b=1,2\) we can take \(J=\lfloor(2h+1)/11\rfloor\). For each fixed \(b\ge1\) the interval has length at least \(\binom{2J}{J}\ge4^J/(2J+1)\), exponential in \(h\). In particular \(k=2h+1\) allows \(s_i=h\), and each such relation costs just one sum. For \(k=2h\) apply this section to \(k'=2h-1,h'=h-1\) with \(b=1\), then use `exists_insert_adjacent` from `RestrictedSums/Central.lean` and complementation. This gives an upper interval of length \(2\binom{2J'+1}{J'}\), where \(J'=\lfloor(2h-1)/11\rfloor,\ h\ge2\).

The interval covers only part of the spectrum. The projection \(P\) need not preserve a prescribed block. The later argument in `CENTRAL.md` combines alternating insertions and a finite calculation to cover the entire interval for \(0\le b\le32\). For larger excesses this approach still needs a bridge to the lower interval in Section 5 of `RESEARCH.md`.

## 3. Checks

Run `python3 scripts/check_dense.py`. The first six examples generate integer points, enumerate subsets and check every coefficient through the middle order. They include relations of different orders coexisting and several relations that each omit only one point. The last four examples use \(h=36,\ b=1,2,3,6\) and check the greedy decomposition, signed rows and predicted deficit individually, without exhaustive subset enumeration.
