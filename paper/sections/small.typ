#import "../style.typ": lemma, proposition, proof

= Orders five and six <sec-small>

Short chains leave little space for the first digit at these two orders. We use
the same table of small sets in both cases. It allows negative corrections in the
last few coefficients. A simple observation explains how to use such corrections.

Suppose the remaining choices realize all integers in $[0,R]$. If
$E_1<=0$, $E_(i+1)-E_i<=R+1$ and $E_l>=H>=0$, the translates
$E_i+[0,R]$ cover $[0,H+R]$. Indeed for a target $t$ take the first $i$ with
$E_i+R>=t$. The previous upper endpoint, if present, is less than $t$, so
$E_i<=t$. The sequence need not be monotone.

== A final adjustment by one

For a current set $A=\{a_1<dots.c<a_(n-1)\}$ put
$ Delta_j=max S_j (A)-min S_(j-1) (A) quad (1<=j<=n-1). $
Complementation gives $Delta_(n-j)=Delta_j$, and subtraction gives
$Delta_(j+1)-Delta_j=a_(n-1-j)-a_j$. Thus $Delta_j$ increases strictly up
to $floor(n/2)$.

#lemma(name: [Unit adjustment])[
  Suppose $h>=2$ and $abs(A)>=2h-1$. Each further point can lower the free
  upper bound at order $h$ by either zero or one, independently of earlier choices.
] <lem-unit>

#proof[
  A free point costs nothing. For a loss of one, take $y=Delta_h>Delta_1=max A$.
  The sets $S_j (A)$ and $y+S_(j-1) (A)$ are disjoint for $j<h$ and meet in exactly
  their common endpoint for $j=h$. Multiplying by the polynomial of any remaining
  free points leaves the loss at order $h$ equal to one.
]

== The common table

Retain $a=abs(B)$, $q=2h+b-a$ and set $W=b+2=V_(h-1)>=35$.
Each row of `data/fifth_rows.txt` consists of six sets, separated by vertical bars.
Pad each set by free points to fourteen points, obtaining $G$. All pair sums
are distinct. With $g_j=abs(S_j (G))$, put
$ d &=364-g_3, & alpha &=1001-g_4-8d, \
  beta &=2002-g_5-28d-6alpha, & gamma &=3003-g_6-56d-15alpha-4beta. $
These are the coefficients of the loss $(1+z)^14-F_G$ in the basis
$T_(14,s)$ for $s=3,...,6$, modulo $z^7$. In each row all six values of $d$
agree, and the rows are indexed by $d=0,...,25$.

Here are the finite checks used in the two arguments. They can be reproduced by
the subset recurrence of @lem-grid followed by multiplication by the free factor.

- For $E=alpha W+beta$, the first entry satisfies $E<=0$, successive increases
  are at most $7W$, and the last entry satisfies $E>=29W$. Check each inequality
  at $W=35$ and compare slopes.
- For the triples $(alpha,10alpha+beta,gamma)$, the first is coordinatewise
  at most $(0,0,0)$, each increase is at most $(7,92,17)$, and the last is at
  least $(27,273,-81)$.

The checks use only the $156$ listed sets. The other points come from chains
on $X_7,X_5$. The supports $(6)$ at order four and $(7,6,5,4)$ at order five
give independent digits through $7,44$ on eighteen points. Using $(6)$,
$(7,6)$ and $(7,6,5,4)$ at orders four, five and six gives digits through
$7,31,44$ on twenty points. These follow from the signed table rule.

#proposition[
  The extension property holds for $h=5,6$ and $b>=33$.
] <prop-small>

#proof[
  *Order five.* Write $q=32n+u$ with $0<=u<32$. Use $n$ fourteen-point sets,
  $n$ eighteen-point chains and $u$ unit adjustments. Here
  $ n>=1, quad b<=66n, quad W<=44n+u+1. $
  Indeed $q>=32$ and $b<=max(q+1,(7q-45)/6)$ by $a<=L$. Substitution of
  $q=32n+u$ gives both bounds.

  Write $V=V_3$. All losses start in degree at least three, so products of two
  losses have no term at degree five. The contributions add exactly. The chains
  and final points give $i W+j$ for $0<=i<=7n$, $0<=j<=44n+u$. These values fill
  an interval starting at zero by the bound on $W$. For any fixed choice of the
  $n$ row indices, a fourteen-point set contributes $d V+E$. Applying the
  observation at the start of this section once per row gives every correction
  from zero through $36n W+44n+u$ in addition to the sum of the $d V$.

  Now $V<=binom(b+4,2)<=36n W$ by the pair count, and
  $3 V_2<=(b+10)V<=3(25n+1)V$ by @lem-ratios. The sum of the row indices
  runs from zero to $25n$, giving all deficits below $V_2$.

  *Order six.* Write $q=34n+l$ with $0<=l<34$. Take $r=n$ if $l<20$ and
  $r=n+1$ otherwise. Use $n$ fourteen-point sets, $r$ twenty-point chains and
  $u=q-14n-20r$ unit adjustments. We have
  $ n>=1, quad b<=70n, quad b+6<=62r, quad W<=44r+u+1. $
  These follow by substituting the two ranges for $l$ in
  $b<=max(q-1,(7q-59)/6)$ and using $q>=34$.

  Put $Q=V_3$ and $P=V_4$. By @lem-ratios and the pair count,
  $ 10W<=P<=binom(b+4,2)<=31r W, quad 625n<=3Q, quad
    Q<=28n P, quad V_2<=22n Q. $
  Indeed $2P>=(q-8)W$ and $3Q>=(q-6)P$. For the upper ratios use
  $3Q<=(b+10)P$ and $4V_2<=(b+14)Q$.

  Only the product of two cubic losses contributes a cross term. Hence, for
  given row indices $d_i$, the cubic terms together contribute
  $ C=sum_(i=1)^n d_i (Q-sum_(j<i)d_j). $
  For each total $D in [0,25n]$ distribute $D$ from left to right, filling each
  row up to $25$ before using the next. The resulting $C(D)$ starts at zero and
  increases by at most $Q$ per step. Also
  $ C(25n)>=25n(Q-25n)>=22n Q>=V_2. $

  The chains and unit adjustments fill $[0,R]$ where
  $ R=7r P+31r W+44r+u, $
  by the bounds on $P,W$. The remaining contribution of a row is
  $ alpha P+beta W+gamma=alpha(P-10W)+(10alpha+beta)W+gamma. $
  The triple check bounds its first value by zero and its increases by
  $7P+22W+17<=R$. The last value is at least $27P+3W-81>=27P$.
  Thus the available correction for each $C(D)$ runs from zero through
  $27n P+R>=28n P>=Q$. These intervals join, as required.
]
