#import "../style.typ": lemma, proposition, proof

= Adding points on alternate sides of the interval <sec-long>

We now return to the bands $U(m+1)<t<=U(m)$ for which setting aside a large
core would use too many points. We work directly with the two ends of the
restricted sumsets. Through @prop-wide we allow $h>=4$ and $4<=m<k$.

== The two rows of overlaps

On adding a point $y$ to $A$, define
$ E_j=abs(S_j (A) inter (y+S_(j-1) (A))) quad (j>=1). $
If there will be $l$ more points, the decrease of the free upper bound is
$sum_j E_j binom(l,h-j)$. The decreases telescope, regardless of the later
choices. To insert on the left, first reflect in the midpoint of $I_m$ and
reflect back after the insertion. This preserves all counts.

Start with $I_m$. When there are $i$ points on each side, add a right point
(step A), then a left point (step B). Use $Delta_j$ from @sec-small in the
coordinates of the current insertion. The following rows give all the nonzero
overlaps, with $t>=0$ an integer parameter and $x_+=max(x,0)$.

- In A put $y=Delta_(i+1)+1+t$. For $0<=x<=m-3$ the overlap at order
  $i+2+x$ is $(P_x-t)_+$, where $P_x=(x+1)(m-2-x)$.
- In B put $y=Delta_(i+2)+t$. For $0<=x<=m-2$ the overlap at order
  $i+2+x$ is $(Q_x-t)_+$, where $Q_x=x(m-2-x)+1$.

To verify the formulas, the intersection at order $j$ lies between
$y+min S_(j-1) (A)$ and $max S_j (A)$. Its length is at most
$(Delta_j+1-y)_+$. Subtracting the extreme sums gives the displayed lengths,
and symmetry of $Delta_j$ excludes the orders outside the two rows. To see
equality, keep all $i$ upper external points in the first sum and take $x+2$
points from the interval. This fills an interval ending at $max S_j (A)$.
In the second sum keep all lower external points and take $x+1$ block points
in A or $x$ in B. This fills an interval starting at the other endpoint.
The block formula of @sec-reduction gives lengths at least the required overlap
on both sides. In particular the rows are independent of the actual external points.

For a row $D$ and $p=h-i-2$, put
$ H(D,l,p)=sum_x D_x binom(l,p-x), quad J(D,l,p)=sum_(x:D_x>0) binom(l,p-x). $
We use $H$ for the largest decrease and $J$ for the largest jump as $t$ decreases
in unit steps. If subsequent choices realize all deficits in $[0,L'-1]$, the row
can be prepended whenever $J<=L'$. The resulting interval has length $L'+H$.
This follows by joining the translates of $[0,L'-1]$. We will apply this rule in
reverse order. The first A step at $t=0$ extends $I_m$ to $I_(m+1)$, so its
maximum alone is $U(m)-U(m+1)$.

== Two terminal choices

We sometimes stop alternating after $h-2$ pairs. There remain $f=b-m+4$
points. In this case the numbers of later points at steps A and B in round $p$
are respectively $f+2p-1$ and $f+2p-2$. We write $H_A (p),J_A (p),H_B (p),J_B (p)$
for the corresponding quantities.

#lemma[
  If $m>=4$ and $f>=2$, the final $f$ points can supply an interval of deficits
  starting at zero of length $2(b+2)$.
] <lem-terminal>

#proof[
  Add a free point on the right or take $y=Delta_(h-1)$. In the second case the
  overlaps at orders $h-1,h$ are $1,m-1$, respectively, and all lower overlaps
  vanish. This follows from the same endpoint computation, now with $h-2$ external
  points on each side. The cost is $(f-1)+(m-1)=b+2$.
  Add a second right point $Delta_h+1-d$, recomputing $Delta_h$ after the first
  insertion. For $0<=d<=m-1$ the overlap is exactly $d$ at order $h$ and zero
  below it. Indeed both endpoint intervals have length $m$ and
  $Delta_h-Delta_(h-1)=m-1$. By @lem-unit the last $f-2$ positions supply
  every integer through $f-2$. Thus the second and later insertions give
  $[0,m+f-3]=[0,b+1]$, which joins the two choices at the first insertion.
]

== Intervals with $b<=3m-7$ and a few boundary cases

#proposition[
  The band for $I_m$ is filled in each of the following ranges.
  + $m>=4$ and $b<=2m-5$.
  + $m>=5$ and $b<=max(10,3m-7)$.
  + $m=9$ and $b<=23$, or $m=12$ and $b<=32$.
] <prop-wide>

#proof[
  Whenever A is followed by B, Pascal's identity expands the jump of A with
  coefficients $1,2,...,2,1$. These are bounded by the row $Q$, so B supplies
  at least that much. The only comparison needing attention is the jump of B.
  If the next step is A and there are $N$ points after that A, put
  $C_x=binom(N,p-x)$, where $p$ refers to B. Then $N=f+2p-3$. By one
  Pascal expansion the jump of B minus the peak of the next A is
  $ C_0+C_(m-1)-sum_(x=1)^(m-2)(P_(x-1)-2)C_x. $
  Also $C_(m-1)<=C_(m-2)$ by $2p=N+m-1-b$.

  *First range.* Alternate to the end. The last jump is at most one. A penultimate
  B has jump at most the last A peak plus one, since its jump can be two only
  at an interior index with $P_(x-1)>=2$. Otherwise a following A with at least
  one successor supplies its own peak plus its jump plus one, by the preceding
  comparison for A. It suffices that
  $ C_0+C_(m-1)<=(m-3)C_1+C_(m-2)+1. $
  For $p<=0$ or $p>N$ this follows at once. For $p=1$ use $N=f-1<=m-2$.
  For $p>=2$ use $C_0/C_1=1+(f-2)/p<=m-3$ if $m>=5$, and also if
  $m=4,f<=2$. For $m=4,f=3$ we have $N=2p$. Check $p=2$ directly.
  For $p>=3$, multiplying $C_1+C_2-C_0-C_3$ by $(p-1)p(p+3)$ gives
  $(4(p-3)^2+14(p-3))C_2>=0$.

  *Second range.* It remains to treat $m<=f<=2m-3$ and the two extra
  values $f=8,9$ at $m=5$. Stop after $h-2$ pairs and use @lem-terminal.
  The length at the start of round $p$, after prepending both steps, will be
  at least $H_A (p)+J_A (p)+2(f+1)$. For $p=0$ interpret this as the inequality
  $2(m+f-2)>=(m-2)+1+2(f+1)$, which holds since $m>=5$.
  For the induction from $p-1$ to $p$, the comparison for A is automatic.
  In the comparison for B the coefficient $P_1-2=2m-8$ supplies two extra
  copies of $C_2$. Thus it suffices to check
  $ C_0<=(m-3)C_1+2C_2+2(f+1). $
  For $f<=2m-3$ the cases $p=1,2$ follow from $N=f-1,f+1$, respectively.
  For $p>=3$ the first term suffices if $f-2<=(m-4)p$. The remaining
  triples $(m,f,p)$ are $(5,6,3),(5,7,3),(5,7,4),(6,9,3)$, which satisfy
  the displayed inequality by substitution.

  *Extra values and third range.* For $(m,f)$ with $m=5$, $f=8,9$, check
  rounds $1<=p<=6$ directly. For $m=9$, $16<=f<=18$ check through $p=3$,
  and for $m=12$, $22<=f<=24$ through $p=2$. In each check start at
  $L'=2(m+f-2)$, compare $J_B (p)<=L'$, add $H_B (p)$, compare $J_A (p)<=L'$,
  add $H_A (p)$, and check the claimed length. All are integer comparisons
  independent of $h$. Subsequently $f-2<=(m-4)p$ applies.
]

== Extending the range to $b<=7m-19$

We now take $h>=5$. The two choices of @lem-terminal can be repeated if we keep track of a small
part of each sumset near its largest element. We need this when
$m>=8$ and $2m-2<=f<=6m-15$.

#lemma(name: [Repeated right insertions])[
  After $h-2$ pairs of alternating insertions, the $f$ remaining positions supply
  every deficit in $[0,(2m-6)(b+2)-1]$ whenever $f>=2m-2$ and $m>=8$.
] <lem-right>

#proof[
  For the current set $A$ with $a$ points above the block, write
  $ T_j=max S_j (A), quad M_j=lr(\{v>=0 mid(|) T_j+v in S_(j+1) (A)\})
    quad (0<=j<=a). $
  We maintain $I_m subset.eq M_j subset.eq A$ and $abs(M_j)=m+a-j$.
  This holds initially. A new negative point cannot change the indicated upper
  sums, since a sum using it is strictly below $T_j$. A new largest point $y$
  with $y>=max S_2 (A)$ gives $M'_(j+1)=M_j$. Indeed $T'_(j+1)=y+T_j$ and
  an old $(j+2)$-sum is at most this value by removing two terms. Equality
  introduces only $0$, already in $M_j$. The new $M'_0$ consists of all
  nonnegative points. For the first right point, $y>=m$ suffices since the
  excess of any old two-term sum over $y$ lies in $I_m$ whenever nonnegative.
  All subsequent A steps have $y>max S_2 (A)$ by the formula for $Delta_j$
  and the presence of a negative point.

  With $h-2$ points on either side, one A step gives any cost in $[0,m-2]$.
  From now on insert only on the right. Set $j=h-1$, $u=min S_(h-2) (A)$
  and take $y=T_j-u+epsilon$, $epsilon>=0$. Since $h>=5$ we have
  $Delta_j>Delta_2>=max S_2 (A)$, so the invariant persists. If $a=j+l$,
  the order-$h$ overlap is the size of
  $ lr(\{v in M_j mid(|) u+v-epsilon in S_(h-1) (A)\}). $
  For $epsilon=0$ this is $m+l$, since the $h-2$ negative points sum to $u$
  and every member of $M_j$ is nonnegative. There is one overlap at order
  $h-1$ and none below, giving total cost $m+l+f-2-l=b+2$.
  For $epsilon>0$ only order $h$ contributes. The size lies between
  $(m-epsilon)_+$ and $(m-epsilon)_++l$, by counting the block points first.
  Thus the second right insertion supplies $[0,m-1]$, and the third at
  $epsilon=1$ supplies either $m-1$ or $m$.

  Write the target as $r(b+2)+d$ with $r<=2m-7$ and $0<=d<b+2$.
  If $d<m$, use the first two points for $d$. Otherwise use them for
  $min(d-m,2m-3)$, then take $epsilon=1$ at the third step. What remains
  of $d$ lies in $[0,f-r-3]$, since $f-r-3>=2$ and
  $d<=m+f-3<=3m-4+f-r-3$. Now take $r$ steps of cost $b+2$ and
  finish by @lem-unit.
]

#proposition[
  If $b>=33$ and $b<=7m-19$, the band for $I_m$ is filled.
] <prop-long>

#proof[
  By @prop-wide we may assume $3m-6<=b<=7m-19$. Hence $m>=8$ and
  $2m-2<=f<=6m-15$. Start the backwards calculation with length
  $(2m-6)(b+2)$ by @lem-right. In B steps for $p>=3$ restrict the displacement
  to $t>=1$, replacing $Q_x$ by $Q_x-1$ and removing both end entries of its
  jump. Denote this shortened row by $Q'$.

  For $p=1,2$ the A jumps are covered by the following B peaks. The first B
  jump is $f+1$, within the initial length. For $p>=3$ the shortened B jump
  is bounded termwise after one Pascal expansion by the next A peak.
  For the B jump at $p=2$ and the A jump at $p=3$, let $H_2,H_3$ be the
  available length just before prepending the step, minus its jump.
  Set $x=m-8$, $y=f-2m+2$, $g=6m-15-f$ and $v=2x+y$.
  Expanding the two rows gives
  $ 6H_2 &=12x^2+84x+72+g(3v+54), \
    6H_3 &=84x^2+594x+396+g(v^2+68x+40y+390). $
  Both are nonnegative.

  For an A jump at $p>=4$ use $N=f+2p-3$, $C_x=binom(N,p-x)$.
  Expand its coefficients twice by Pascal's identity and those of the shortened
  B peak once. The jump has coefficients $1,3,4,...,4,3,1$. The sum of that
  B peak and the next A peak has coefficients $Q'_x+Q'_(x-1)+P_(x-1)$,
  with missing entries set to zero. The surplus at $x=1$ is $2m-8$, at
  $x=2$ it is at least nine, and at $x=m-2$ at least one. Thus
  $C_(m-1)<=C_(m-2)$ leaves only
  $ C_0<=(2m-8)C_1+9C_2. $
  Since $C_0/C_1=1+(f-2)/p$, the first term suffices except possibly
  at $p=4$, $m=8,9$. There $C_0/C_1<=35/4,41/4$, respectively, and
  $C_1/C_2<=36/3,42/3$, respectively. This proves the comparison and
  finishes the induction.
]
