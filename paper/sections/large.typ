#import "../style.typ": lemma, proposition, proof, rules

= Orders at least seventeen <sec-large>

We now prove the extension property for $h>=17$ and $b>=33$. We first describe
two families of chains, then check the space and weight inequalities. The last
digit must be large because $V_(h-1)=b+2$ and $V_h=1$. In contrast, only six
units per chain are needed at order three.

== Two eight-point sets

For $17<=h<=44$ take the two lists $X_8,Y_8$ of @sec-tables. Start with a free
external point. At orders $s=3,...,j-1$ use one point with support size $s+1$.
The digit bounds are $6$ at order three, $8$ from four through seven and $12$
thereafter. At orders $j,...,h$ use two points with support sizes $j+1,j$.
At order $h$ add a third point of support size $j-1$. The signed table rule
of @sec-tables gives the following intervals, with lower endpoint zero in each case.

#figure(
  table(
    columns: 5, align: center, stroke: none, inset: (x: 9pt, y: 4pt),
    table.hline(stroke: rules.top),
    table.header([Orders $h$], [$j$], [$d_j,...,d_(h-1)$], [$d_h$], [Points per chain]),
    table.hline(stroke: rules.mid),
    [$17,...,21$], [12], [48], [90], [$2h+5$],
    [$22,...,44$], [10], [100], [180], [$2h+7$],
    table.hline(stroke: rules.top),
  ),
  caption: [Upper bounds on independently selectable digits for the two eight-point sets.],
) <tab-twin>

The point count is $16+1+(j-3)+2(h-j)+3=2h+17-j$. Take
$ c=ceil((2b)/(7h-11)) $
copies. To check that they fit, let $N=2h+17-j$. We need $c N<=2h+b-L$.
For $c=1$ we have $b-L>=22$. For $c>=2$ use the smallest possible
$b=floor(((c-1)(7h-11))/2)+1$, since $b-L$ is nondecreasing. For $c=2$ direct
substitution for $17<=h<=44$ suffices. When $c$ increases by one the minimum
$b$ increases by at least $g=floor((7h-11)/2)$, so $b-L$ increases by at least
$g-ceil(g/7)>=N$.

== A binary construction for unbounded orders

#lemma(name: [Binary choices])[
  For every $t>=1$ there is a set of $6t$ vectors with distinct subset sums.
  For $1<=n<=t$ and $1<=d<=2^n$ a vector can be chosen with exactly $d$ signed
  representations, all of balance zero and support size $4n$.
] <lem-binary>

#proof[
  For each $i=0,...,t-1$ take two triples
  $ a, quad a+c, quad a+2c+2^i w. $
  Here $a,c$ are private basis vectors for each triple and $w$ is common to all
  triples. Zero in both private coordinates forces all three signs to vanish.
  For private coordinates $(0,1)$ the only sign choices are $(-1,1,0)$ and
  $(0,-1,1)$. Their contributions along $w$ are $0$ and $2^i$.

  Prescribe $(0,1)$ in both triples for each $i<n$, zero in all other private
  coordinates, and $d-1$ along $w$. The choices correspond exactly to pairs of
  integers $0<=x,y<2^n$ with $x+y=d-1$. There are $d$ such pairs. Each active
  triple has two nonzero signs of opposite sign.
]

Let $h>=45$. Use the core of @lem-binary together with the two lists $X_8$
and $(1,3,9,27,81,243,729)$, all in separate coordinates. The two lists alone
give a choice of multiplicity one at every support size from one through fifteen,
all digits through six at size four and all digits through eight at sizes five
through twelve. These are small signed table checks as in @sec-tables.
Set
$ t=min(floor((h+3)/6),floor(b/4)), quad c=ceil((3b)/(10h)). $
At each order $s=3,...,h$ use a single nontrivial step at support size
$r_s=min(s+1,4t+15)$. Start with one free external point and add a free point
between successive steps whenever the support size stays constant. We obtain
$ d_3=6, quad d_s=8 quad (4<=s<=11), quad
  d_s=2^min(t,floor(s/4)) quad (12<=s<=h) $
as digit bounds. Indeed in the last range, with $n=min(t,floor(s/4))$, we have
$1<=r_s-4n<=15$. Use multiplicity one on the two lists at that support size
and the desired multiplicity on the binary part. The balances agree because
$4n$ is even. A zero digit always uses a free point.

The total length is
$ N=15+6t+2h-r_h=max(2h+2t,h+14+6t). $
For $c=1$ we have $2t<=b/2<=b-L$ and $14+6t<=h+17$.
For $c>=2$ we have $3b>10(c-1)h$, so $b>150$ and $7(b-L)>=6b-25$.
Using $3N<=7h+6$, we find that the desired inequality
$c N<=2h+b-L$ follows from $(11c-18)h>=42c+75$, which holds already at
$c=2,h=45$ and increases in strength with either parameter.

== Verifying the weights

#proposition[
  The extension property holds for $h>=17$ and $b>=33$.
] <prop-large>

#proof[
  Both constructions have $d_3=6$, $d_s<=8 dot 2^(s-4)$ for $s>=4$, and length
  at least $2h$. Take $lambda=1$ if $c=1$ and $lambda=5/6$ otherwise.
  In both cases $2b<=c(7h-11)$, since $(20h)/3<=7h-11$ for $h>=45$.

  *The first digit.* We need $V_2<=(1+6lambda c)V_3$. If $b+4<=3h$,
  @lem-ratios gives $V_2<=7V_3$. Otherwise $b>=3h-3$ and $3a+h-2<=b$
  by the bound on $a$. With $p=h-3$ this gives $2(a+p+1)<=p+e+1$.
  The middle bound in @lem-ratios reduces the claim to
  $ 2b+7h-17<=2(h-2)(1+6lambda c). $
  Substituting $2b<=c(7h-11)$ proves this for $c=1$. For $c>=2$ the remaining
  margin is at least $3c(h-3)-5h+13>=0$.

  *The two eight-point sets.* For $4<=s<=7$ we have $b<=5c(p+1)$, and
  for $8<=s<j$ we have $b<=8c(p+1)$, by $p=h-s$ and the bound on $2b$.
  Thus $V_(s-1)/V_s$ is at most $4+5c$ and $4+8c$, respectively.
  Both are at most $1+lambda c d_s$. For $s>=j$ we have $b+1<=75c$ in
  the first row of @tab-twin and $b+1<=150c$ in the second.
  This proves the last step. At earlier steps with $s>=j$ use $p>=1$ and
  $V_(s-1)/V_s<=4+(b-2)/2$, which is at most $1+40c$ or $1+83c$, respectively.

  *The binary construction.* Here $t>=8$ and
  $2^t>=24t+9>=min(b+1,4h+1)$. The first inequality follows by induction
  from $t=8$, the second from the definition of $t$. When $s>=12$ and
  $4t<=s$, the digit bound is $2^t$. We have $lambda c 2^t>=b+1$ by
  $3b<=10c h$ and the choice of $lambda$ (for $c=1$ we have $b<=4h$).
  Since $V_(s-1)/V_s<=b+2$, this suffices.
  For $4<=s<=15$ we have $10h<=15(p+1)$, so $b<=5c(p+1)$ and $d_s>=8$.
  For the remaining steps $16<=s<4t$, whence $d_s>=16$ and
  $10h<=33(p+1)$ by $6t<=h+3$. Now $b<=11c(p+1)$, so the ratio is at most
  $4+11c<=1+lambda c d_s$. This proves all the inequalities of @prop-fill.
]
