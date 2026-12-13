#import "../style.typ": lemma, proposition, proof

= The middle orders <sec-central>

It remains to cover $0<=b<=32$. We give the details of the reduction to a
bounded collection of small checks. The main point is that a comparison of two
polynomials at one value of $h$ can certify a whole infinite family of inequalities.
We take $h>=5$, except that the arguments for $1<=b<=6$ also apply at $h=4$.

== Passing from one order to the next

For any base $B$ of size $a<=b$ put $e=b-a$ and write the weights in reverse order,
$ A_i (B)=[z^i]F_B (z)(1+z)^(2i+e)=V_(h-i) (B) quad (0<=i<=h). $
Here $A_0=1$ and $A_1=b+2$. We sometimes have $a>e$, so we use a version
of the ratio estimate valid for all $e>=0$,
$ (i+1)A_(i+1)<=(b+5i+2)A_i. $
Indeed let $C_j=[z^j]F_B (z)(1+z)^(2i+e)$. Apply the marked deletion argument
to the whole set of $b+2i$ points, obtaining $(i+1)C_(i+1)<=(b+2i)C_i$.
Use $(i+e+1)C_(i-1)<=i C_i$ and expand $A_(i+1)$.
For the empty base we write
$ W_i=binom(2i+b,i), quad W_(i+1)/W_i=((2i+b+2)(2i+b+1))/((i+1)(i+b+1)). $

#lemma(name: [Symmetric windows])[
  Suppose $D_h (z)$ is a polynomial of degree at most $2h+b$ with real
  coefficients and $D_(h+1)=(1+z)^2 D_h$. If at some $h_0$ all sums
  $ L_r (h_0)=sum_(j=-r)^r [z^(h_0+j)]D_(h_0) quad (0<=r<=h_0+b) $
  are nonnegative, then $[z^h]D_h>=0$ for every $h>=h_0$.
] <lem-windows>

#proof[
  Larger radii add only zeros. The new central coefficient is $L_0+L_1$.
  Summing Pascal's identity twice gives
  $L_r (h+1)=L_(r-1) (h)+2L_r (h)+L_(r+1) (h)$ for $r>=1$. Thus every window
  stays nonnegative, even if some individual coefficients are negative.
]

== Blocks of three and four points for $1<=b<=10$

By @prop-wide every $m>=5$ is covered, as is $m=4$ for $b<=3$.
For $m=3,4$ the widths $U(m)-U(m+1)$ are respectively $W_(h-2)$ and
$2W_(h-2)$ by @lem-moving.

*Three points and $b<=6$.* Take the five integers $1024+x$ for $x in X_5$.
These encode $Q(X_5)$ and contain a translate of $I_3$. Use one free external point,
then supports $4,3$ at each order from three to $h$. The tables give all digits
from zero to seven. Before the last order we have used $2h$ points. If $b=1$
take only support four at the last order, giving digits through three. Otherwise
take both steps and fill spare positions freely. The weights are $W_i$, and
$W_(i+1)<=8W_i$ by the ratio formula. At $b=1$ the last digit suffices since
$W_1=3$. Thus every deficit below $W_(h-2)$ is attainable. Translate back
to keep the prescribed block.

*Four points and $4<=b<=6$.* The rows of @sec-long are $(2,2)$ and $(1,2,1)$.
Use @lem-terminal with $f=b$, starting at $L_0=2(b+2)$. In round $p>=1$
the B jump is $W_p-W_(p-1)$ and the A jump equals the B peak $W_p$.
Thus we need $W_p-W_(p-1)<=L_(p-1)$ and then $L_p=L_(p-1)+3W_p$.
The margins $L_(p-1)-W_p+W_(p-1)$ for $p=1,2,3$ are $(7,8,22)$,
$(8,6,14)$ and $(9,3,0)$ for $b=4,5,6$, respectively.
For $p>=3$ the ratio formula gives $3W_(p-1)<=W_p$ and
$3W_(p+1)<=14W_p$. Hence $W_(p+1)+W_(p-1)<=5W_p$ and the margins
cannot decrease.

*Both lengths and $7<=b<=10$.* Now use the five-point chain by separation
from a fixed base $B$ of size at most $b$. It gives all deficits of the form
$ d_0+sum_(i=1)^(h-3) d_i A_i (B), quad 0<=d_i<=7 quad (i>0), $
where the upper bound for $d_0$ is $0$ for $e=0$, $3$ for $e=1$ and
$e+5$ for $e>=2$. Indeed we may use zero, one or two steps at the last
order and apply @lem-unit to spare points after separation.
For $B=I_m$, $m=3,4$, the last digit reaches $A_1-1$.
Also $A_2<=binom(b+4,2)<=8A_1$, and the general ratio bound gives
$A_(i+1)<=8A_i$ for $i>=2$. The displayed deficits therefore form an interval.
This handles $m=3$ since $A_i=W_i$.

For $B=I_4$ we have $A_i=W_i-W_(i-2)$ with negative subscripts interpreted
as zero. Writing $p=h-2$, the largest deficit telescopes to
$7(W_(p-1)+W_(p-2))+b-6$. If $h>=13$, substitution into the ratio formula
gives $8W_(p-1)<=35W_(p-2)$ and $10W_p<=43W_(p-1)$. Hence the largest
deficit is at least $2W_p$.

For $5<=h<=12$ take the eight bases $B=I_4 union E$ with
$ E in \{ &emptyset,\{-2\},\{-11,-7\},\{-11,13\},\{-11,-9\}, \
           &\{-11,-6,9\},\{-12,15\},\{-12,-8,8\}\}. $
For each base start with the interval of last digits. For each $i=1,...,h-3$
replace the current set of integers $T$ successively by $T union (T+x)$ for
$x=A_i,2A_i,4A_i$. Translate the result by $U(4)-[z^h]P_B$ and take the union
over the eight bases. In each of the $32$ cases the union contains $[0,2W_p-1]$.
This is the bit-set check `four_checked` in `CompactMasks.lean`.

== Eight points for $11<=b<=23$

It suffices by @prop-wide to consider $3<=m<=8$ and $m+5<=b$. Indeed if
$m+5>b$ in this range of $b$, then $m>=7$ and $b<=3m-7$.
For $a<=9$ and $e>=4$ use a separated chain on $X_8$, one free external point,
support four at order three, and supports five and four at each subsequent order.
The digit bounds are $6$ and $14$, respectively. This costs $2h+4$ points.
After separation, the $e-4$ spare points increase the last digit bound to
$e+10>=A_1-1$. For $i>=1$ we have $A_(i+1)<=15A_i$.
Successive intervals therefore join and the attainable deficits include
$ [0,6V_3+14V_4+14V_5]. $

For shorthand put
$ K_B (c,d)=F_B (z) (c T_(k-a,3)+d T_(k-a,4)+d T_(k-a,5)). $
The endpoint just obtained is $[z^h]K_B (6,14)$. Take $B=I_m union \{m+1\}$.
By @lem-moving every later position of the moving point has at least as many
sums at every order. A bound for its largest jump is the coefficient of $z^h$ in
$ J_m (z)=(1+z)^(k-m-1)sum_(j=2)^(m-1) z^j. $
It is consequently enough to apply @lem-windows to $D_h=K_B (6,14)-J_m$.
Each exponent of a free factor increases by two when $h$ increases by one.

For $b$ in $[11,14]$, $[15,18]$, $[19,23]$, respectively, take $h_0=5,6,7$.
The window sums for these $13 dot 6$ initial rows are nonnegative by
`octet_windows_checked` in `OctetWindow.lean`. The lower orders require only
$84$ checks, namely $h=5$ with $15<=b<=23$ and $h=6$ with $19<=b<=23$,
each for $3<=m<=8$. The lists `octetSeeds` in `OctetSeeds.lean` supply bases
$B$ by adjoining the listed points to $I_m$. Start at $U(m)$ and, for each base,
check $a<=9$, $e>=4$ and that $[z^h]P_B$ reaches the current endpoint. Replace
the endpoint by $[z^h](P_B-K_B (6,14))$. The last endpoint is at most $U(m+1)$.

== A second eight-point set for $24<=b<=32$

By @prop-wide we need only $3<=m<=11$. Allow bases of size $a<=13$,
so $e>=11$. Replace $X_8$ by $(0,4,8,13,31,43,49,55)$. Support size four
supplies $[0,5]$, size five supplies $0,5,8,12$, and size three supplies
$0,4$. Thus sizes $5,4$ together supply $[0,17]$ and sizes $5,4,3$ supply
$[0,21]$. Use support four at order three, then pairs $5,4$ up to order $h-2$.
For the last two orders there are two choices.

- Use $5,4$ and then $5,4,3$. This supplies digits through $17,21$ and leaves
  $e-5$ unit positions. Since $21+e-5>=A_1-1$, it covers all deficits below $18A_1$.
- Use $5,4,3$ for the penultimate digit $18$, then support four. The $e-4$
  unit positions and the last digit through five extend the interval to $18A_1+e+1$.

Now $A_2<=binom(b+4,2)<=18A_1+e+2$ and $A_(i+1)<=18A_i$ for $i>=2$.
The earlier digits join without gaps. In particular the attainable interval
reaches $[z^h]K_B (5,17)$, since $18A_1+e+1>=17A_1+17$.

For each $m$ take the sequence of bases beginning at $I_m$, adjoining to
$I_m$ each successive list in `bridgePath` in `BridgeCheck.lean` separately,
and ending at $I_(m+1)$. For each adjacent pair $B,C$ use
$ D_h=P_C-P_B+K_B (5,17). $
At $h=5$ the window sums are nonnegative for every pair and every $b$ in this
range. There are $97$ transitions across the nine lists, hence $873$ comparisons
and $29682$ window sums. By @lem-windows each comparison persists. For a target
$t>U(m+1)$ take the first transition whose new upper endpoint is below $t$.
The preceding base then realizes $t$. This argument allows the upper endpoints
to increase along parts of the sequence.

== The exact middle

#proposition[
  For $h>=5$ and $0<=b<=32$ the prescribed interval theorem holds.
] <prop-central>

#proof[
  For $1<=b<=32$ the preceding bands and descending induction prove the claim.
  For $b=0$ take $k=2h$. The case $m=k$ is immediate. Otherwise at size $2h-1$
  the two orders $h-1,h$ have the same counts. By the case $b=1$ at order
  $h-1$, including order four, the possible counts with the required
  interval range from $u=h(h-1)+1$ to $v=U_(h-1) (m,2h-1-m)$.
  Adding a free point or using @lem-unit produces $2x$ or $2x-1$ from
  any such count $x$. The new upper bound is $2v$ by symmetry and Pascal's
  identity. To reach the values from $h^2+1$ to $2u$, apply @lem-moving
  with block length $2h-1$ and no remaining free points. Its jumps are at
  most one. Every resulting set contains $I_m$.
]
