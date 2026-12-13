#import "../style.typ": lemma, proof

= Reusing points at several orders <sec-chains>

Put $T_(n,s)=z^s (1+z)^(n-2s)$ for $2s<=n$. Suppose two disjoint $s$-element subsets
of an $n$-element set have equal sums, and that all other coincidences of the same
order on both sides arise by adding common terms or exchanging sides. There is then one coincidence
for each subset of the other $n-2s$ points. In polynomial terms the loss is exactly
$T_(n,s)$. For example, $I_4$ contributes $T_(4,2)$ in @prop-prepare.

We want to prescribe many such losses on the same $n$ points. The desired identity is
#math.equation(block: true, numbering: "(1)")[
  $ F_C (z)=(1+z)^n-sum_s d_s T_(n,s), $
] <eq-chain>
where each $d_s$ can be chosen independently from an interval of integers starting
at zero. We call $d_s$ a _digit_. The important feature of this expression is its
linearity in the digits. If we simply formed a separated union of many sets, their
polynomials would multiply and introduce cross terms.

== Signed representations

Begin with a finite set $Q$ of integers whose subset sums are all distinct, including
those of different orders. A signed representation of $v$ is a choice of coefficients
$epsilon_x in \{-1,0,1\}$ with $sum_(x in Q) epsilon_x x=v$. Its _support size_
and _balance_ are respectively $sum_x abs(epsilon_x)$ and $sum_x epsilon_x$.
Put $delta(r)=-2$ for even $r$ and $delta(r)=1$ for odd $r$. Let $M_r (Q)$
contain zero and every positive integer $d$ for which some $v$ has exactly $d$
representations of balance $delta(r)$, all of support size $r$. This last condition
excludes representations of that balance with any other support size.

For instance, take the five vectors $(1,x)$ with $x in \{0,1,2,4,7\}$. The vector
$(1,3)$ has four signed representations. In the second coordinate these are
$ 0+4-1, quad 1+2-0, quad 1+4-2, quad 0+7-4. $
Each uses three points. There is no one-point representation, and using all five
points would require the two negative entries to sum to $(14-3)/2$.
Thus $4 in M_3$. Vector examples give integer examples by encoding the coordinates
in a radix larger than every absolute coordinate difference between signed sums.
Successive reduction modulo the radix shows that two signed sums agree after
encoding exactly when they agreed before encoding.

== Alternating external points

#lemma(name: [One step of a chain])[
  Write $C_0=sum_(x in Q) abs(x)$. Begin with $Q$ and a positive point larger
  than $4C_0+1$. Add external points of alternating signs, each of absolute value
  greater than $2C_0$. Suppose there are now $e>=1$ external points and let $C$
  be the current set. If $s>=2$, $r=2s-e-1$ and $0<=r<=abs(Q)$, then for any
  $d in M_r (Q)$ we can choose the next point $y$ so that
  $ F_(C union \{y\})=(1+z)F_C-d z^s (1+z)^(abs(Q)-r). $
] <lem-step>

#proof[
  Let $P$ be the sum of the absolute values of the external points and put
  $eta=(-1)^e$. For $d=0$ take $y$ of sign $eta$ and magnitude larger than $P+C_0$.
  Otherwise choose $v$ as in the definition of $M_r$ and set $y=eta(P+v)$.
  We have $abs(v)<=C_0$, so the magnitude condition persists.

  In an equality between two same-size subsets, exactly one of which contains the
  new point, put the coefficient of $y$ equal to $-eta$. The signed sum on the old
  points must then be $P+v$. Every old external point must carry its own sign.
  Missing even one would lose more than $2C_0$, which the core cannot replace.
  The old external signs sum to $1$ for odd $e$ and $0$ for even $e$.
  Including $-eta$, this forces balance $-2$ on the core for odd $e$ and $1$
  for even $e$, exactly $delta(r)$.

  Hence the total support is $r+e+1=2s$, split equally between the two sides.
  In particular $y$ is new, since equality with an old point would give $s=1$.
  We can add any common subset of the $abs(Q)-r$ unused core points. Different
  choices of the representation and the common subset give different elements of
  the intersection at each order. Indeed the external terms on each side are fixed,
  and a sum determines its core subset uniquely on each side. The generating
  polynomial of the intersection is therefore $d z^s (1+z)^(abs(Q)-r)$.
]

After the step the size is $n'=abs(Q)+e+1$, so $abs(Q)-r=n'-2s$. Every later
insertion multiplies the old terms by $1+z$ before making its own subtraction.
Iterating @lem-step proves @eq-chain, with the contributions at order $s$ added
together. Additional free points preserve the formula with the increased value of $n$.

If a stage at order $s$ starts with support size $r$ and uses $l$ points, the
available digits include the sumset
$ M_r (Q)+M_(r-1) (Q)+dots.c+M_(r-l+1) (Q). $
The next order starts with support size $r+2-l$. We may lower this size by inserting
extra free points, respecting the alternating signs. The choices of supports and
the number of points used are independent of the digits. Once the digits have
been chosen, the points can be constructed in their original order.

== Computing the small tables <sec-tables>

For a list $X$ write $Q(X)=\{(1,x):x in X\}$. Different lists use disjoint
coordinate pairs. We shall use
$ X_4 &=(0,1,2,4), quad X_5=(0,1,2,4,7), quad X_7=(0,1,2,4,7,13,24), \
  X_8 &=(0,2,4,7,12,18,29,66), quad Y_8=(0,2,4,7,12,18,29,51). $
Here is a reproducible rule for every signed table used below. For each list, expand
the Laurent polynomial
$ product_(x in X) (1+w u v^x+w u^(-1)v^(-x)). $
Its coefficient of $u^i v^j$ counts signed representations of $(i,j)$ by support
size, marked by $w$. Check that the constant coefficient in $u,v$ is $1$,
which gives distinct subset sums. Retain each coefficient of the form $d w^r$
with $d>0$, recording $(r,i,d)$. Combine records from different lists by adding
support sizes and balances and multiplying counts. Retain counts of balance
$delta(r)$ and adjoin zero. This requires at most $3^8$ sign choices for any one
of the displayed lists.

As an illustration, on the two lists $X_8,X_5$, the sum of the tables of widths
$8,7$ contains $[0,48]$. Adding the tables of widths $6,5$ extends this to $[0,72]$.
Thus starting at order five, taking two steps at each order below $h$ and four at
$h$ gives
$ 0<=d_5,...,d_(h-1)<=48, quad 0<=d_h<=72. $
The number of points is $13+1+2(h-5)+4=2h+8$. We return to this construction
when the orders three and four are supplied separately.
