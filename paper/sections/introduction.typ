#import "../style.typ": theorem, corollary, proof, rules

= Introduction <sec-intro>

Can thirteen integers have exactly a thousand distinct sums of five different elements?
If so, how many of the thirteen can be consecutive? The set
$ \{0,1,2,3,4,8,247,262,767,849,878,937,1236\} $
gives a positive answer to the first question. The run of five consecutive integers is
as long as possible. Six consecutive integers would force the number of sums down to
at most $825$. We shall see why the second question helps answer the first.

For a finite subset $A$ of an abelian group, put
$ S_h (A) = lr(\{ sum_(x in X) x mid(|) X subset.eq A, quad abs(X)=h \}). $
Thus $S_0 (A)=\{0\}$. We write $[u,v]$ for an integer interval, empty if $u>v$.
Nathanson @nathanson[Problems 1 and 5] asks which sizes occur when the order $h$
and the size $k$ of the set are prescribed.

#theorem(name: [Integer spectrum])[
  For every pair of integers $0 <= h <= k$,
  $ lr(\{abs(S_h (A)) mid(|) A subset.eq ZZ, quad abs(A)=k\})
    = [h(k-h)+1, binom(k,h)]. $
] <thm-spectrum>

The endpoints are classical. An arithmetic progression minimizes the number of sums.
Distinct powers of two attain the maximum. The content of @thm-spectrum is that there
are no gaps, even when $h$ grows with $k$.

== A stronger statement

Let $I_m=[0,m-1]$. If $A$ contains $I_m$, we can sort the sums by the subset chosen
outside $I_m$. For each fixed outside subset of size $h-j$, the remaining $j$ terms
give exactly $j(m-j)+1$ possibilities. Adding these counts gives the upper bound
$ U_h (m,r) = sum_(j=0)^min(h,m) binom(r,h-j) (j(m-j)+1), quad r=k-m. $
Here and throughout, a binomial coefficient is zero if its lower index is negative
or exceeds its nonnegative upper index.

#theorem(name: [Prescribed interval])[
  Fix $0 <= m <= k$, $0 <= h <= k$ and $a in ZZ$. As $A$ ranges over the $k$-element
  subsets of $ZZ$ containing $a+I_m$, the values of $abs(S_h (A))$ form precisely
  $ [h(k-h)+1, U_h (m,k-m)]. $
] <thm-block>

Taking $m=0$ proves @thm-spectrum. In fact $m=3$ gives the same upper endpoint
whenever $k>=3$, since the subsets of $I_3$ of any one size have distinct sums.
Thus one may prescribe three consecutive integers at no cost. The first change occurs
at $m=4$, where $0+3=1+2$ costs one sum for each choice of $h-2$ outside points.

#corollary(name: [Longest run])[
  Given $h,k,t$ with $t$ in the interval of @thm-spectrum, the longest possible run
  of consecutive integers in a witness for $t$ has length
  $ max lr(\{m in [0,k] mid(|) t <= U_h (m,k-m)\}). $
] <cor-run>

#proof[
  Any run gives the corresponding upper bound. For the largest admissible $m$,
  @thm-block produces a witness containing that run.
]

#figure(
  table(
    columns: 12, align: center, stroke: none, inset: (x: 4.2pt, y: 4pt),
    table.hline(stroke: rules.top),
    [$m$], [13], [12], [11], [10], [9], [8], [7], [6], [5], [4], [3],
    table.hline(stroke: rules.mid),
    [$U_5$], [41], [69], [114], [184], [288], [432], [615], [825], [1035], [1203], [1287],
    table.hline(stroke: rules.top),
  ),
  caption: [Upper endpoints for $k=13$, $h=5$. The target $1000$ first becomes possible
    when the prescribed run shrinks from six points to five.],
) <tab-runs>

The same answer holds for a prescribed progression $a+d I_m$ with integer $d!=0$.
The upper bound follows by sorting the sums as before. Applying $x mapsto a+d x$
to a witness containing $I_m$ preserves the number of sums.

== Earlier work and the proof strategy

We use the numbering of arXiv:2411.02365v5 for @nathanson. Nathanson
@nathanson[Theorem 6] settled the two-term case. For sums with repetitions
allowed, Rajagopal @rajagopal[Theorem 1.4] obtained a classification for fixed order and
sufficiently large sets. He asked for an analogue for restricted sums @rajagopal[§5.3].
Knowledge Sense @threshold[Theorem 1.1] obtained @thm-spectrum for $h>=2$ and
$k >= (2h)^80$, with witnesses in an interval of length polynomial in $k$ for
each fixed $h$. We use their ideas of separation, an interval with one moving
point and linear relations between sums @threshold[Lemmas 2.3, 4.5 and 4.2].
For $h=4$ and $k>=9$, the sets $[0,k-2] union \{L\}$ in the sharpness example
of @wang[Theorem 1.8] realize every size from $4k-15$ to $7k-30$. Bhanja and
Pandey @bhanja studied a related family of an interval with one additional point.
Here the aim is to remove the size threshold and prescribe an interval in the set.
Our earlier work @triple @fourfold @low treats low orders. We retain the induction
on the length of a prescribed interval from @low and give a self-contained proof.
For four summands, @sec-low reuses the tables for higher orders.

There are two difficulties in passing to all orders. First, when $k$ is close to $2h$,
few points remain for a construction after we have set aside points for the two sides
of an equality of sums. Second, even when there are many points, a coincidence at
order three propagates to higher orders. Two such coincidences can interact from
order six onwards.

We keep $k$ fixed and decrease the length $m$ of the prescribed interval. At each
step only the sizes between consecutive upper bounds need attention. Near the middle
order we control the overlaps of two sets of sums at their endpoints. Further from
the middle we move one point until the upper bound just passes the target. We then
arrange coincidences of successively higher orders. Several orders can use the same
points, and a bound on the interaction between different sets of points keeps the
successive ranges connected. In the final finite calculation the objects we check
are families of constructions, each of which works for a whole interval of targets.
