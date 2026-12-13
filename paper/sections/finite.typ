#import "../style.typ": proposition, lemma, proof, rules

= The ten orders from seven to sixteen <sec-finite>

For these orders the main constraint is the number of points available for each
chain. We first use copies of a single short chain. When too few copies fit, we
use small sets that supply the first two digits independently of the later ones.

== Repeated short chains

Use $X_8,X_4$ and set $j=min(h-1,8)$. Starting with one free external point,
use one point at support size $s+1$ while $s+1<j$. The successive digit bounds
are the required prefix of $6,8,8,10$. Then take two steps at support sizes
$j,j-1$ per order up to order $h-1$. At order $h$ take the indicated number of
steps starting at $j$ and decreasing the support size by one at each step.
The signed table computation gives @tab-short.

#figure(
  table(
    columns: 6, align: center, stroke: none, inset: (x: 7pt, y: 4pt),
    table.hline(stroke: rules.top),
    table.header([$h$], [$j$], [Two-step bound], [Final steps], [$d_h$], [Length $N$]),
    table.hline(stroke: rules.mid),
    [7], [6], [16], [4], [29], [23],
    [8], [7], [24], [3], [34], [23],
    [$9,...,16$], [8], [32], [4], [60], [$2h+7$],
    table.hline(stroke: rules.top),
  ),
  caption: [Digit bounds for the twelve-point core $X_8,X_4$.],
) <tab-short>

Let $R=max(28,3h+6)$. If $b>11R$, take $c=ceil(b/R)>=12$ and
$lambda=99/100$. The least possible $b$ is $(c-1)R+1$. At $c=12$, substituting
$b=11R+1$ for the ten values of $h$ gives the following margins $2h+b-L-12N$,
$ 0, quad 21, quad 27, quad 33, quad 39, quad 46, quad 52, quad 58, quad 64, quad 71. $
Increasing $c$ by one increases the guaranteed space by at least $R-ceil(R/7)>=N$.
For each $h$ and $3<=s<=h$, check
$ 100(12R+4p+2)<=(p+1)(100+12 dot 99d_s), quad p=h-s. $
These are $95$ integer comparisons using @tab-short. After moving $100(p+1)$
to the left, the constant term there is $100(3p+1)>0$. Multiplication by $c/12$
and $b<=c R$ give @eq-budget for all $c>=12$.

For $33<=b<=11R$, use
$ c=floor((2h+b-L)/N), quad
  lambda=cases(1 & "if" c=1, 1-1/floor((2c)^3/(10(c-1))) & "if" c>=2). $
Here $c>=1$. This choice is permitted by the interaction bound. Test @eq-budget
for $s=3,...,h$ and keep the pair $(h,b)$ if any comparison fails. Of the
$4146$ pairs tested, $372$ remain. The counts in order of increasing $h$ are
$ 128, quad 54, quad 32, quad 28, quad 27, quad 27, quad 24, quad 20, quad 17, quad 15. $
The smallest and largest $k=2h+b$ among them are $47$ and $269$. This calculation
tests a sufficient inequality. A failed test says nothing about the existence
of an individual set of a specified size.

== Eleven points for two orders

#lemma(name: [Two independent digits])[
  For every $0<=x,y<=13$ there is an eleven-element set $G$ with
  $ F_G (z)=(1+z)^11-x z^3 (1+z)^5-y z^4 (1+z)^3. $
] <lem-grid>

#proof[
  Use row $14x+y$ of `data/mixed_grid.txt`, numbering rows from zero. Check
  that the eleven entries are distinct. Start with $A_0=\{0\}$ and $A_j=emptyset$
  for $1<=j<=11$. For each entry $g$, update $A_j$ in decreasing order of $j$ by
  $ A_j <- A_j union (g+A_(j-1)) quad (j=11,...,1). $
  These sets record sums of subsets of the entries read so far. For each row
  and $0<=j<=11$ the check is
  $ abs(A_j)+x binom(5,j-3)+y binom(3,j-4)=binom(11,j). $
  All $196$ rows pass. For example the last row is
  $ \{0,5,18,26,34,54,73,77,135,136,138\}. $
  Its first six counts are $1,11,55,152,252,293$. Complementation gives
  the other six. The general check is performed in `MixedGrid.lean`.
]

Use $u$ copies from @lem-grid and $v$ chains on $X_8,X_5$ from @sec-tables.
These give the following total digit bounds, provided $11u+(2h+8)v<=2h+b-L$,
$ D_3=D_4=13u, quad D_5=dots.c=D_(h-1)=48v, quad D_h=72v. $
Set $D_0=D_1=D_2=0$. The earlier estimate for identical chains does not apply
directly, since the eleven-point sets use fewer than $2h$ points.

== A common bound for different chains

Let $r=h-3$, $w=2r+b-L$ and $M=10^4$. By @lem-ratios we have
$w V_(i+1)<=r V_i$ for $i>=3$, since $p/(2p+e)$ increases with $p$ and
$e>=b-L$. Compute integers backwards by
$ E_(h+1)=0, quad E_j=M D_j+floor((r E_(j+1))/w)+1 quad (j=h,...,0). $
For $s>=3$ descending induction gives
$ M sum_(i=j)^h D_i V_(s+i)<=E_j V_(s+j). $
Indeed the part with $i>j$ is at most $E_(j+1) V_(s+j+1)$, which is at most
$(floor((r E_(j+1))/w)+1)V_(s+j)$. At $j=0$ this bounds the total deduction
in @lem-interaction, even if we include the chain whose digit is being changed.
Hence we can take $lambda=(M-E_0)/M$ whenever $E_0<=M$.

#proposition[
  The extension property holds for $7<=h<=16$ and $b>=33$.
] <prop-finite>

#proof[
  For each of the remaining $372$ pairs, try the following pairs $(u,v)$ in order,
  $ (1,1),(2,1),(1,2),(2,2),(3,2),(3,3),(4,3),(5,3),(5,4),(6,4). $
  Check the space inequality, $E_0<=M$, and, for $s=3,...,h$ with $p=h-s$,
  $ M(b+4p+2)<=(p+1)(M+D_s (M-E_0)). $
  The numbers first passing at each successive choice are
  $ 155, quad 50, quad 43, quad 52, quad 35, quad 5, quad 20, quad 4, quad 6, quad 2. $
  For example $(h,b)=(7,33)$ admits $(1,1)$. We use $33$ of the $36$ guaranteed
  positions, and $E_0=373$. The bounds from order three through seven are
  $13,13,48,48,72$. The check for all pairs is in `MixedCheck.lean`.
  The displayed inequality and @lem-ratios imply the hypothesis of @prop-fill.
  Thus each successful pair covers every eligible $B$ and the entire interval
  of deficits for that $B$.
]
