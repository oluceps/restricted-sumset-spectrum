#import "../style.typ": proposition, proof

= At most four summands <sec-low>

We now prove the low-order cases. At order four the two tables from @sec-finite
and @sec-small suffice, together with one additional ten-element set. The key
simplification is that two losses starting at degree three cannot interact in
degree four.

#proposition[
  The prescribed interval theorem holds for $0<=h<=4$ and $2h<=k$.
] <prop-low>

#proof[
  Orders zero and one are immediate. For $h=2,3,4$ use the induction in
  @sec-reduction. In each nonempty band, take the first $v$ for which
  $W(v)>=t$. Put $q=k-m-1$. The deficit $W(v)-t$ is smaller than the jump
  at $v$, which by @lem-moving is at most
  $ J=sum_(j=2)^(m-1) binom(q,h-j). $
  At order two $J=1$. At order three $J=q+1$ for $m>=4$, and the $q$ positions
  each allow a unit adjustment by @lem-unit. For $m=3$ we have $J=q$.
  Insert one free point to reach size five and use the other $q-1$ positions.

  *Order four.* Put $b=k-8$. For $b=0$ the doubling argument at the end of
  @sec-central applies using order three just proved. For $1<=b<=6$ use
  @prop-wide and the first two cases of @sec-central. We may thus assume $b>=7$.
  For $m>=5$ use @prop-wide when $b<=max(10,3m-7)$ or when $m=9$ and $b<=23$.
  We do not need its extra case for $m=12$. For $m>=5$ the remaining bands have
  $b>=3m-6$, hence $q=b+7-m>=2m+1$. For $m=3,4$ the same inequality holds
  directly. In particular $q>=10$, with equality possible only at $m=4,b=7$.

  Write $w=b+2=q+m-5$. A separated set of $n$ points with distinct pair sums
  and loss polynomial $x T_(n,3)+y T_(n,4)$ through degree four contributes
  exactly $x w+y$ to the deficit, since the coefficient of degree one on the
  remaining $k-6$ points is $k-6$. These contributions add. For $q>=11$ we use
  $ J<=binom(q+1,2)+1<=(q+5)/2 (q-2)<=(q+5)/2 w. $

  *At least twenty positions.* Write $q=14n+u$ with $6<=u<=19$, so $n>=1$.
  Use $n$ fourteen-point sets from @sec-small followed by $u$ unit adjustments.
  For each fixed row index $x in [0,25]$ the values of $y=alpha$ start at
  a nonpositive value, increase by at most seven per step and end at or above
  $29$. These are the slope checks in @sec-small, so no lower bound on $w$
  is needed here. Starting with $[0,u]$ and using the interval
  observation of @sec-small once per row gives every correction through $29n+u$.
  This is $q+15n>=w-1$, since $m<=(q-1)/2<=7n+9$. The sum of the row indices
  ranges from zero to $25n$, so we obtain every deficit below $(25n+1)w$.
  This suffices because $q<=14n+19$.

  *Eleven to nineteen positions.* Here $m<=9$. For $m=9$ we would have
  $b=q+2<=21$, already covered by @prop-wide. Thus $m<=8$. One set from
  @lem-grid and $q-11$ unit adjustments give $x w+y$ with $0<=x<=13$ and
  $0<=y<=q+2$. Since $q+2>=w-1$ this covers all deficits below $14w>=J$.

  *Ten positions.* Now $w=9$ and $J=55$. The chain on $X_5$ with supports
  $4,3$ at each of orders three and four uses ten points and gives
  $0<=x,y<=7$. To complete $[0,54]$ we need $y=8$ for $0<=x<=5$.
  For $x=0,2,3,4,5$, respectively, take the following row and delete the
  indicated entry in `data/mixed_grid.txt`, counting both indices from zero,
  $ (8,9), quad (111,6), quad (68,6), quad (164,0), quad (181,8). $
  For $x=1$ use
  $ \{0,45,65,77,107,138,145,194,216,275\}. $
  Direct enumeration gives $45,120-x,202-4x$ distinct sums at orders two,
  three and four in each case. These are precisely the required counts.
]
