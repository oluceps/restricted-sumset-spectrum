#import "../style.typ": lemma, proposition, proof, rules

= From intervals to a deficit <sec-reduction>

== Counting and separation

Write $sigma(X)=sum_(x in X)x$. Complementation sends $S_h (A)$ bijectively onto
$S_(k-h) (A)$ by $x mapsto sigma(A)-x$. Translation of $A$ by $a$ translates its
$h$-fold sums by $h a$. We may therefore take the prescribed interval to be $I_m$
and, by symmetry, work with $2h<=k$.

To see the lower bound, list the elements of $A$ in increasing order. Start at
the index tuple $(1,2,...,h)$ and increase the last index one step at a time
until it reaches $k$, then the preceding one until it reaches $k-1$, and so on.
Each of the $h(k-h)$ steps strictly increases the sum. On $I_m$, with $j$ indices
in place of $h$, each step adds exactly one. Consequently
$ S_j (I_m) = [binom(j,2), j m-binom(j+1,2)] quad (0<=j<=m). $
This proves the count used in @thm-block. The one empty sum covers order zero.

For a finite integer set $B$ define its polynomial
$ F_B (z) = sum_(j=0)^abs(B) abs(S_j (B)) z^j. $
The coefficients are symmetric by complementation. We use $[z^j]P$ for coefficient
extraction, with value zero outside the degrees of $P$, and $P ≼ Q$ for
coefficientwise comparison.

#lemma(name: [Separation])[
  Given finite integer sets $B$ and $C$, there is an affine copy $C'$ of $C$ disjoint
  from $B$ such that $F_(B union C')=F_B F_C$. The copy can be taken entirely positive.
] <lem-separation>

#proof[
  Choose an integer $N$ larger than twice the sum of the absolute values of all
  elements of both sets, and larger than $1$. Send $c$ to $N^2+N c$. A sum in
  the union has the form $x+N y+N^2 j$, where $x$ is a sum from $B$, $y$ a sum
  from $C$, and $j$ the number of terms from $C$. Reduction modulo $N$ determines
  $x$ uniquely. Subtracting $x$ and dividing by $N$ determines $y$ in the same way,
  hence also $j$. At any fixed total order the triples are therefore in bijection
  with the distinct sums. Counting them gives the product.
]

Call a point added by separation a _free point_. For $abs(B)<=k$ put
$ P_B (z)=F_B (z)(1+z)^(k-abs(B)), quad U(m)=[z^h]P_(I_m) (z). $
Sorting by the outside subset shows that every $k$-element extension of $B$ has at
most $[z^h]P_B$ sums of order $h$. Free points attain this bound simultaneously at
all orders. In particular $U(m)=U_h (m,k-m)$, and the symmetry of $P_(I_m)$ justifies
the same reduction to $2h<=k$ for the upper endpoint.

== Induction at fixed cardinality

At $m=k$ the interval itself realizes the lower endpoint. Every witness containing
$I_(m+1)$ contains $I_m$. It follows by descending induction that it suffices, for
each $m<k$, to realize precisely the new targets
$ U(m+1)<t<=U(m). $ <eq-band>
The band is empty for $m<3$. Fix $m>=3$ and put $B_v=I_m union \{v\}$ for $v>=m$,
$q=k-m-1$ and $W(v)=[z^h]P_(B_v)$.

#lemma(name: [One moving point])[
  For $v>=m$,
  $ W(v)=U(m)-sum_(j=2)^(m-1) binom(q,h-j) max(0,j(m+1-j)-v). $
  In particular $W(m)=U(m+1)$ and $W(v)=U(m)$ for all sufficiently large $v$.
] <lem-moving>

#proof[
  The two intervals $S_j (I_m)$ and $v+S_(j-1) (I_m)$ have intersection of size
  $max(0,j(m+1-j)-v)$ for $1<=j<=m$. This follows by subtracting the left endpoint
  of the second interval from the right endpoint of the first and adding one.
  The expression vanishes for $j=1,m$. Count the union and multiply by $(1+z)^q$.
]

For the target $1000$ in @tab-runs, the successive values of $W(v)$ for $v=5,...,9$
are $825,888,951,1014,1035$. The first value above the target is $1014$.
The seven points beyond $I_5 union \{8\}$ in the opening example therefore account
for a loss of exactly fourteen sums. This is the _deficit_ we need to prescribe.

== Preparing the short intervals <sec-prepare>

Write $b=k-2h$. For a fixed set $B$ of size $a<=b$ put $q=k-a$. We measure
the effect of coincidences at order $s$ by
$ V_s (B)=[z^(h-s)]F_B (z)(1+z)^(q-2s) quad (0<=s<=h). $
We set $V_s=0$ for $s>h$ and suppress $B$ when it is fixed. The free points alone
give $V_s>0$ for $s<=h$. In particular $V_0=[z^h]P_B$ and $V_h=1$.

#proposition(name: [Preparation])[
  Suppose $h>=5$, $b>=33$, $m>=3$ and $7m<=b+18$. Put
  $ L=max(11,floor((b+25)/7)). $
  For every $U(m+1)<t<=U(m)$ there is a set $B$ of nonnegative integers containing
  $I_m$, of size at most $L$, with
  $ 0<=V_0 (B)-t<V_2 (B). $
] <prop-prepare>

#proof[
  Take the first $v$ with $W(v)>=t$ and write $B=B_v$, $q=k-m-1$.
  By @lem-moving the excess $D=W(v)-t$ is strictly smaller than
  $ J=[z^(h-2)](1+z)^q (1+z+...+z^(m-3)). $
  Write $R=(1+z)^4(1+z+...+z^(m-3))$. For $m>=7$ we have $R ≼ F_(I_(m+1))$.
  Indeed at degrees $0,1,2$ the coefficients of $R$ are at most $1,5,11$,
  respectively. Between degrees $3$ and $m-2$ they are at most $16$, whereas
  $j(m+1-j)+1>=3(m-2)+1>=16$. Symmetry handles the other end.
  For $3<=m<=6$ the weaker bound $2R ≼ 3 F_(I_(m+1))$ follows by direct
  expansion. The general lower bound gives $F_(I_(m+1)) ≼ F_B$.
  Taking coefficients after multiplication by $(1+z)^(q-4)$ yields
  $ J<=V_2 (B) quad (m>=7), quad 2J<=3V_2 (B) quad (m>=3). $

  If $D<V_2 (B)$ we are done. Otherwise $m<=6$. Replace four free points by a
  separated copy of $I_4$ to form $B'$. Since $F_(I_4)=(1+z)^4-z^2$, this
  lowers $V_0$ by exactly $V_2 (B)$. The new deficit is nonnegative and less than
  $frac(1,2)V_2 (B)$. Moreover $2 F_(I_4) ≽ (1+z)^4$, so $2V_2 (B')>=V_2 (B)$.
  Here $q>=8$, and $abs(B')=m+5<=11$. Without the replacement
  $abs(B)=m+1<=floor((b+25)/7)$. Both choices satisfy the required bound.
]

We shall say that the _extension property_ holds at $(h,b)$ if for every nonnegative
integer set $B$ with $abs(B)<=L$ and every integer $0<=D<V_2 (B)$ there is an
extension $A supset.eq B$ of size $2h+b$ with $abs(S_h (A))=V_0 (B)-D$.
By @prop-prepare this one assertion handles every short interval for these parameters.

== Guide to the cases

After complementation, use the first applicable row of @tab-cases. In the last
three rows the common task is to prove the extension property. The constructions
in @sec-chains and the estimates in @sec-weights explain how to do this without
enumerating the individual targets.

#figure(
  table(
    columns: (1.05fr, 1.55fr, auto), align: left, stroke: none, inset: (x: 5pt, y: 4pt),
    table.hline(stroke: rules.top),
    table.header([Condition], [Method], [Result]),
    table.hline(stroke: rules.mid),
    [$h<=4$], [Unit steps and small sets], [@prop-low],
    [$b<=32$], [Overlaps and symmetric windows], [@prop-central],
    [$7m>=b+19$], [Alternating insertions], [@prop-long],
    table.hline(stroke: rules.mid),
    [$h=5,6$], [Corrections at the last orders], [@prop-small],
    [$7<=h<=16$], [Short chains and a finite check], [@prop-finite],
    [$h>=17$], [Repeated chains], [@prop-large],
    table.hline(stroke: rules.top),
  ),
  caption: [How to fill a nonempty band, with $b=k-2h>=0$. The last three rows
    use @prop-prepare before applying the indicated result.],
) <tab-cases>
