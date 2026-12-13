#import "../style.typ": lemma, proposition, proof

= Controlling the interaction between chains <sec-weights>

Fix $B$ as in the extension property and put $a=abs(B)$, $e=b-a$ and $q=2h+e$.
Throughout this section $b>=33$ and $a<=L$, so $a<=e$.

== Two coefficient estimates

#lemma(name: [Neighbouring weights])[
  For $1<=s<=h$ and $p=h-s$ we have
  $ (2p+e)V_(s+1) &<= p V_s, \
    (p+1)V_(s-1) &<= (b+3p+2+((a+p+1)p)/(p+e+1)) V_s \
                &<= (b+4p+2)V_s. $
] <lem-ratios>

#proof[
  Put $u=2p+e$ and $C_j=[z^j]F_B (z)(1+z)^u$, so $C_p=V_s$.
  For $p>0$ the coefficient $V_(s+1)$ counts choices with a specified free point
  included and another excluded, after the two points have been removed from the
  list of choices. By symmetry at most a fraction $p/u$ of the choices counted
  by $C_p$ include the first point. The case $p=0$ is immediate.

  For each distinct $(j+1)$-fold sum from $B$ fix a representation. Mark and delete
  one term. The deleted element and the remaining sum recover the original sum
  and the mark, so $(j+1)abs(S_(j+1) (B))<=a abs(S_j (B))$. Equivalently
  $frac("d" F_B, "d" z) ≼ a F_B$. Differentiating $F_B (z)(1+z)^u$ and multiplying by $1+z$ gives
  $ (p+1)C_(p+1)+p C_p <= u C_p+a(C_p+C_(p-1)). $
  Termwise comparison of the binomial coefficients of $(1+z)^u$ gives
  $(u-p+1)C_(p-1)<=p C_p$. Substitute both estimates into
  $V_(s-1)=C_(p+1)+2 C_p+C_(p-1)$ and use $a<=e$.
]

== How much does one digit change the answer?

Place several sets $C_i$ of sizes $n_i$ alongside $B$ by separation. Each $C_i$
has the form @eq-chain with $0<=d_(i,s)<=D_(i,s)$ for $3<=s<=h$.
Set $D_(i,s)=0$ for absent orders and put $D_s=sum_i D_(i,s)$.
Assume $sum_i n_i<=q$ and fill the unused positions freely. The deficit equals
$ V_0-[z^h]F_B (z)(1+z)^(q-sum_i n_i) product_i F_(C_i) (z). $
Increasing $d_(i,s)$ by one increases the deficit by an integer $W_(i,s)$.
It depends on the other sets but is independent of every digit on $C_i$.

#lemma(name: [Interaction bound])[
  For each available digit and every setting of the other digits,
  $ V_s-sum_(j=3)^h (D_j-D_(i,j))V_(s+j) <= W_(i,s) <= V_s. $
] <lem-interaction>

#proof[
  Replace the factor for $C_i$ by $T_(n_i,s)$ in the product. The coefficient
  of $z^h$ is $W_(i,s)$. Replacing every other factor by its free polynomial
  $(1+z)^(n_l)$ can only increase this coefficient and gives $V_s$. Restore the
  factors one at a time. Restoring $C_l$ costs at most $sum_j D_(l,j)V_(s+j)$,
  by expanding its loss and bounding the other factors by their free polynomials.
  Sum over $l!=i$.
]

#proposition(name: [Filling criterion])[
  Suppose $0<=lambda<=1$ and every available weight satisfies
  $lambda V_s<=W_(i,s)<=V_s$ for every setting of the digits. If
  $ V_(s-1)<=(1+lambda D_s)V_s quad (3<=s<=h), $
  then every integer deficit in $[0,V_2-1]$ can be realized.
] <prop-fill>

#proof[
  Start with all digits zero. At order $s$, increase each digit in turn, one
  unit at a time, until the desired deficit would be exceeded or all digits at
  this order are exhausted. In the first case the remainder is less than $V_s$.
  In the second case we have gained at least $lambda D_s V_s$. The incoming
  remainder was strictly less than $V_(s-1)$, so again the remainder is less than
  $V_s$. This induction starts with $s=3$ and ends at $V_h=1$. The final
  remainder is a nonnegative integer less than one.
]

For identical chains there is a convenient uniform estimate. Suppose there are
$c$ chains, each of length at least $2h$, with common digit bounds $d_3<=6$ and
$d_j<=8 dot 2^(j-4)$ for $j>=4$. For $c=1$ we may take $lambda=1$. For $c>=2$,
the point count gives $q>=2c h$, so $2c V_(i+1)<=V_i$ by @lem-ratios.
Consequently
$ sum_(j=3)^h d_j V_(s+j) <= 6 V_(s+3)+16 V_(s+4) <= 10 V_(s+3). $
Indeed the terms from $j=4$ on are bounded by a geometric series of ratio $1/c$.
By @lem-interaction we may take any nonnegative $lambda$ at most
$ 1- (10(c-1))/(2c)^3. $
In particular $5/6$ works for $c>=2$ and $99/100$ works for $c>=12$.
Combining @lem-ratios and @prop-fill, it suffices to check the numerical inequalities
#math.equation(block: true, numbering: "(1)")[
  $ b+4p+2 <= (p+1)(1+lambda c d_s), quad p=h-s, quad 3<=s<=h. $
] <eq-budget>
Only the first order of the larger constructions will need the sharper middle
expression in @lem-ratios.
