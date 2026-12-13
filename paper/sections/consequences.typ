#import "../style.typ": corollary, proof, proposition

= Completion of the proof and consequences <sec-conclusion>

#proof(of: <thm-block>)[
  Translation and complementation reduce us to $I_m$ and $2h<=k$. The
  bounds were proved in @sec-reduction. For $h<=4$ use @prop-low.
  For $h>=5$ put $b=k-2h$. If $b<=32$ apply @prop-central.
  Otherwise descend from $m=k$. At length $m<k$ the only new targets
  satisfy $U(m+1)<t<=U(m)$, and there are none for $m<3$. If $7m>=b+19$,
  apply @prop-long. In the remaining case $7m<=b+18$, @prop-prepare
  produces a base and a deficit below $V_2$. The extension property follows
  from @prop-small for $h=5,6$, @prop-finite for $7<=h<=16$, and @prop-large
  for $h>=17$. The resulting set contains the base and hence $I_m$.
]

#proof(of: <thm-spectrum>)[
  Set $m=0$ in @thm-block and use $U_h (0,k)=binom(k,h)$.
]

== The group in Problem 5

An abelian group $G$ has _unbounded exponent_ if for every positive integer
$n$ there is $g in G$ with $n g!=0$. Nathanson's transfer theorem
@nathanson[Theorem 3] places the integer spectrum inside that of any such
group. We include the finite-set argument to make the group hypotheses explicit.

#corollary(name: [Nathanson's Problem 5])[
  In any abelian group of unbounded exponent, every integer in
  $[h(k-h)+1,binom(k,h)]$ occurs as the number of restricted $h$-fold sums of
  a $k$-element set, for $0<=h<=k$. In every nontrivial linearly ordered
  abelian group this interval is the exact spectrum.
] <cor-group>

#proof[
  Choose an integer witness $A$ by @thm-spectrum. Let $M$ be the largest
  distance between elements of $A union S_h (A)$. Choose $g in G$ with
  $(M!)g!=0$. The map $x mapsto x g$ is injective on this finite union.
  Otherwise a positive difference at most $M$ annihilates $g$ and divides $M!$.
  The map preserves sums, hence both required cardinalities.

  A nontrivial linearly ordered abelian group has an element of infinite order,
  so the first part applies. Nathanson @nathanson[Theorem 2] proved both bounds
  in ordered abelian groups: the increasing chain of index tuples in
  @sec-reduction works in any linear order, and the upper bound follows by
  counting subsets.
]

If the trivial ordered group is allowed, it has no witness under the hypothesis
$3<=h<=k$ of Problem 5. With torsion there can be additional sizes below the
integer interval. For example, let $C_6$ be cyclic of order six. In $ZZ times C_6$
the six elements of the finite factor have at most six distinct triple sums,
below $3(6-3)+1=10$.

== The decision question

Fix a group as in @cor-group. The input in @nathanson[Problem 5] is a triple
of positive integers subject to
$ 3<=h<=k, quad h(k-h)+1<=t<=binom(k,h). $
On this promise every answer is affirmative. No language having a negative
instance admits an answer-preserving many-one reduction whose outputs always
satisfy the promise. Applying any such reduction to a negative instance would
give a contradiction.

#proposition[
  If malformed or inadmissible triples are rejected, the resulting language of
  binary inputs lies in $sans(P)$. Under polynomial-time many-one reductions it
  is $sans(N P)$-complete exactly when $sans(P)=sans(N P)$.
] <prop-complexity>

#proof[
  Check the order and lower bound first. For the upper bound put
  $H=min(h,k-h)$ and let $d$ be the bit length of $t$. From $2H<=k$ we get
  $binom(k,H)>=2^H$ by choosing one element from each of $H$ disjoint pairs.
  If $d<=H$ the upper test succeeds. Otherwise compare
  $ H! t <= product_(i=0)^(H-1)(k-i). $
  For an input of $n$ bits this takes $O(n)$ multiplications of integers with
  $O(n^2)$ bits, since $H<d<=n$. This proves the polynomial bound including
  $H=0$, with the usual empty product.

  Completeness would imply $sans(P)=sans(N P)$. Conversely, if the two classes
  agree, decide the source language and output one of two fixed triples, for
  instance $(3,3,1)$ for acceptance and $(3,3,2)$ for rejection.
]

This test concerns existence. Writing an explicit witness requires at least
$k$ output entries, and $k$ itself can be exponential in the input length.
Nathanson @nathanson[Problem 3] asks for a bound $N(h,k)$ such that every
attainable size has a witness in $[0,N(h,k)]$, and for the least such bound.
