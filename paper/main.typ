#import "style.typ": article

#show: article.with(
  title: "The Complete Spectrum of Restricted Sumset Sizes",
  author: "Secia Y. Ng",
  date: datetime(year: 2026, month: 12, day: 14),
  abstract: [
    We resolve Nathanson’s Problem 5 by proving that, in every nontrivial group it allows,
    every admissible restricted sumset size is attainable. Our main theorem establishes a stronger result for sets containing
    a prescribed interval of consecutive integers.
    For a set $A$ of $k$ integers, let $S_h (A)$ consist of the sums of $h$ distinct
    elements of $A$. For $0 <= h <= k$, the possible values of $abs(S_h (A))$ are
    precisely the integers from $h(k-h)+1$ to $binom(k,h)$.
    Prescribing an interval leaves the minimum unchanged. We determine the new maximum
    and fill each gap between successive maxima as we shorten the interval one point at a time.
    Every size in the integer spectrum occurs in any abelian group of unbounded exponent,
    including every nontrivial linearly ordered abelian group, where it is the exact spectrum.
    We verify in Lean 4 the integer spectra, the results on groups and the correctness of a
    decision procedure for Problem 5.
  ],
)

#include "sections/introduction.typ"
#include "sections/reduction.typ"
#include "sections/chains.typ"
#include "sections/weights.typ"
#include "sections/large.typ"
#include "sections/finite.typ"
#include "sections/small.typ"
#include "sections/intervals.typ"
#include "sections/central.typ"
#include "sections/low.typ"
#include "sections/consequences.typ"
#include "sections/verification.typ"

#pagebreak(weak: true)
#bibliography("bibliography.bib", title: [References], style: "ieee")
