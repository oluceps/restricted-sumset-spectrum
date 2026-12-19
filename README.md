# The Complete Spectrum of Restricted Sumset Sizes

Secia Y. Ng · [Paper](paper/main.pdf) · [Typst source](paper/main.typ) · [Lean proof](RestrictedSums/ProblemFive.lean)

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000048.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000048)

## Problem and results

We resolve Nathanson’s Problem 5 by proving that, in every nontrivial group it
allows, every admissible restricted sumset size is attainable. Our main theorem establishes a stronger result for sets containing
a prescribed interval of consecutive integers.

Write $S_h(A)$ for the set of sums of $h$ different elements of $A$.
For $0\le h\le k$, every integer between the two classical bounds occurs.

$$
\left\lbrace |S_h(A)|: A\subseteq\mathbb Z,\ |A|=k\right\rbrace
=\left[h(k-h)+1,\binom{k}{h}\right]\cap\mathbb Z.
$$

If $A$ must contain a prescribed block of $m$ consecutive integers, the
spectrum still has no gaps. The lower endpoint stays the same, and with
$r=k-m$ the upper endpoint becomes

$$
U_h(m,r)=\sum_{j=0}^{\min(h,m)}\binom{r}{h-j}\bigl(j(m-j)+1\bigr).
$$

This also determines the longest possible run of consecutive integers for any
given number of sums. For example, thirteen integers can have exactly 1,000
distinct five-term sums, and at most five of those integers can be consecutive.

The integer spectrum is exact in every nontrivial linearly ordered abelian group.
Every size in it also occurs in any abelian group of unbounded exponent.
In these groups, the [decision question in Problem 5](https://arxiv.org/abs/2411.02365v5)
has a positive answer on every admissible input. If inadmissible inputs are
rejected, the resulting language is decidable in polynomial time.

Lean proves the exact spectrum in nontrivial linearly ordered abelian groups for
$0\le h\le k$. It defines an instrumented copy of the decision procedure that
charges each arithmetic operation its schoolbook bit cost, proves that the copy
returns the same answers and bounds its total charge by $20(N+1)^4$ for $N$
input bits. On promised
inputs every answer is yes. A Turing machine in Mathlib's model pops its input
without inspecting it and answers yes in linear time. The polynomial bound on a
Turing machine for the language that rejects inadmissible inputs is proved on
paper.

## Proof strategy

Start with $k$ consecutive integers and shorten the prescribed block one point
at a time. Each step introduces only the targets between two successive upper
bounds. Near the middle order, the proof controls how intervals of sums overlap
at their endpoints. Farther from the middle, moving one point brings the count
close to the target. Carefully chosen equalities between sums then remove the
remaining excess.

For sufficiently separated sets, the generating polynomials that count distinct
sums by order multiply. This tracks how each equality affects higher orders and
allows several orders to share points while keeping the attainable ranges connected.

## Project structure

- `devenv.nix` and `devenv.lock` define the build environment. See [BUILD.md](BUILD.md) for commands and cache locations.
- [paper/](paper/) contains the manuscript, its Typst sources and the bibliography.
- [RestrictedSums/](RestrictedSums/) contains the Lean proofs, exported by [RestrictedSums.lean](RestrictedSums.lean).
- [ProblemFive.lean](RestrictedSums/ProblemFive.lean), [GroupTransfer.lean](RestrictedSums/GroupTransfer.lean) and [Decision.lean](RestrictedSums/Decision.lean) cover the integer spectra, group transfer and decision procedure. [OrderedBounds.lean](RestrictedSums/OrderedBounds.lean) proves the lower bound in ordered groups.
- [DecisionBits.lean](RestrictedSums/DecisionBits.lean), [DecisionCost.lean](RestrictedSums/DecisionCost.lean) and [DecisionMachine.lean](RestrictedSums/DecisionMachine.lean) bound the bit lengths and bit cost of the decision procedure and give a Turing machine for the promise problem.
- [Challenge.lean](Challenge.lean) states the two integer spectra, group existence, the ordered-group criterion and exact spectrum, and decision procedure correctness. [Solution.lean](Solution.lean) exports their proofs.
- [data/](data/) and [scripts/](scripts/) contain finite constructions and independent checks.
- [UNIFIED.md](UNIFIED.md) outlines the proof. [PROGRESS.md](PROGRESS.md) records milestones and their key ideas.
