# Couplings of linear extensions and sharp cross-product inequalities for finite posets

Lean proofs accompanying the [Hexagon preprint](https://hexagonmath.org/2612.05676v1).
Maintained by Luke under Apache-2.0.

## What to audit

Read Challenge.lean independently of Solution.lean. A word assigns distinct
positions to all elements, respecting strict order. Its rank is one plus the
number of earlier elements. The cut at y consists of earlier elements other
than forced predecessors. Weight each word by a nonnegative log-concave
sequence with interval support, evaluated at the number of letters before x.

The compared theorem SharpPoset.paper has three conclusions.

1. If the two cells with gaps (i,j+1) and (i+1,j) have positive mass, a joint
   distribution has their normalized marginals. Every positive entry retains
   all cut elements and adds at most one.
2. Write F(i,j) for the total prefix weight at gaps i and j. For k,l ≥ 1,

   F(k+2,l) F(k,l+1) ≤ ((k+1)/k) F(k+1,l) F(k+1,l+1).

3. Write G(i,j) for the corresponding total with the weight evaluated at
   the number of letters after z. For k,l ≥ 1,

   G(k,l+2) G(k+1,l) ≤ ((l+1)/l) G(k,l+1) G(k+1,l+1).

The gaps are rank(y) − rank(x) and rank(z) − rank(y). Both are positive
in the cells considered. The marks need no initial order relation.
If two coincide, every such cell is empty. A weight on the integers must
satisfy w(t−1)w(t+1) ≤ w(t)² and be positive between any two positive
entries. The zero weight is allowed. Empty cells contribute zero to the
inequalities and the coupling requires positive totals in both cells.
Unit weights recover ordinary counts. The proof works over any Archimedean
linearly ordered field, including the reals used in the paper.

For researchers in enumerative combinatorics, the distinction between
the two types of conclusions matters. The coupling controls all letters
at once, so it bounds changes of entire sets along a diagonal. The
inequalities quantify how far two neighbouring count comparisons can
fail with factor one. The separate ordinary Brightwell–Felsner–Trotter
cross-product conjecture remains outside the claim.

## Provenance and scope

The target follows Theorem 1 and the inequalities of Theorem 2 of
[Luke's Hexagon preprint, version 1](https://hexagonmath.org/2612.05676v1).
The earlier Lean companion supplied a finite example and partial proofs. This project
includes the adapted development and closes the general implications.
For regular orders with strictly positive weights, the proof couples marked
prefixes and compares membership probabilities. Conditioning on membership
and exterior ranks yields the Hall inequalities needed to transport mass
between words. Counting insertions in the first gap gives the first bound.
Successive one-letter enlargements remove room conditions. Two exterior
shuffles and auxiliary marks then give normalized sums in which only words
with the specified gaps survive the limit. Restricting to the order of the
marks forced by positive gaps and passing to interval-supported weights
gives the general statement. Order reversal gives the second inequality.
No independent novelty or priority determination has been made.

Luke directed the project. OpenAI Codex developed the proofs from the manuscript and companion, drafted the
Challenge and documentation, and ran the checks. No independent human
mathematical review is recorded. The permitted axioms are propext,
Classical.choice and Quot.sound. The paper is CC BY 4.0 and the Lean
repository is Apache-2.0.

## Additional proofs

Optimal proves optimality in width two for each pair of indices. FiveWords
checks the example and signed minor. Minimum proves the lower bound of five
extensions for a violation. Consequences gives the diagonal coupling and
the inequality for two absolute ranks. Arrays checks the factorial normalization.
These declarations are outside the Comparator target.

## Verification

Use the pinned toolchain and manifest. From the standalone repository root run

```sh
lake exe cache get $(awk '/^public import Mathlib/ {print $3}' *.lean | sort -u)
lake build SharpChecks
```

The one deliberate hole is in Challenge only.
Run `bash verify.sh` on Linux with bubblewrap before submission.
No registry or independent review is claimed.
