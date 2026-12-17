# Triangular numbers and adjacent digit differences

[OEIS A087597](https://oeis.org/A087597) asks whether infinitely many triangular numbers have a triangular number as their string of adjacent absolute digit differences. For example, $171=T_{18}$ gives $66=T_{11}$. See [scope and conventions](Scope.md). **The infinitude question remains open.**

## Two restrictions on proposed constructions

1. **The [two-block construction by @YizhiJiao](../../reductions/oeis-a087597.R1.lean) would require a base-ten Wieferich prime outside $3,487,56598313$.** This applies to its three-sample condition H2 at every width. It imposes no limits on the fixed parts or the increments. An outside prime $p>487$, $p\ne56598313$ must satisfy $p^2\mid10^{p-1}-1$, and its square must divide $10^w-1$ for the width $w$. The comparison list comes from [OEIS A045616](https://oeis.org/A045616). Neither its completeness nor the nonexistence of other such primes is assumed.
2. **A polynomial triangular index of degree 1, 2 or 3 with denominator dividing $3\cdot10^r$ gives only finitely many hits at powers of ten.** Equivalently, fix any nonconstant $P\in\mathbb Z[X]$ of degree at most three. Only finitely many $h$ can give a term $(P(10^h)^2-9)/72$. Coefficients can have either sign and any magnitude. See the [cubic proof and interval checks](cubic/README.md). A [sparse polynomial argument](Sparse.md) also rules out **any degree** with at most two nonconstant terms in the triangular index under the same denominator hypothesis.

[Repeating words](Words.md) combines the arguments. Consider any finite string of fixed parts interleaved with blocks repeated $h$ times. If the represented numbers are unbounded and there are infinitely many hits, either an outside prime square divides $10^w-1$ for one of the individual widths $w$, or **every repeated block is a repdigit** with at least six blocks and a sum of widths at least eight times their gcd. This also gives a test for rational polynomials with arbitrary coefficient denominators.

## What is formally proved

* [Result.lean](Result.lean) proves for every H2 sample certificate that $56{,}598{,}312$ divides the block width or an outside prime square divides $10^w-1$. [Blocks.lean](Blocks.lean) proves the corresponding result for a finite collection of cyclic words with square joint denominator and at least one nonconstant word.
* [Radical.lean](Radical.lean) proves a general period theorem. Take two purely periodic decimal expansions where each output digit is the absolute difference of the corresponding input digit and its successor. Let $Q$ be their least common denominator. If every prime divisor of $Q$ divides $10^t-1$ with $t>0$, then $Q$ itself divides $10^t-1$. This part does not require a square denominator.
* [Proof.md](Proof.md) explains the leading coefficient argument, the period theorem and the exclusion of 487 as the largest prime. The check of 355,752 representatives in [Census.lean](Census.lean) runs in the Lean kernel.
* [Checks.lean](Checks.lean) proves that **either** of two explicit finite tests removes the width exception. It gives the implications for the project proposition H2, each individual sample width and collections of words. The [two exhaustive C++ checks](rotations/README.md) each verify their test on 56,598,314 cases. These large checks are outside Lean.
* The [cubic obstruction](cubic/Proof.md) uses Siegel's theorem and two independent integer interval searches. It and the passage from general words to polynomials are mathematical arguments with computer assistance, separate from the formal proofs.

## Reproduction

Use the repository environment from `tools/oma.sh setup`. The replay script checks the pinned SHA-256 digests of the upstream statement and reduction, builds in a fresh temporary directory and checks the theorem axiom reports against propositional extensionality, choice and quotient soundness. Its replay option also runs Lean's checker on each proof module. The 33 local modules and the upstream reduction give 265 axiom checks.

From this directory with Python 3.10 or newer and the project Lean 4.33.1 environment, run

```sh
python3 audit.py
python3 verify.py --replay
python3 rotations/reproduce.py --both
python3 cubic/reproduce.py --both
```

If this directory is stored separately, add `--repo /path/to/open-math-agents` to the second command. The first command independently audits the smaller prime check. The last two need a C++20 compiler, with GMP for the cubic search. See [rotation tests](rotations/README.md#replay) and [cubic tests](cubic/README.md#reproduce-the-computation) for quick tests and serial builds.

## Prior work

The [Left to Solve page](https://lefttosolve.com/p/oeis-a087597) and its [H2 page](https://lefttosolve.com/p/oeis-a087597.R1.H2) include earlier work on the leading coefficients, constant blocks, and explicit denominator and period searches. In particular, @manolosake described the constant-block obstruction. @DTitovAI, @tharunekam, @i-qedaudit, @grp06, @PythonProgrammer77, @rongou and @ilpoli explored related restrictions and finite tests. The present proof uses a general period theorem and a check of four rotations to handle every width when the largest prime is at most 487.

[Reading.lean](Reading.lean) adapts the interpolation argument in [PR 172849](https://github.com/lefttosolve2/open-math-agents/pull/172849). The upstream Lean statement is due to @unserus. This research supplement is separate from the proof and reduction queue.
