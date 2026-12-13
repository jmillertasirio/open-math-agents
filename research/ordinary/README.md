# Three ordinary polygonal numbers

For every nonnegative integer $n$, there exist nonnegative integers $x,y,z$ such that

$$n=\frac{x(x+1)}{2}+\frac{y(3y-1)}{2}+\frac{z(5z-3)}{2}.$$

One can require $\gcd(2x+1,6y-1,10z-3)=1$ as well. See
`Ordinary.primitive_sum` and `Ordinary.explicit_sum` in [Ordinary.lean](Ordinary.lean).
In particular, for $n=0$ the indices are all zero and the shifted variables
are $(1,-1,-3)$. The endpoints of the sign inequalities matter here.

[A255916.lean](A255916.lean) checks two consequences in the definitions used
by [Left to Solve](https://lefttosolve.com/p/OeisA255916.conjecture_2).

| Generalized summand | Ordinary pair | Theorem for all $n$ |
|---|---|---|
| Heptagonal | Triangular, pentagonal | `Ordinary.generalized_seven` |
| Pentagonal | Triangular, heptagonal | `Ordinary.generalized_five` |

These are two individual rows of the proposed classifications in
[OEIS A255916](https://oeis.org/A255916). The other rows and the
classification of excluded pairs remain separate questions.

## Relation to A287616

[Cao, Guo, Qiu, Feng and Gao](https://arxiv.org/abs/2606.26035)
study the polynomials with $3y+1$ and $5z+1$. Their completed square
has constant 23. Here the ordinary polygonal polynomials have
$3y-1$ and $5z-3$, and the constant is 47. This changes the rational
progression, local lifts, allowed residues, signs and exceptional cases.
The approach adapts their ternary form and the formal projective
calculation from [PR #284393](https://github.com/lefttosolve2/open-math-agents/pull/284393).
No priority claim is intended.

## Proof outline

Write $N=120n+47$ and $Q(u,v,w)=15u^2+5v^2+3w^2$. We will arrange
$u=2x+1$ up to sign, $v=1-6y$ and $w=3-10z$.

1. [Seed.lean](Seed.lean) constructs a primitive odd representation of $N$.
   It uses the residue 47 in the rational representation lemma. The local
   lifts at 2, 3 and 5 use $3c^2=120n+27$, $5b^2=N$ and $12c^2=N$,
   respectively. Away from 30, first solve $5b^2+3c^2=120n+32$ in the
   residue field, then lift the remaining coordinate. Integral lattice
   patching and genus classification give a primitive representation
   either by $Q$ or by $2a^2-2ab+8b^2+15c^2$. A descent at 3 transfers
   the second case to $Q$. Pairwise changes of coordinates give all
   three coordinates odd while preserving primitivity.
2. Negate the second and third coordinates as needed to put
   $v\equiv1\bmod6$ and $w\equiv3\bmod10$. Suppose every such point
   satisfies $v>1$ or $w>3$. Since $v$ is a unit modulo 144 and 432,
   record $(u/v,w/v)$ at one of those moduli. Negate $u$ to put the
   first residue in the class 1 mod 4.
3. [Both.lean](Both.lean) proves the soundness of the finite argument.
   On each residue class, write the input as $At$, with
   $u=iv+q t_2$, $w=jv+q t_3$ and $t=(v,t_2,t_3)$. Test each candidate
   $Bt$ by equality of Gram matrices and preservation of the three
   residues. The determinant divides $6^{24}$, so any common prime
   divisor of the output would divide the input or 6. The norm rules
   out 2 and 3.
4. Eliminate classes by projecting to already eliminated classes, splitting
   the parameter lattice, or deriving a sign contradiction. For the last
   alternative, evaluate the middle and last rows on $-t$. At least one
   must be strictly negative, by the supposed failure at $Bt$. The leaves
   of the binary trees exhibit positive linear dependencies that make the
   chosen signs impossible.
5. On each surviving cycle the product of the rational moves gives a
   recurrence for the differences of successive points. Its even
   denominator and odd numerator force divisibility by arbitrarily high
   powers of two along the orbit. The coordinates are bounded, so the
   orbit reaches a fixed point. Primitivity fixes the norm on the fixed
   line. For every possible norm in the class $47\bmod120$, an explicit
   primitive witness meets both sign inequalities.
6. The final mask excludes all residue classes under the assumption of
   failure. We therefore have $v\le1$ and $w\le3$ simultaneously.
   The indices are $(|u|-1)/2$, $(1-v)/6$ and $(3-w)/10$. Substitution
   proves the assertion above.

## Reproduce

The first four Lean files use [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
and Lean 4.33.1. In this directory, use Python 3.11 or later. With
a prepared Lake project using that Mathlib version, the standalone
verification command is

```sh
python3 verify.py --mathlib /path/to/lake/project --replay
```

For all five files use `tools/oma.sh setup` from the repository root
to prepare [formal-conjectures at 9097e2f9](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Then, from this directory, run

```sh
python3 audit.py
python3 test_audit.py
python3 pack.py
python3 verify.py --replay
```

The independent Python verifier checks [certificate.txt](certificate.txt),
including 1,138 sign trees, 18,179 dependencies and 29 cycles.
The mutation test checks 11 deliberately damaged versions. The packing
test reproduces the data in [Tables.lean](Tables.lean) byte for byte.
It encodes 806 distinct matrices. Lean checks the data directly and
does not assume the Python programs are correct.

The verification script builds in a fresh temporary directory, checks
32 declarations in the standalone proof and four more in its application,
and allows only `propext`, `Quot.sound` and `Classical.choice` as axioms.
The optional `--replay` also runs `leanchecker` on each local module.
Use `--repo /path/to/open-math-agents` to select a separate checkout.

## Credits

The starting Lean sources are the [primitive representation](../../proofs/OeisA287616.conjecture.R1.H1.lean)
and [parity proof](../../proofs/OeisA287616.conjecture.R1.H2.R1.H1.lean)
at commit `4d614dff6d0d852ea1a7c84b9658fae20d8c6363`, with contributions
by @Hashflower, @sturdy4days, @jared-jasinski, @OrangeHeadz, @rgoldman73-dev
and others. The doubled polygonal identity comes from @zipzagster.
Source changes and adaptations are identified in the files. The project
license is [Apache-2.0](../../LICENSE).
