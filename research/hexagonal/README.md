# Mixed heptagonal and triangular numbers

Let $G_7(z)=z(5z-3)/2$ with integer $z$, $T(x)=x(x+1)/2$ with
nonnegative $x$, and $P_k(y)=(k-2)y(y-1)/2+y$ with nonnegative $y$.
Consider the 25 values of $k$ for which $(3,k)$ belongs to the first set
in the [formal statement of A255916](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/255916.lean).
They are 3 through 19, 21 through 24, 26, 27, 29 and 30. This count is
taken from the actual set. The comment in the parent gives a different count.

## Results

[Original.lean](Original.lean) states the results using the original predicate
for $n=G_7(z)+T(x)+P_k(y)$. The following are unconditional.

| Values of $k$ | Sufficient conditions | Lean theorem in `TriangularRows` |
|---|---|---|
| 3, 4, 5 | Every $n$ | `unbounded` |
| 6 | $n$ at most one billion | `billion` |
| 6 | $-(40n+19)$ is a square, including zero, modulo any of 18 primes below | `root` |
| All 25 listed | $n<49{,}208{,}160$ | `all_small` |
| Any $k$ | $20n+7$ is prime | `prime` |
| Any $k$ | $n=t+1$ and $20t+7$ is prime | `next_prime` |

The exact test in `factorization` applies even to side counts outside the
list. For some $y$ with $P_k(y)\le n$, put $t=n-P_k(y)$. Every prime divisor
of the **squarefree part** of $20t+7$ must be $1,3,7$ or $9$ modulo 20.
The existence of such an index is necessary and sufficient. In particular,
a prime outside the four classes may occur to an even power.

The [submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/288332)
is reproduced byte for byte in [Reduction.lean](Reduction.lean). The extra
theorem `exact_remainder` proves that the original family is equivalent to
the conjunction of its two hypotheses.

* For $k=6$ outside all tests, find $40n+19=a^2+5b^2+5c^2$ with
  $c\equiv1\pmod4$ and $c\le1$. In the reverse direction $c=1-4y$.
* For the other 21 side counts above the finite range and outside the
  common tests $y=0,1$, find a successful index $y\ge2$ in the factor test.

Both statements are open here. This is a reduction of the
[triangular family](https://lefttosolve.com/p/OeisA255916.conjecture_2.R1.H1.R1.H1)
of [Sun's conjecture](https://oeis.org/A255916).

## Proof outline

For $k=3$, a three-square representation of $40n+19$ is converted to
$a^2+5b^2+5c^2$ by changing two coordinates. Both odd coordinates can be
oriented for triangular numbers. For $k=4$ the proof uses Dickson's
ternary form. For $k=5$ the proof constructs a primitive odd point
$15u^2+5v^2+3w^2=120n+47$, then orients the middle coordinate with
integral rotations, linear dependencies and forced cycles.

For general $k$, completing the square in the first two summands gives
$40t+14=a^2+5b^2$. The proof uses quadratic reciprocity, the Chinese
remainder theorem and a descent on positive binary forms of determinant
five. For necessity, an inert prime dividing this norm divides both
coordinates and can be removed in pairs. The finite bounds use bitsets
and the gaps between consecutive triangular numbers.

The $k=6$ congruence tests use the primes

    3 7 11 13 17 19 23 29 31 89 97 101 107 131 137 151 179 193

For each prime $p$, the test leaves $(p-1)/2$ classes of $n$ out of $p$.
The Chinese remainder theorem gives the exact fraction of residue classes
covered by these tests as

    38556408798423834448943 / 38556461023283994448943
    ≈ 99.999864549653%

This counts the classes where the sufficient conditions apply. The
remaining classes may also admit representations.

The plane argument starts with all coordinates congruent to one modulo four.
Under failure the last two must both exceed one, including after any admissible
rotation. Already at denominator five this leaves nine possible classes
up to simultaneous negation modulo five. A square root at $p$ supplies
a plane perpendicular to the given point modulo $p$. Each of $p+1$ plane
directions has a matrix, divided by $p$, that acts integrally there.
Of 12,204 pairs of a class and a direction, 11,451 have immediate
incompatible inequalities, 723 descend to lower ranks and 30 are in two
distinguished classes. Lifting the two classes through powers of five
confines all points to two lines. An integral quaternion transformation
then gives the contradiction.

## Reproduce

Use this branch with the parent project at
`4d614dff6d0d852ea1a7c84b9658fae20d8c6363`. The tested versions are
Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
tools/oma.sh setup
cd research/hexagonal
python3 audit.py
python3 verify.py
```

[verify.py](verify.py) checks the parent hashes and builds the two files
in a fresh directory. It checks 97 declarations, allowing only `propext`,
`Classical.choice` and `Quot.sound`. The single-threaded Lean run took about
nine minutes here. Allow at least 16 GiB of RAM.

[audit.py](audit.py) has no third-party dependencies. It decodes the
matrices, checks the form and congruences, verifies rank descent, and
uses rational row reduction for the linear dependencies. It recomputes
the density, compares the factor criterion with direct enumeration
through 250,000 and checks that nine deliberate mutations fail.

The source records the adaptations from @yongukpark, @JamesSlash,
@amurthy04, @AlexZander-666, @zipzagster, @Hashflower, @sturdy4days,
@jared-jasinski, @OrangeHeadz and @rgoldman73-dev. The sign argument
also uses my earlier [rotation proof](https://github.com/lefttosolve2/open-math-agents/pull/284393).
