# Finiteness for cubic triangular indices

Let $P$ be **any fixed nonconstant integer polynomial of degree at most three**. Only finitely many positive exponents $h$ can give terms of [A087597](https://oeis.org/A087597) of the form

$$
m=(P(10^h)^2-9)/72.
$$

This includes every polynomial triangular index of degree at most three whose denominator divides $3\cdot10^r$ for some $r$. There is no cutoff on coefficient size. The [proof](Proof.md) includes a reduction using Siegel's theorem. The [interval argument](Verification.md) covers the last remaining shape, $P=aX^3+cX+b$, by the significant digits of $|b|$ and $|c|$.

The result is computer-assisted. It is separate from the [Lean results](../README.md). It allows exceptional exponents for each polynomial and leaves open whether infinitely many terms exist overall.

## Reproduce the computation

Use Python 3.10 or newer, a C++20 compiler with OpenMP and the GMP C++ development library. The script uses `g++` unless the environment variable `CXX` specifies another compiler. It builds in a temporary directory. From this directory run one of

```sh
python3 reproduce.py --test-only
python3 reproduce.py --threads 5
python3 reproduce.py --both --threads 5
```

* The first command runs the [regression tests](probe.cpp) for the digit bounds, normalized profiles and algebraic rejection tests.
* The default also runs [verify.cpp](verify.cpp). It uses two subdivisions per decimal place, tables of final pairs of digits, and one form of the coefficient equations.
* The last command adds [enumerate.cpp](enumerate.cpp). It splits directly into decades, uses lexicographic digit extrema, and tests a different form of the equations.

Use `--no-openmp` for a serial build. Both programs use exact integers. Both test shorter constant coefficients separately, finding 37 magnitudes below 100,000 to test against the other conditions. There are 1,332 compatible cases counting their different types. All fail. The remaining searches end as follows.

| Program | Rectangles tested | Surviving at depth 619 | At depth 620 | Time here with five threads |
| --- | ---: | ---: | ---: | ---: |
| `verify` | 135,845,225 | 19 | 0 | 5 min 40 s |
| `enumerate` | 654,194,744 | 43 | 0 | 34 min 48 s |

The wrapper checks both the exit code and the SHA-256 digest of each complete search transcript. The log columns for `verify` are depth, survivors and cumulative rectangles. For `enumerate` they are depth, survivors, type count, unresolved endpoints and cumulative rectangles, followed by an optional histogram. At each level an unresolved endpoint, a surviving box at the depth guard, or a failed internal check prevents success. A quick test alone cannot establish the result.
