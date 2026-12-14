# A300666 · the prime fourth powers

[Pull request 292258](https://github.com/lefttosolve2/open-math-agents/pull/292258) addresses the exceptional family in the second conjecture of [OEIS A300666](https://oeis.org/A300666). See [the statement](../../statements/oeis-a300666.lean), [the parametrization](../../reductions/oeis-a300666.R1.lean) and [the fourth-power descent](../../reductions/oeis-a300666.R1.H2.R1.lean).

The input is $3p^4$ with $p$ prime and $p\ge 5$. It suffices to construct integers $a,b,z,w$ such that

$$b^2\le 3a^2,\qquad a^4+(3a^2-b^2)^2+z^2+w^2=3p^4.$$

Taking $x=a^2$, $y=3a^2-b^2$ and replacing the last two coordinates by their absolute values gives the desired squares. The other permitted choice has $x=(b^2+2a^2)/3$ integral and $y=2a^2$. The reduction preserves both alternatives in every open step.

| File | Result |
|---|---|
| [Reduction.lean](Reduction.lean) | The submitted file. Lean proves three norm constructions, a conic criterion and the full prime step through **100,000**. It reduces the remaining primes to three cases. |
| [Million.lean](Million.lean) | Independent Lean proof through **1,000,000**, covering 78,496 primes. It imports Mathlib alone. |
| [conics.cpp](conics.cpp) | Explicit first-branch solutions for **all 50,847,532 primes from 5 through one billion**. This larger range is a computation outside Lean. |
| [Barrier.lean](Barrier.lean) | Every fixed box of conic parameters misses infinitely many primes. These primes can be chosen to make any finite list of negative integers nonsquares. |
| [Gaps.lean](Gaps.lean) | Unbounded gaps in sums of two squares ending at $3p^4$, in any reduced prime progression. The gaps and conic exclusions can also be imposed together. |

**The prime step remains open.** The last two files show a reason to look for constructions whose parameters grow with $p$.

## Constructing the solutions

Start with the signed identity at $a=0$, $b=p$, $z=w=p^2$. This violates the required sign of $y$. Put $a=u$, $b=p+tu$ and prescribe

$$z+w=2p^2-2tpu+su^2,\qquad z-w=uv.$$

After the constant and linear terms cancel, the required condition is

$$v^2=Cp^2+2Dpu-Hu^2,$$

$$C=12-4s-16t^2,\qquad D=12t+2st-4t^3,\qquad H=20-12t^2+2t^4+s^2.$$

The two expressions for the sum and difference have matching parity by the equation. A point with $u>0$ and $(p+tu)^2\le 3u^2$ therefore suffices. The reduction uses $-20\le t\le 1$, $-1000\le s\le 3$.

Three related arguments give unconditional results for infinite families. In each case a square root modulo $p$ gives a binary form. Elementary descent on its leading coefficient supplies integers $k,x,y$ with $kp=x^2+d y^2$ and $3k^2\le 4d$.

* For $d=2$, $k=1$. Square $x+y\sqrt{-2}$ and use two linear maps on its coordinates. If $5\nmid xy$, at least one map gives a point in the needed arc. If a coordinate vanishes modulo 5, a direct identity works except in the two narrow sectors stated in `H1`.
* For $d=5$, $k=1$ or $2$. Take $ka=2y(x+y)$ and $kc=x^2+2xy-5y^2$. Then $c^2=p^2+2pa-5a^2$. With $b=p-a$ the residual is $p^4+(p+a)^2c^2$. For nonnegative $x,y$ the sign requirement follows from $2x\le11y$.
* For $d=53$, $k$ is 1, 2, 3 or 6. When $k=3$ or $6$, choose signs with $3\mid x+y$. Multiplying $(x+y\sqrt{-53})^2$ by $1+\sqrt{-53}$ and dividing by $3k$ gives a vector of norm $6p^2$. This supplies the conic with $t=-2$, $s=-7$ without an angle restriction. Only the first two multipliers need further study at split primes.

## What the lower bounds say

The theorem `third_case` proves that infinitely many primes satisfy the hypotheses on the input in `H3`. Fix bounds on $t,s$. The coefficient $H=2(t^2-3)^2+2+s^2$ is positive and bounded. Choose $K$ larger than every such $H$ and every other radicand to exclude. For primes $p\equiv -1\pmod{40K!}$, quadratic reciprocity makes each $-H$ a nonsquare. Reduction modulo $p$ forces $p\mid u$. The quartic identity gives $0<u<2p$, so $u=p$. The sign bound then makes the first two squares alone exceed the target.

The theorem `long_gaps` is independent of the conic family. Given $B$, any reduced residue class and any lower bound, there is a larger prime $p$ in the class such that

$$ z^2+w^2\le 3p^4 \ \Longrightarrow\ z^2+w^2+B<3p^4.$$

For each $c=1,\ldots,B$, choose a new auxiliary prime $q>12+c$, equal to 3 modulo 4, with $3c$ a square modulo $q$. Then $3a^4\equiv c\pmod q$ has a unit solution. At least one of $a,a+q$ fails to lift modulo $q^2$ because $12a^3$ is a unit. Impose that residue modulo $q^2$ on $p$. The difference $3p^4-c$ has valuation exactly one at $q$, impossible for a sum of two squares. Combine the unit conditions by CRT and apply Dirichlet's theorem on primes in arithmetic progressions. The zero shift is already impossible at 3.

In `no_bounded_solution`, for any $L$ this construction forces $a>L$ in the first branch and $\max(a,b)>L$ in the second. These restrictions hold on the same primes that escape a prescribed conic box. They leave open the possibility of a larger witness in either branch.

## Checking the results

Use the [pinned Open Math Agents tree](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363) with `tools/oma.sh setup` completed. Run the commands from this directory in the research branch, with Python 3 and a C++20 compiler supporting `__int128_t`. The optional `--repo /path/to/open-math-agents` flag points the verifier at a separate checkout of the pinned tree.

```sh
python3 verify.py --replay
python3 audit.py --regenerate
```

The verifier checks the parent file hashes and compiles fresh modules in a temporary directory. It audits all 334 public theorems against the standard three axioms and, with `--replay`, runs `leanchecker` on each local module. The statement imported by the reduction contains the project's original open theorem. The local theorems' axiom lists are checked individually.

The table uses one record per integer of the form $6j+5$ or $6j+7$. A 10-bit header either gives a proper odd divisor or encodes $a,b$. In the latter case 41 further bits supply $z$. Five Newton steps propose $w$. Lean checks the exact equality. The audit uses a separate prime sieve and integer square root, tests four damaged tables at each size, then reproduces both certificates byte for byte with [witness.py](witness.py) and [pack.py](pack.py).

### The larger computation

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror -fsanitize=undefined \
  -fno-sanitize-recover=all conics.cpp -o /tmp/fourth-conics
/tmp/fourth-conics 1000000 401 points > /tmp/fourth-points.txt
python3 audit.py --points /tmp/fourth-points.txt
/tmp/fourth-conics 1000000000
```

The second argument requests a direct comparison with exhaustive $u$ search up to that prime bound. The small run made 1,477,707 comparisons. For a second check of every prime and every witness through one billion, stream the results to the independent segmented sieve and arbitrary-precision verifier.

```sh
set -o pipefail
/tmp/fourth-conics 1000000000 0 points | python3 audit.py --stream 1000000000
```

The fast search sets $X=Hu-Dp$ and $N=D^2+CH$. The equation becomes $X^2+Hv^2=Np^2$. A root of $-H$ modulo $p^2$ gives a lattice on which division by $p^2$ leaves an integral binary quadratic form of determinant $H$. The code reduces the form and enumerates representations of the small, fixed number $N$. It checks the reconstructed point in both the conic and the original quartic equation with integer arithmetic. The positive result needs only one checked point per prime.

| Cumulative number of conics tested | Primes still missing through one million | Primes still missing through one billion |
|---:|---:|---:|
| 108 | 150 | 101,244 |
| 521 | 4 | 1,010 |
| 1,821 | 0 | 45 |
| 19,191 | 0 | 0 |

The second run independently reproduced all **50,847,532** witnesses using Python integers and a segmented prime sieve. Only 266 parameter pairs supplied the first point for at least one prime. [conics.tsv](conics.tsv) gives the first-hit counts in search order. They sum to the number of primes in the range. A given prime can have several valid parameter pairs.

The counts omit parameter pairs with $N<0$. The first prime missed by the 1,821-conic set is 61,294,997. The expanded search supplies $(t,s,u,v)=(-13,-301,4666216,806986100)$ there.
