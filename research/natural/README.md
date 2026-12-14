# Ordinary squares, pentagonal numbers and hexagonal numbers

[OEIS A160324](https://oeis.org/A160324) asks whether every nonnegative integer has a representation

$$n=x^2+P_5(y)+P_6(z),\qquad P_5(y)=y(3y-1)/2,\quad P_6(z)=z(2z-1),\qquad x,y,z\ge 0.$$

**The extended proof covers 99.996464789% of classes without any size restriction and all inputs through one billion.** The universal case remains open.

## Two-prime submission

[The reduction](Reduction.lean) in [PR 288559](https://github.com/lefttosolve2/open-math-agents/pull/288559) proves this whenever $n\le 10^9$ or $6n+1$ is a nonsquare modulo 35. The second test holds for 23 out of 35 classes with **no upper bound**.

[Original.lean](Original.lean) gives the result as positivity of the original counting function and as the corresponding $m=3$ cases of conjectures 2 and 4. The final theorem proves that the two residual hypotheses together are equivalent to the full conjecture. They are open here.

The reduction leaves only the following classes of $n$ modulo 35 above a billion.

| Condition on $6n+1$ modulo 35 | Classes of $n$ |
|---|---|
| Nonunit square | 4, 8, 14, 15, 29, 34 |
| Unit square | 0, 13, 18, 20, 25, 28 |

For the remaining work, an equivalent test asks for integers $x,a,b$ with

$$6n+1=6x^2+a^2+3b^2,\qquad a\equiv2\pmod3,\qquad a+3b\ge-1,\qquad |a-b|=1\text{ or } |a-b|\equiv3\pmod4.$$

Set $u=a+3b$. Take $v=-1$ if $|a-b|=1$ and $v=|a-b|$ otherwise. Then $y=(u+1)/6$ and $z=(v+1)/4$. Conversely, choose the sign of $4z-1$ to match $6y-1$ modulo four, and invert the linear map. The exceptional value $v=-1$ retains the index $z=0$.

## How the unbounded proof works

1. Obtain a primitive integer point $t$ of norm $12n+2$ using the three-square theorem on the squarefree part and quaternion lifting. Order and sign the coordinates to put the point in one of two classes modulo 4.
2. Of 16 linear projections, four have the required congruences to give $24n+4=24x^2+u^2+3v^2$. Failure forces at least one strict sign inequality at each projection.
3. Fix $p=5$ or $7$ with $-(12n+2)$ a nonzero square modulo $p$. Record the point modulo 3 and its projective direction modulo $p$. Two moves with denominator $p$ give eight more pairs of inequalities. Two moves with denominator 3 are reflections across the perpendicular planes of short vectors.
4. Partition by strict inequalities. The tested linear forms at each split are odd on the lattice, so no boundary point is lost. At a rank-zero leaf, a positive linear dependence contradicts the strict signs. For any other finite rank a specified move must decrease rank. This leaves the cells marked with rank 31.
5. At each surviving cell both 3-reflections transport a short integer axis to the next axis, up to sign. The two mirror normals and the axis are independent modulo 3. Inductively, the cross product of the point with the proposed axis is divisible by every power of 3. Primitivity now bounds $12n+2$ by 314. The finite proof covers these cases.

| Prime | Projective states | Local contradictions | Edge contradictions | Axis transitions |
|---|---:|---:|---:|---:|
| 5 | 51 | 689 | 5,548 | 625 |
| 7 | 92 | 1,112 | 5,223 | 278 |

The finite proof uses 22 intervals. A bit mask marks sums of squares and pentagonal numbers. Shifting by successive differences of hexagonal numbers checks the entire interval to the next hexagonal number. All successful computations in the proof are checked by the Lean kernel. The file credits the inherited three-square and counting arguments.

## Extension to 16 primes

[Progress.lean](Progress.lean) proves the representation for every $n\le 10^9$ and also for **99.996464789% of residue classes** without any size restriction. For the second result, test whether $-(12n+2)$ is a **nonzero** square modulo at least one of

$$5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61.$$

The exact fraction is **19,547,372,494,636,169,574,545 of 19,548,063,559,901,161,830,545**. Each test leaves $(p+1)/2$ classes modulo $p$. [Criteria.lean](Criteria.lean) uses the Chinese remainder theorem to multiply those counts, giving 691,065,264,992,256,000 remaining classes. A failed test gives no conclusion about an individual representation.

* `NaturalIndices.full_cover` proves positivity of $a(n)$ and `full_ordinary` gives the three nonnegative indices.
* `full_count` and `tested_ok` count the classes and prove the result on their union.
* `left_over` gives a necessary and sufficient condition for finishing the problem. It is enough to solve the integer sector problem for inputs above a billion on the remaining classes.

The larger certificates are supplementary to the two-prime submission. They keep the same geometric proof and use the rank 255 marker in [OrbitCore.lean](OrbitCore.lean). Surviving axes can now have squared length up to $12\cdot 10^9+2$.

| Prime | Projective states | Leaves after local tests | Active leaves | Uses a second digit |
|---|---:|---:|---:|:---:|
| 11 | 210 | 2,936 | 806 | Yes |
| 13 | 287 | 1,130 | 38 | No |
| 17 | 477 | 2,612 | 205 | Yes |
| 19 | 590 | 3,797 | 280 | Yes |
| 23 | 852 | 4,450 | 103 | Yes |
| 29 | 1,335 | 4,756 | 77 | No |
| 31 | 1,520 | 6,154 | 124 | No |
| 37 | 2,147 | 6,885 | 54 | No |
| 41 | 2,625 | 12,385 | 280 | Yes |
| 43 | 2,882 | 24,661 | 645 | Yes |
| 47 | 3,432 | 17,681 | 213 | Yes |
| 53 | 4,347 | 22,153 | 114 | No |
| 59 | 5,370 | 23,669 | 236 | No |
| 61 | 5,735 | 23,893 | 242 | Yes |

[Lifted.lean](Lifted.lean) resolves ambiguous transitions with an extra congruence. Suppose $A t=p y$ and $y$ lies on the line $r$ modulo $p$. Then $(e\times r)^T A$ annihilates $t$ modulo $p^2$ for any coordinate vector $e$. Taking one row from each of the two moves gives two equations. The cross product $u$ of the rows is a multiple of $t$ modulo $p^2$, since the squared norm $t\cdot t$ is a unit. If $D t=d z$ with $D^T z=d t$, then possible marks $u,v$ on the source and target must satisfy

$$ (D u)\times v\equiv (D^T v)\times u\equiv0\pmod{p^2}. $$

The checker retains every compatible transition and tests the rank or axis condition on the refined data. An unrestricted zero mark works when the first digit already suffices.

## Find examples

Run these commands in this directory with Python 3.10 or newer.

```sh
python3 witness.py 0 26 1000000000 10000000000
python3 audit.py
```

The witness search checks every returned triple with exact integers. For large inputs it tries Euclidean descent on $6(n-x^2)+1$. A failed fast search is inconclusive. The `--exhaustive` option tries every allowable square and hexagonal index if needed, which can be slow. For example,

$$10^{10}=32^2+P_5(76850)+P_6(23887).$$

The independent audit reads the packed tables, solves the linear dependencies by rational row reduction, checks the transitions, and rejects 18 deliberate mutations. It also compares the multiplicities of 113,910 pairs of indices with the norm criterion through 250,000.

## Reproduce the proofs

Use [the pinned project tree](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363) with `tools/oma.sh setup` complete. In this directory run

```sh
python3 verify.py
```

The script verifies the hashes of the statement and its two parent files and rebuilds them in a fresh directory. The 164 axiom checks for the reduction and the direct statements allow only `propext`, `Classical.choice` and `Quot.sound`.

To replay the extended result and all its dependencies, run

```sh
python3 extended_verify.py
python3 extended_audit.py
python3 extended_audit.py --mutate 13 17
```

The full replay runs 7,991 axiom checks and can take several hours on one CPU core. To check a single extension, use `python3 extended_verify.py --only 17`. The separate Python audit verifies the projective lines, inequalities, rank decreases, axes and second digits. The last command also checks that 27 deliberately damaged inputs are rejected.

A separate C++20 calculation covers every integer through $10^{10}$ in three different orders. This is computational evidence beyond the Lean bound.

```sh
g++ -O3 -std=c++20 sweep.cpp -o sweep
./sweep
```
