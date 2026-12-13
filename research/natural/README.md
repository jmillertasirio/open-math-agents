# Ordinary squares, pentagonal numbers and hexagonal numbers

[OEIS A160324](https://oeis.org/A160324) asks whether every nonnegative integer has a representation

$$n=x^2+P_5(y)+P_6(z),\qquad P_5(y)=y(3y-1)/2,\quad P_6(z)=z(2z-1),\qquad x,y,z\ge 0.$$

## Verified results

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

A separate C++20 calculation covers every integer through $10^{10}$ in three different orders. This is computational evidence beyond the Lean bound.

```sh
g++ -O3 -std=c++20 sweep.cpp -o sweep
./sweep
```
