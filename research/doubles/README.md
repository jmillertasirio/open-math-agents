# Two heptagonal terms and one hexagonal term

For $P_k(t)=(k-2)\binom{t}{2}+t$, consider the $(6,7)$ row of the mixed-sum question in [OEIS A255916](https://oeis.org/A255916). The order of the three summands matters for the signs.

$$
n=P_7(x)+P_6(y)+P_7(z),\qquad
x\in\mathbb Z,\quad y,z\in\mathbb N.
$$

[Signed.lean](Signed.lean) proves existence for **1,038,920,287 of the 2,074,763,691 residue classes** below, without any bound on $n$. This is $50.074150204\%$. It also gives the extra condition

$$
\gcd(10x-3,4y-1,10z-3)=1.
$$

These are sufficient conditions. The other inputs remain outside this theorem. A [separate finite calculation](https://github.com/jmillertasirio/open-math-agents/tree/research/fourrows/research/fourrows) covers every $n$ through a billion for the original representation question. This directory is a research supplement to [#290898](https://github.com/lefttosolve2/open-math-agents/pull/290898).

## Which inputs are covered?

Put $M=40n+23$. Say that $p$ passes if $-5M$ is a **nonzero** square modulo $p$.

| Condition at 3 | Additional tests | Number of classes |
|---|---|---:|
| $n\equiv2\pmod3$ | At least one of 7, 11, 13, 17, 19, 23, 31 passes. | 682,878,777 |
| $n\equiv4,7\pmod9$ | At least two of 7, 11, 13, 17, 19 pass, or both 7 and 23 pass. | 356,041,510 |

The cases are disjoint. Each prime test succeeds on $(p-1)/2$ residues and fails on $(p+1)/2$. Multiply these weights for each of the 128 possible patterns and include the corresponding residues modulo 9. The common period is $9\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot31$. [Classifier.lean](Classifier.lean) defines the tests. [Residues.lean](Residues.lean) proves the exact class count by the Chinese remainder theorem.

For instance, $n=43{,}861$ belongs to the second case. One answer is $P_7(-129)+P_6(2)+P_7(29)$. The Lean examples in [Combined.lean](Combined.lean) and [Signed.lean](Signed.lean) include $10^{100}+1$ in the first case and $10^{100}+3$ in the second.

## How the proof works

1. **Make a primitive point.** The square completion is
   $$a^2+b^2+5c^2=M,\qquad (a,b,c)=(3-10x,3-10z,1-4y).$$
   [Sphere.lean](Sphere.lean) starts with a primitive three-square representation of $5M$, using Legendre's theorem and a quaternion argument for lifting square factors. Exactly one coordinate is divisible by 5. Divide it by 5 and divide the other two, viewed as a Gaussian integer, by a factor of norm 5. [Diagonal.lean](Diagonal.lean) proves primitivity and the residue restrictions. Choose signs to obtain $a,b\equiv3\pmod{10}$ and $c\equiv1\pmod4$.
2. **Identify the sign obstruction.** We need $c\le1$ and at least one of $a,b$ to be at most 3. The two heptagonal coordinates are interchangeable. [Translate.lean](Translate.lean) returns to the original statement, including zero indices. Under the assumption of failure, every oriented primitive point has $c>1$ or both $a>3$ and $b>3$.
3. **Separate local directions.** A cell records projective directions at two moduli, together with the parities modulo 4. For the first case use $3,9,27$ successively at the first place and the passing prime at the second. A cell already ruled out at a coarser level rules out all its lifts. For the second case $3$ divides $M$ exactly once. Use the two passing primes and also record one of the four directions $(1,0,\pm1),(0,1,\pm1)$ modulo 3. See [Catalog.lean](Catalog.lean), [Rows.lean](Rows.lean) and [RTag.lean](RTag.lean).
4. **Exclude cells.** The proof checks a collection of rational isometries on each source cell. An isometry must preserve integrality, the norm, primitivity and the required congruences. There are two ways to exclude a cell.
   * A transfer can only land in cells already excluded. [Project.lean](Project.lean) and [RProject.lean](RProject.lean) use modular factorizations to check every possible image.
   * Failure gives two disjunctions of strict linear inequalities for each legal isometry. A finite tree splits on these choices. Each leaf supplies nonnegative integer weights, at least one positive, whose weighted sum of rows vanishes. This would give $0>0$. [Descent.lean](Descent.lean) and [RDescent.lean](RDescent.lean) check these trees. [RLook.lean](RLook.lean) also permits a forced next cell and pulls its inequalities back to the source.
5. **Close cycles.** Some transfers leave only one possible next cell. For a cycle, the product rotation acts repeatedly on integral points of fixed norm. [Orbit.lean](Orbit.lean) checks an identity giving
   $$D(u_{i+3}-u_i)=C(u_{i+2}-u_{i+1}),\qquad D\ge2,\quad\gcd(C,D)=1$$
   for each coordinate. It follows that $D^k$ divides every difference $u_{i+1}-u_i$ for $i\ge k$. Boundedness forces a fixed point. The certificate identifies its axis. Primitivity reduces the axis to two possible vectors. Whenever its norm has the right residue, the proof supplies a primitive point of that norm with all the right signs.

The seven cases with a split 3 and eleven cases with a single factor of 3 are combined in [Signed.lean](Signed.lean). The proof does not assume that any search program is complete. It needs only the data checked by the Lean lemmas.

## Find a witness

Use Python 3.10 or later. From this directory run

```sh
python3 witness.py --count 0 11 43861
python3 -m unittest -v test_witness
```

The program tries to write $(M-5c^2)/2$ as a sum of two squares, then takes their sum and difference to obtain the heptagonal coordinates. It verifies each returned answer against the original polynomials and the gcd condition. It uses exhaustive fallback through 100,000. Above that point a fast search can be inconclusive. The optional `--exhaustive` flag may take a long time.

## Reproduce the proof

This branch uses [Open Math Agents at 4d614dff6](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). Run `tools/oma.sh setup` from the repository root to obtain the pinned Formal Conjectures project and Lean 4.33.1. Use a Linux system with Python, a C++20 compiler and several GB of free space. The generator writes 458,227,031 bytes of Lean source in 55 files. [certificates.json](certificates.json) pins every SHA-256 digest. The generated files are omitted from Git.

From `research/doubles`, first try the common lemmas and a small example.

```sh
python3 verify.py --common --replay
python3 generate.py --only Q27P7 --out sample
python3 test_audit.py sample
python3 verify.py --generated sample --only Q27P7 --replay
```

For the full computation use a fresh output directory.

```sh
python3 generate.py --sanitize --out build
python3 audit.py build
python3 verify.py --generated build --replay
```

The final command builds 22 common modules, the 55 generated modules and `Signed.lean`. It checks 5,928 axiom reports, allowing only `propext`, `Classical.choice` and `Quot.sound`. The upstream OEIS statement is hash-checked separately. Use `--repo /path/to/open-math-agents` to point to a prepared checkout elsewhere. The largest cases take hours each. Budget days on one CPU. `--jobs 2` runs independent columns in parallel if there is enough RAM. Leave off `--replay` to skip an additional pass through `leanchecker`.

## Independent checks

[audit.py](audit.py) reads the generated Lean data. It recomputes modular images by spanning matrix columns, checks the sign trees with integer arithmetic, follows every product and verifies each exceptional representation. It shares the module list and hash check with the generator. It does not call the search code or Lean. The totals include intermediate levels at 3.

| Quantity | Count |
|---|---:|
| Matrices | 29,933 |
| Cells across all levels | 4,609,680 |
| Cells at the final levels | 4,297,680 |
| Cells explicitly excluded, including reflections | 2,417,872 |
| Transfer steps outside trees and cycles | 1,026,858 |
| Projected destinations checked | 13,403,321 |
| Sign trees | 182,422 |
| Trees using a forced next cell | 190 |
| Leaves | 2,915,820 |
| Cycles | 338 |
| Distinct inputs needing an exceptional witness | 47 |

The largest exceptional input is 43,861. [test_audit.py](test_audit.py) bypasses the hash check to confirm rejection of twelve corruptions of the small example and nine alterations to a test tree.

[Sphere.lean](Sphere.lean) preserves the source and authorship notes for the Legendre proof and [Translate.lean](Translate.lean) credits the doubled polygonal identity. The primitive lifting and rotation arguments also build on the companion [natural-index](https://github.com/jmillertasirio/open-math-agents/tree/research/natural/research/natural) and [mixed (5,6)](https://github.com/jmillertasirio/open-math-agents/tree/research/sporadic/research/sporadic) proofs.
