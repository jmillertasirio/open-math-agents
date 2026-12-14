# Three consecutive polygonal numbers past twice the square of the order

For $m\ge3$ and $n\ge0$, write $P_k(x)=(k-2)\binom{x}{2}+x$. The Lean theorem [`sun_range`](TwiceAll.lean) proves

$$
n\le 10^9\quad\text{or}\quad49n\le100m^2
\quad\Longrightarrow\quad
n=P_{m+1}(x)+P_{m+2}(y)+P_{m+3}(z)+r
$$

for some **nonnegative** integers $x,y,z,r$ with $r\le m-3$. Both endpoints are included. Thus for each $m$ the proof reaches the larger of one billion and $\lfloor 100m^2/49\rfloor$. The unrestricted conjecture remains open.

For example, at $m=10^6$ the quadratic endpoint has the representation

$$
2{,}040{,}816{,}326{,}530
=P_{1000001}(1637)+P_{1000002}(961)+P_{1000003}(694)+421833.
$$

## Which file proves what?

| Entry point | Result |
|---|---|
| [`Improved.lean`](Improved.lean) | For $m\ge4$, `improved_range` gives $49n\le100m^2$. This proof needs five affine tables and six geometric certificates. |
| [`TwiceRange.lean`](TwiceRange.lean) | The intermediate theorem `twice_range` reaches $2m^2+2\lfloor\sqrt m\rfloor-1$ for $m\ge4$. |
| [`Billion.lean`](Billion.lean) | `checked` handles every order through $n=10^9$, including $m=3$ where $r=0$. |
| [`Initial.lean`](Initial.lean) | `initial_range` resolves the finite hypothesis H1 of the submitted reduction. |
| [`TwiceAll.lean`](TwiceAll.lean) | `sun_range` combines the results. The theorem `tail_iff` characterizes the remaining problem for $m\ge4$. |

Start with [the mathematical argument](ARGUMENT.md) for the rotations, the six geometric certificates and the interval bounds.

### Relation to Left to Solve

The parent [reduction by @yuka30240](../../reductions/OeisA160324.conjecture4.R1.lean) uses $d=m-1$ and $n=dq+t$ with $0\le t<d$. It separates the order $m=3$ from its fixed-quotient question H2 for $m\ge4$.

[PR #292832](https://github.com/lefttosolve2/open-math-agents/pull/292832) targets that H2. The [submitted file](Reduction.lean) proves the case $q\ge30000$, $2q\le3d+7$ and reduces the rest to two questions. Its H1 is finite. Its H2 is a band on odd lattice points. This directory extends that submission. In particular, the stronger coefficient $100/49$ and the billion-range verification are on the fork.

The remaining question for $m\ge4$ is exactly [`Tail`](TwiceAll.lean). It concerns $q\ge30000$, $dq+t>10^9$ and $49(dq+t)>100(d+1)^2$. A point on a sphere of squared radius $8(q-j)+3$ must lie in a specified band, with two necessary bounds on $j$. The equivalence includes the exceptional index zero. For $m=3$, see also [the separate work on A160324](https://github.com/jmillertasirio/open-math-agents/tree/research/natural/research/natural).

## Get a witness

Python 3.10 or later suffices. In this directory run

```sh
python3 witness.py 1000000 2040816326530
python3 witness.py 3 1000000000
python3 -m unittest -v test_witness
```

The program reads the affine data when available. Otherwise it searches directly through one billion. On larger inputs it samples the sphere levels or, for smaller orders, uses a modular root and Euclidean descent on a binary quadratic form. Every answer is checked against the original equation using integers. Failure of a fast search is inconclusive. The optional `--exhaustive` fallback can take very long.

## Check the Lean proof

This branch is based on [Open Math Agents at 4d614dff6](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). Run `tools/oma.sh setup` at the repository root first. It prepares the pinned Formal Conjectures project and Lean 4.33.1. From `research/levels` choose one command.

```sh
python3 verify.py --quadratic --replay
python3 verify.py --replay
```

The first command stops after the stronger quadratic result with 426 axiom reports. The second includes the billion-range computation, the finite initial hypothesis and the final equivalence, with 2,749 reports across 97 local modules. A full run can take hours. Use `--jobs 2` if sufficient memory is available. Leave off `--replay` to skip the second pass through `leanchecker`. For a separate prepared checkout, pass `--repo /path/to/open-math-agents`.

The verifier checks the hashes of the two upstream sources, compiles the proof in a fresh directory with implicit parameter creation disabled and checks `#print axioms` for each local theorem or lemma. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The original conjecture in Formal Conjectures is a statement to prove. None of the results here assumes its proof.

## Reproduce and audit the data

The Lean check does not execute a generator. All input data are in the Lean files. The following additional checks use Python and, for regeneration, a C++20 compiler.

```sh
python3 sectors.py --check
python3 audit.py --mutations
python3 regenerate.py --sanitize
```

* `sectors.py --check` rebuilds the six geometric certificates in memory. [The independent reader](audit_sectors.py) parses their Lean expressions and recovers mixed terms by polarization.
* [The numerical audit](audit.py) checks 205,467 affine intervals in 30,000 rows. It independently reconstructs the scaled sums in absolute coordinates for 33,761 blocks representing 16,666,607,262,964 pairs of order and input. The mutation tests check rejection of 29 damaged geometric certificates and six damaged numerical inputs.
* [Regeneration](regenerate.py) compares all six geometry files and all 64 modules under `tables/` byte for byte. The command enables C++ undefined-behavior checks. Add `--affine-only` to stop after the sphere certificates and the five affine tables.

## Sources and credit

Zhi-Wei Sun posed this problem in [On universal sums of polygonal numbers](https://arxiv.org/abs/0905.0635). See [OEIS A160324](https://oeis.org/A160324) and `OeisA160324.conjecture4` in Formal Conjectures. Yi Yu's preprints give a [uniform range through $m^2+m$](https://doi.org/10.5281/zenodo.24769206) and a [superquadratic range for sufficiently large orders](https://doi.org/10.5281/zenodo.24805705). The purpose here is an explicit bound with a machine-checked proof at each order. No priority claim is intended.

The three-square argument in [Reduction.lean](Reduction.lean) adapts [@yongukpark's proof](../../proofs/oeis-a377224.R2.H1.lean), building on @JamesSlash and @amurthy04. The two-triple finite test follows the [earlier 60-level proof](../../proofs/OeisA160324.conjecture4.R1.H2.R1.H1.lean). See the source headers for details.
