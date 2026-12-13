# Four signed cubes

Consider the [Left to Solve question](https://lefttosolve.com/p/mse-2751881) about integers congruent to 4 or 5 modulo 9. For a representation by four signed cubes, the **height** is the largest absolute value of a base.

## Infinitely many representations

[AllBillion.lean](AllBillion.lean) proves `FourCubes.allThroughBillion`. **Every integer from −1,000,000,000 to 1,000,000,000 has infinitely many representations by four signed cubes.** This includes zero and every residue class. The limit here concerns the target. There is no upper bound on the allowed bases.

For the two exceptional classes, [InfiniteBillion.lean](InfiniteBillion.lean) proves more. One can choose a starting quadruple and then specify any positive modulus M and any lower bound B. There is another representation preserving both pair sums and the four original residues modulo M, with two bases above B, two below −B, and four pairwise distinct absolute values. The core statement `MixedPairs.large` works without a target size bound whenever the necessary mixed pairing is available.

A separate computation finds the starting quadruples. Each target is first taken nonnegative. The first two cubes have a negative sum and different bases. The other pair has positive sum. Four cubes adding to 4 or 5 modulo 9 all have the same nonzero residue modulo 3. Hence the negative product of the pair sums is 2 modulo 3 and cannot be a square.

Write the positive and negative pair sums as u and −v. The classical method uses a Pell equation with discriminant uv. We use the discriminant uv times a square chosen to preserve the requested residues. The two displacements are different because their ratio is controlled by strict inequalities between u, v and the Pell parameters. The multiplier can be made large enough to separate the four absolute values. See [Mordell's 1936 note](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1936.2/ICM1936.2.ocr.pdf#page=28), [his correction concerning repeated bases](https://academic.oup.com/jlms/article/s1-32/3/383/799563) and [Schinzel and Sierpiński, 1958](https://doi.org/10.4064/aa-4-1-20-30).

For every other class we use the [existing Lean proof by justusklocke-cloud](https://github.com/lefttosolve2/open-math-agents/blob/e62fb166ad1861145a3e8b0c50d08538937a98d8/proofs/mo-289554.lean#L3-L895). This part has no size restriction. The check script verifies the SHA-256 digest of the source in this checkout and compiles only the proved helper declarations with Mathlib. It does not depend on a conjectural statement.

To verify these results, run the following from the directory containing `verify_all.py`, after setting up the repository with `tools/oma.sh setup`. The script uses a fresh temporary directory and runs the proofs sequentially. Allow about 20 GiB of available memory for the largest file.

```bash
python3 verify_all.py
```

Use `--only infinite` for the infinitude results or `--only heights` for the sharp finite bounds alone. Use `--only density` to include infinitude and the density theorems without the height proofs.

## Zariski density

[DenseSection.lean](DenseSection.lean) proves `CubeSurface.denseOfStart`. For a target n in either exceptional residue class with a nondegenerate mixed pairing, let S be the sum of the four bases of that starting solution. Consider the two equations

    x³ + y³ + z³ + w³ = n
    x  + y  + z  + w  = S.

Fix any positive modulus M and any lower bound B. Keep only integral solutions matching the four starting residues modulo M, with all four magnitudes distinct and above B. **Every polynomial vanishing on those solutions vanishes on the entire surface given by the two equations**, over any field of characteristic zero. The theorem `denseThroughBillion` provides such a section unconditionally for every exceptional target with |n| ≤ 1,000,000,000.

The first Pell move produces large positive x and z and large negative y and w. Re-pairing by sign makes U = x + z range over infinitely many values. A second Pell move gives infinitely many values of R = x − z for each of them. Put V = S − U and T = y − w. The equations give

    3V T² = 4n − U³ − V³ − 3U R².

After clearing powers of 3V we can write a polynomial as A + TB, where A and B depend only on U and R. Interpolating twice gives a polynomial identity for A² and B². If B were nonzero, comparing leading coefficients in R would give incompatible orders of vanishing at U = 0, since S ≠ 0. Interchanging pairs covers V = 0.

### What would give density on the full cubic?

[GlobalDensity.lean](GlobalDensity.lean) proves `SieveInfinity.denseOfMoving`. It suffices to have mixed pairings whose ordinary sums S are unbounded in absolute value. For each M one can fix **one** suitable class of quadruples modulo M. Infinitely many distinct sections occur in it. Interpolating across the sections gives the analogous polynomial conclusion with only the cubic equation imposed.

[SieveInfinity.lean](SieveInfinity.lean) retains the pair signs and differences in the [arithmetic reduction](https://github.com/lefttosolve2/open-math-agents/pull/280462). Under `Hypothesis116`, the case of [Hypothesis H](https://mathworld.wolfram.com/SchinzelsHypothesis.html) for two linear polynomials and a sextic, `conditional` gives infinitely many representations of every integer. In [GlobalDensity.lean](GlobalDensity.lean), `moving` produces the unbounded sums and `conditionalDensity` gives density on the full cubic for all exceptional targets. **These last conclusions assume an open conjecture.** The fixed-sum theorem through one billion above uses no prime-value hypothesis.

## Sharp finite bounds

For each row the Lean theorem proves that a single height bound H works for **all** targets in these two residue classes with |n| at most the indicated limit if and only if H is at least the stated minimum. Both signs are included. The general conjecture with no limit on |n| remains open.

| Absolute limit | Minimum H | Witness to sharpness | Kernel proof |
|---:|---:|---:|---|
| 100,000,000 | 955 | 72,190,030 | [CubeHeight.optimalHeight](SharpHeight.lean) |
| 1,000,000,000 | 1,285 | 969,949,102 | [Billion.optimalHeight](SharpBillion.lean) |

The witnesses attain these bounds exactly.

    72,190,030 = 955³ − 149³ − 674³ − 788³
    969,949,102 = 1285³ − 167³ − 1196³ + 826³

### How to check the proofs

Both height files are standalone. They use the Lean kernel for finite computations, including the lower bounds. Each ends with `#print axioms`. The reported axioms are a subset of `propext`, `Classical.choice` and `Quot.sound`. The Python and C++ programs are optional cross-checks.

Run from the root of an Open Math Agents checkout with `tools/oma.sh setup` complete. The tests here used Lean 4.33.1 with [Mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Run the files one at a time. Allow about 16 GiB of free memory for the larger certificate.

```bash
proofs="$PWD/research/four-cubes"
cd .oma/formal-conjectures
lake env lean -j1 "$proofs/SharpHeight.lean"
lake env lean -j1 "$proofs/SharpBillion.lean"
```

### Find a solution

From this directory, with Python 3.10 or later, run

```bash
python3 solve.py 4 13 -72190030 969949102
python3 solve.py --height 1284 969949102
python3 -m unittest -v test_solve
```

The solver adds all admissible bases in increasing order of absolute value. It keeps one pair for every attainable two-cube sum. At each insertion it tests whether the complementary pair is present. Since repeated bases are allowed, the first success has minimum height. The default cap of 1285 suffices through one billion. Outside that range a failed search only rules out heights up to the cap. A search with no solution within the cap exits with status 1.

### How the certificates work

After a possible change of signs we have n = 9k − 4. Every cube is 0 or ±1 modulo 9, so each of the four bases x must be 2 modulo 3. Each contributes the integer (x³ + 1)/9 to k. A bit set represents all currently reachable partial sums. Shifting for each possible base and taking the union adds one cube. We can discard bits at intermediate stages because the upper bound only needs one witness per target.

The larger certificate subdivides k by its remainder modulo 7. The corresponding single-base remainders are 0, 1 and 4. Each of seven masks is built by restricting these remainders one base at a time. The two hardest masks use two sets of restrictions each. The remaining 2,815 positions have explicitly checked witnesses stored in groups of four ten-bit indices. The file proves that every bit set by either method comes from a valid representation, then checks full coverage.

For the lower bound, negate the target and shift the single-base contributions to nonnegative weights. At height 1284, the target 969,949,102 gives a required sum of 870,005,658 for the weights (x³ + 2200000006)/9. The possible weights occupy nine residue classes modulo 28, yielding just twelve multisets of four remainders with the required total. For each multiset, the kernel checks that the bit set of possible sums for one pair does not intersect the reflected and shifted set for the complementary pair. The smaller proof uses the same idea modulo 14.

### Independent range search

A C++20 program marks **all** sums of three contributions by enumerating the bases in sorted order. It tests the fourth contribution across consecutive blocks of 64 targets. This method is independent of the Lean mask profiles and their supplementary witnesses.

```bash
g++ -O3 -std=c++20 -Wall -Wextra -pedantic range.cpp -o range
./range 2000000000 954 955 1284 1285
```

| Height | First missing positive target in the two classes |
|---:|---:|
| 954 | 72,190,030 |
| 955 | 175,939,466 |
| 1284 | 969,949,102 |
| 1285 | 1,224,338,630 |

This last table reports the independent program's output. The formal theorems above state the two sharp bounds for the indicated finite intervals.

## Related work on the unbounded problem

The [arithmetic reduction](https://github.com/lefttosolve2/open-math-agents/pull/280462) gives sufficient factor tests and proves a bounded sieve and a conditional implication from a restricted form of Schinzel and Sierpiński's Hypothesis H. The [odd-input reduction](https://github.com/lefttosolve2/open-math-agents/pull/280192) gives a norm criterion for prescribed pair sums. Both leave open hypotheses. The finite results here are unconditional and independent of both reductions.

These files document calculations for the [original question](https://math.stackexchange.com/questions/2751881). No priority claim is intended.
