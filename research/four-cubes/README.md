# Four signed cubes

Consider the [Left to Solve question](https://lefttosolve.com/p/mse-2751881) about integers congruent to 4 or 5 modulo 9. For a representation by four signed cubes, the **height** is the largest absolute value of a base.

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

Both Lean files are standalone. They use the Lean kernel for finite computations, including the lower bounds. Each ends with `#print axioms`. The reported axioms are a subset of `propext`, `Classical.choice` and `Quot.sound`. The Python and C++ programs are optional cross-checks.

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
