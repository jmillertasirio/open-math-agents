# Checking all normalized rotations for 56,598,313

The [argument](Proof.md) rules out $P=56{,}598{,}313$ as the only base-ten Wieferich prime above 487 in the reduced joint denominator. As a result, the [two-block construction](../README.md) requires a base-ten Wieferich prime outside $3,487,56598313$, whatever the block width. The conclusion also holds for a [finite collection of blocks](../Words.md) with square joint denominator and at least one nonconstant word.

[Checks.lean](../Checks.lean) proves the implications from the two explicit finite tests. The table below reports **computer-assisted results** for those tests. The C++ programs and their evaluations are outside the Lean proof.

| Search | Unit representatives | Extra representative | Last unit eliminated | Extra case eliminated |
| --- | --- | --- | ---: | ---: |
| [Forward](forward.cpp) | $3+jP$, $0\le j<P$ | $3P$ | 317 | 17 |
| [Backward](backward.cpp) | $1+jP$, $0\le j<P$ | $P$ | 332 | 4 |

Counts in the last two columns are adjacent comparisons. The input has one more digit. Each program verifies 56,598,314 cases, including the extra one. The two checks use different representatives, directions and state descriptions. Their last comparison numbers can therefore differ. There are zero unresolved cases in either direction.

## Replay

Run the following from this directory with Python 3.10 or newer and a C++20 compiler. OpenMP is used by default. For a serial build add `--no-openmp`. Set `CXX` to select a different compiler in place of `g++`.

```sh
python3 reproduce.py --test-only
python3 reproduce.py --threads 4
python3 reproduce.py --both --threads 4
```

The default command runs [the regression tests](probe.cpp) and the full forward check. The last command also runs the full backward check. The wrapper builds in a temporary directory and checks the exit status and the SHA-256 digest of each exhaustive transcript. After the special case, each numerical row gives the comparison number, the number eliminated **at that step**, and the number remaining. Selected rows only are printed. Both programs return failure if even one representative survives the guard of 1,600 comparisons.

The quick regression tests check all 80,000 forward transition tables against direct arithmetic using actual decimal prefixes with gaps between the thresholds. They also compare the two programs on the same 24,000 pairs of shifts. For a first failure at $n$, the opposite direction must reject the same $n+1$ digits and accept the corresponding shorter window of $n$ digits. Finally 3,000 of the cases are checked directly on three input digits. These diagnostics take seconds and do not replace the exhaustive checks.
