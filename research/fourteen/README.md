# Practical plus 14-gonal numbers

**Every sufficiently large integer is the sum of a practical number and an ordinary 14-gonal number.** The index in $U(k)=k(6k-5)$ can be any nonnegative integer. [Read the proof](Proof.md) or see [the Lean file submitted as PR #304695](https://github.com/lefttosolve2/open-math-agents/pull/304695).

This proves the $s=14$ case of [Somu and Tran, Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The exact maximum asked for in [OEIS A373617](https://oeis.org/A373617) remains open in this branch. The [scope check](Scope.md) compares the source and the Lean statement.

The table has 79 entries, ending at 106878. Lean checks the exact list through $10^8$ using the earlier finite proof. Two separate C++ searches through $10^{11}$ found exactly the same entries. The [finite checks](Finite.md) explain the distinction and how to reproduce them.

| Result | Where to look |
| --- | --- |
| Explicit upper bound, eventual representation and finiteness | [Reduction.lean](Reduction.lean), `effective`, `eventual`, `finite` |
| Necessary conditions on any remaining large exception | [Reduction.lean](Reduction.lean), `narrow`, `two_roots` |
| The two outstanding finite questions | [Reduction.lean](Reduction.lean), `H1` and `H2` at the end |
| Table and exact tests on every input through 106878 | [Evidence.lean](Evidence.lean), [Listed.lean](Listed.lean) |
| Exact list through 100 million and conditional full solution | [Assembly.lean](Assembly.lean), `exact_through`, `remaining`, `maximum_if` |
| A small checker for an individual decomposition | [Witness.lean](Witness.lean), [Samples.lean](Samples.lean) |

The main proof follows one polynomial root through overlapping sets of powers of two and three. If every candidate failed, several of its remainders would have to be equal as ordinary integers. A polynomial difference divisible by two large prime powers bounds this common remainder away from zero. Two certified exchanges of powers then give a practical summand. The resulting bound is far beyond enumeration. For the exact maximum, the remaining finite questions also use the fact that every small modulus coprime to six has at most one root in a counterexample.

## Find an example

From the repository root, the first command prints $106879=96000+U(43)$ and the second emits a standalone proof importing the certificate checker.

```sh
python3 -B research/fourteen/witness.py 106879
python3 -B research/fourteen/witness.py 1523 70457 106879 --lean
```

The search is sufficient. A report of no witness does not prove an exception. [Samples.lean](Samples.lean) includes the consecutive inputs $10^8$ and $10^8+1$ and an example with 1000 decimal digits.

## Replay in Lean

Start in the root of a checkout of this branch. Use the first line once to initialize the project's Lean environment. The default replay checks the new work, including the small table and sample certificates. The optional full replay additionally checks the two earlier upstream proofs and the assembly. The long earlier proof can take several minutes each for compilation and replay.

```sh
tools/oma.sh setup
python3 -B research/fourteen/verify.py --replay
python3 -B research/fourteen/verify.py --replay --full
```

[verify.py](verify.py) checks the pinned SHA-256 digests of the upstream files and builds everything in an empty temporary directory. Its full mode gives the two upstream declarations named `OMA.solution` distinct final names so they can be imported together. The proofs are unchanged. The script checks that the axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The conjecture placeholder in the statement is never used as a proof. The default replay on Lean 4.33.1 passed 78 axiom checks. The two earlier proofs and five conclusions in the assembly also passed replay.

## Reproduce the arithmetic and finite searches

These checks use Python 3.10 or later with its standard library and a C++20 compiler. The first line uses only Python. The second includes boundary tests and both C++ programs through $10^8$ with undefined-behavior checks. The last runs the full comparison and needs about 6.3 GB for the larger table. The two executables run in sequence.

```sh
python3 -B research/fourteen/test_runs.py --python-only
python3 -B research/fourteen/test_runs.py --sanitize
python3 -B research/fourteen/test_runs.py --limit 100000000000 --threads 3
```

[intervals.py](intervals.py) recomputes the 94-period bounds with exact integer intervals and verifies the two exchanges with rational bounds for logarithms. [certificates.py](certificates.py) regenerates the small certificate data and can print the table with `--table`. [Sweep.cpp](Sweep.cpp) and [Cover.cpp](Cover.cpp) each write the two-column table to standard output. The runner compares both with the regenerated table and a fixed hash of the published b-file.

## Sources and credits

The [statement](../../statements/oeis-a373617.lean) is due to @niclorusso. The [initial reduction](../../reductions/oeis-a373617.R1.lean) by @yukimiyazaki proves the failure at 106878. The [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/129109) by @jh005479-sudo gives the practical multiplication and permutation lemmas and covers large inputs in classes 1 and 4 modulo five. Full replay uses the existing [proof through 100 million](../../proofs/oeis-a373617.R1.H1.lean) and the [remaining finite split classes](../../proofs/oeis-a373617.R1.H2.R1.H1.lean).

Prepared with Codex for @jmillertasirio under the repository's [Apache 2.0 license](../../LICENSE).
