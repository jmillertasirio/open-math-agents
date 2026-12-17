# The complete exception list for A373421

Exactly **13** positive integers are not a practical number plus an ordinary pentagonal number. They are

```text
10 15 22 27 103 114 186 244 494 619 1154 1854 2671
```

This directory contains two ways of reaching the result. Both use the convention that index zero is allowed.

| Method | What is verified |
|---|---|
| **Combined Lean proof** | [Maximum.lean](Maximum.lean) verifies the original maximum statement from prior project contributions, with the last step by [@damred](https://github.com/lefttosolve2/open-math-agents/pull/304418). [Complete.lean](Complete.lean) adds the full list and the cardinality, using the [finite table proof](../Table.lean) from this branch. |
| **Second argument** | The [proof](Proof.md) uses the two endpoint powers of the smooth moduli. Two implementations of each enumeration agree. Lean proves the small table, stability, each individual candidate representation and elimination of all 64 large-input triples. The completeness of the enumerations in this argument still relies on external integer arithmetic. |

## 1. Reproduce the combined Lean proof

Run the commands from the repository root on this research branch. They require Python 3.10 or later, the project's Lean environment and the GitHub CLI for retrieving one pinned input. The verification script itself uses local files only.

```sh
tools/oma.sh setup
work=$(mktemp -d)
gh api 'repos/lefttosolve2/open-math-agents/git/blobs/8cdd5c6c67e61fe67134a8f3868d612242ae89cf' \
  -H 'Accept: application/vnd.github.raw+json' > "$work/Last.lean"
python3 -B research/polygonalsum/sharp/verify_maximum.py \
  --last "$work/Last.lean" --replay
```

The external input is [the final proof from PR #304418 at commit 97ca0ed](https://github.com/lefttosolve2/open-math-agents/blob/97ca0ed553c714c376be6f4ac391135c586be35a/proofs/oeis-a373421.R1.H2.R1.H2.R1.H2.lean). Its SHA-256 is `de383f6fee9510d54f0cffd26d4e0ddefb8f9519270d60c5f518f2d5e206955e`. It is used unchanged, with an axiom query appended. [verify_maximum.py](verify_maximum.py) checks all upstream input hashes before compilation. It renames just the final declarations of the other three proof files to allow importing them together, since each is named `OMA.solution` upstream.

The [statement](../../../statements/oeis-a373421.lean) is by @niclorusso. The [first reduction](../../../reductions/oeis-a373421.R1.lean) uses the [proof at 2671](../../../proofs/oeis-a373421.R1.H1.lean), including the shorter argument by [@Smarcastic](https://github.com/lefttosolve2/open-math-agents/commit/72456bb5e55851ce61d5e9cef9852cdf1c008a22). The [second reduction](../../../reductions/oeis-a373421.R1.H2.R1.lean) uses [@timzbinden08-afk’s finite interval](../../../proofs/oeis-a373421.R1.H2.R1.H1.lean). The [third](../../../reductions/oeis-a373421.R1.H2.R1.H2.R1.lean) uses [@xor2k’s two classes modulo five](../../../proofs/oeis-a373421.R1.H2.R1.H2.R1.H1.lean) and @damred’s remaining three classes. The combined proof depends on their results. The new list proof also uses the elementary product lemmas from [@William7743’s branch of reductions](../../../reductions/oeis-a373421.R1.H2.R2.lean).

The final declarations are `verify_maximum`, `verify_table` and `count_exceptions`. The script verifies the axiom reports against `propext`, `Classical.choice` and `Quot.sound`. The conjecture placeholder in the statement file is never used as a proof. With `--replay` the script also rechecks the compiled proof modules using Lean's `leanchecker`. Allow time for the final upstream file, which is the longest part of the check.

## 2. Reproduce the second argument

Start at the repository root. The Python tools use the standard library. Run them with assertions enabled. The C++ check needs a C++20 compiler with GMP and its C++ bindings. In these examples the optional thread count is four.

```sh
pg=research/polygonalsum
dir=$pg/sharp
work=$(mktemp -d)
python3 -B "$pg/table.py"
g++ -std=c++20 -O3 -pthread "$dir/crosscheck.cpp" -lgmpxx -lgmp -o "$work/crosscheck"
python3 -B "$dir/audit.py" --cpp "$work/crosscheck"
python3 -B "$dir/large.py" --save "$work/triples.tsv"
cmp "$work/triples.tsv" "$dir/triples.tsv"
python3 -B "$dir/large_audit.py" "$dir/triples.tsv"
python3 -B "$dir/finite.py" --jobs 4 --save "$work/witnesses.tsv"
"$work/crosscheck" "$work/witnesses.tsv" 4
python3 -B "$pg/verify.py" --replay --witnesses "$work/witnesses.tsv"
```

The last command uses the Lean setup from section 1. A clean run passed all 465 axiom checks, including the 244 blocks of representations. It does not use the final upstream proof. It first verifies the results in the parent directory. [lean_witnesses.py](lean_witnesses.py) then turns the six integer fields of each witness into a Lean tuple. The kernel checks the implications of [Product.lean](../Product.lean) in 244 blocks, each with at most 256 entries.

### Reference outputs

* [table.py](../table.py) reconstructs the 13 rows and 206 gap certificates. [audit.py](audit.py) verifies the same list using literal divisor subset sums. It also tries every input from 2672 through 391426 against the finite filters, getting the same 34 candidates as both interval programs. The C++ check must reject nine corrupted tables.
* [finite.py](finite.py) produces 62,247 strictly increasing candidates in 795 groups. The columns are $n,a,b,c,r,k$ with $n=2^a3^bcr+P(k)$. The largest multiplier $c$ is 59. [crosscheck.cpp](crosscheck.cpp) recomputes the entire list using a meet-in-the-middle search. It reads the table in order, verifies the candidate value and the witness inequalities, and rejects missing or extra data. Use a dash in place of the table to print only the independently generated candidates.
* [large.py](large.py) gives 15,189 dyadic records, 11 ternary records and 64 coefficient triples. The fourth column of [triples.tsv](triples.tsv) is a splitting prime. [large_audit.py](large_audit.py) uses half-open intervals, rational capacities, reverse traversal and the opposite order of CRT lifting. [Eliminate.lean](../Eliminate.lean) checks the divisibilities and proves the implication for all 64 records.

| SHA-256 input | Digest |
|---|---|
| Sorted candidates as decimal integers, one per line with a final LF | `15114daa93ade48552e569c8a90834a4e622a48ca737a7a8a39c37030c49a0db` |
| Generated six-column table, tabs and LF | `9c8a19bae9d5503c1c739e5add08746139430a1c8460832c4d352dce02b9e4e8` |
| Four-column table of triples and splitting primes | `d14070dad991c65187ae080654d5d505e99fa5205aaf5b593886175a1de05661` |

The 40 MB witness table is generated on demand. The checksums identify a particular run. Correctness of each witness follows from the inequalities and equality checked by Lean.

For a second C++ build with runtime checks use the following commands with the same table.

```sh
g++ -std=c++20 -O2 -pthread -D_GLIBCXX_ASSERTIONS -fsanitize=undefined \
  -fno-sanitize-recover=all "$dir/crosscheck.cpp" -lgmpxx -lgmp -o "$work/checked"
"$work/checked" "$work/witnesses.tsv" 4
```
