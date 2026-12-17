# Practical numbers plus ordinary pentagonal numbers

**There are exactly 13 positive exceptions. The largest is 2671.** The [combined Lean proof](sharp/README.md) uses the original [A373421](https://oeis.org/A373421) definitions and upstream proofs, including the last step by [@damred in PR #304418](https://github.com/lefttosolve2/open-math-agents/pull/304418). A new [table proof](Table.lean) verifies the full list through 2671. [Complete.lean](sharp/Complete.lean) combines the two results.

```text
10 15 22 27 103 114 186 244 494 619 1154 1854 2671
```

We use $P(k)=k(3k-1)/2$ for $k=0,1,2,\ldots$. A practical number is a positive integer whose distinct divisors can realize every sum from 1 through that integer.

**A second approach.** The [finiteness proof](Proof.md) settles the pentagonal case of [Somu and Tran, Conjecture 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). Its [explicit version](Explicit.md) covers every $n\ge10^{10636}$. A [computer-assisted argument](sharp/Proof.md) reaches the sharp maximum using two endpoint powers. Lean checks the individual representations and the elimination of the 64 large-input triples. Completeness of the enumerations in this second approach relies on the external programs.

**Every admissible index class.** For each positive $c$, above an [explicit threshold](AllClasses.md), $P(r)\equiv n\pmod c$ is necessary and sufficient for a representation $n=p+P(k)$ with $p$ practical, $c\mid p$ and $k\equiv r\pmod{2c}$. We can even require $324c\mid p$. This includes even $c$. For odd $c$, [a smaller threshold](Uniform.md) works when prescribing only $k\bmod c$.

## What is proved

| Result | Lean declaration |
|---|---|
| Exact maximum, complete list and count with the upstream steps | [`verify_maximum`](sharp/Maximum.lean), [`verify_table` and `count_exceptions`](sharp/Complete.lean) |
| Exact list through 2671 independently of the upper bound | [`PentagonalTable.exact_table`](Table.lean) |
| Every index class modulo $2c$ for arbitrary $c>0$ | [`PentagonalTail.Factor.all_residues`](AllClasses.lean), [`quantitative` and `exact_criterion`](Effective.lean) |
| All sufficiently large inputs have a representation | [`PentagonalTail.eventual`](Eventual.lean) |
| Every $n\ge10^{10636}$ has a representation | [`PentagonalTail.decimal`](Explicit.lean) |
| Every prescribed class for odd $c$ above the explicit bound | [`PentagonalTail.Factor.uniform`](Uniform.lean) |
| Exact congruence criterion for a practical multiple of $c$ | [`PentagonalTail.Factor.criterion`](Uniform.lean) |
| At most one root class can fail when $K\ge2^{202}c^2$ | [`PentagonalTail.Factor.two_roots`](Split.lean) |
| The set of positive exceptions is finite | [`PentagonalTail.finite`](Eventual.lean) |
| Every $2672\le n<2{,}520{,}000$ has a representation | [`PentagonalSeven.small`](Seven.lean) |
| Every $n>2671$ congruent to 0, 1 or 5 modulo 7 has a representation | [`PentagonalSeven.all`](Seven.lean) |

The modulo seven proof and the eventual representation proof are independent. The modulo seven result was submitted as [PR #301428](https://github.com/lefttosolve2/open-math-agents/pull/301428) and passed the [project check](https://github.com/lefttosolve2/open-math-agents/actions/runs/49739218758/job/153223626284). The proof of finiteness is a separate contribution on this research branch.

The key observation in the finiteness proof is that remainders for **99 consecutive powers of three**, each paired with a suitable power of two, are strongly constrained by failure of a representation. A calculation with integer masks shows that the 13 middle remainders have to agree. Joining these intervals forces a representation by a new modulus close to one of the common remainders.

## Verification

For the combined maximum, full list, external enumerations and optional replay of 62,247 individual representations, see [the complete verification instructions](sharp/README.md). The checks below cover the separate results of this branch, including the every-modulus theorem.

From the root of a checkout of this branch with Lean and Python 3.10 or later available, run the first command once to set up the upstream project.

```sh
tools/oma.sh setup
python3 -B research/polygonalsum/verify.py --replay
python3 -B research/polygonalsum/table.py
python3 -B research/polygonalsum/residues.py
python3 -B research/polygonalsum/terminal.py
python3 -B research/polygonalsum/audit.py
```

[verify.py](verify.py) checks the hashes of the upstream sources and recompiles everything in a fresh directory. The local results use the exact [statement definitions](../../statements/oeis-a373421.lean). The upstream file has a placeholder for the conjecture. No proof here depends on that placeholder. The script checks the axiom reports of the parent reduction and each local theorem against `propext`, `Classical.choice` and `Quot.sound`. With `--replay`, it also runs Lean’s `leanchecker`. The default run checks 221 axiom reports on Lean 4.33.1.

[residues.py](residues.py) repeats the calculation for the 99 periods using exact closed intervals in place of the rounded masks. [terminal.py](terminal.py) checks the 64 disjointness tests and both power comparisons used in the explicit version. [audit.py](audit.py) checks the finite range, the ten windows and their three chains for the modulo seven proof. It can also print a representation for a large input in any of the three classes.

```sh
python3 -B research/polygonalsum/audit.py 6086724572676090
```

This gives $6{,}086{,}724{,}572{,}676{,}090=5{,}005{,}187{,}785{,}687{,}040+P(26{,}851{,}900)$. These Python checks use the standard library. The Lean sources contain their own data for the proofs above.

## Sources

Sai Teja Somu and Duc Van Khanh Tran posed the eventual representation problem in [*On Sums of Practical Numbers and Polygonal Numbers*, JIS 27 (2024), §5](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The [Lean statement by @niclorusso](https://github.com/lefttosolve2/open-math-agents/blob/4d614dff6d0d852ea1a7c84b9658fae20d8c6363/statements/oeis-a373421.lean) follows the sharper OEIS question. The [reduction by @William7743](https://github.com/lefttosolve2/open-math-agents/pull/146985) supplies the practical multiplication, congruence and density lemmas and credits earlier work by @timzbinden08-afk and @jh005479-sudo. The modulo seven proof adapts the paired lifts of [@xor2k’s proof modulo five](https://github.com/lefttosolve2/open-math-agents/blob/0814917f89bb9ac22acf2642d2516e2547308459/proofs/oeis-a373421.R1.H2.R1.H2.R1.H1.lean).

Prepared with Codex for @jmillertasirio under the repository’s [Apache 2.0 license](../../LICENSE).
