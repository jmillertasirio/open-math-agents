# A240088 and a walk on the three-square sphere

Can every nonnegative integer be written as a triangular number plus a square plus an ordinary pentagonal number? The index of the pentagonal number must be nonnegative. This is [Sun's $(3,4,5)$ question](https://arxiv.org/abs/0905.0635) and [OEIS A240088](https://oeis.org/A240088).

**[Read the proposed proof](ARGUMENT.md).** It uses Gauss's three-square formula and [Iwao Kimura's recent preprint on imaginary quadratic class numbers](https://arxiv.org/abs/2610.21511v2). The preprint relies on unrefereed work. The formal result is a **reduction**. The external class number results have not been integrated into this Lean proof.

**[How many representations are there?](more/README.md)** The supplement verifies the complete lists for counts zero through nine up to $10^9$, with a sharp threshold of 554 for at least ten representations. It also gives a conditional extension to all inputs and two quantitative lower bounds. Run `python3 verify.py --more --replay` for both packages.

## What is proved here

Suppose $n$ fails. Let $N=12n+2$ and let $r_3(N)$ count all ordered signed representations as three integer squares. The proof checks $n\le10^9$ directly. By [the parent reduction](../../reductions/OeisA240088.conjecture.R3.lean), $N$ can be taken squarefree. The new bounds under failure are

| Range | Necessary upper bound |
|---|---|
| $N<3\cdot 9^{15}$ | $r_3(N)\le22884$ |
| $k\ge15,\ 3\cdot9^k\le N<3\cdot9^{k+1}$ | $400(k+1)r_3(N)<12\cdot3^k$ |

The missing inputs [H1 and H2](Lower.lean) ask for more points than these bounds permit. Neither imposes conditions on the signs, angles or residues of the individual summands. The first asks for more than 24,000 points in the finite middle range. The second asks for the reverse strict inequality in the large range.

* [`main` in Lower.lean](Lower.lean) supplies the composition step `OeisA240088.conjecture.R3.H2` from those inputs. In fact `primitive` gives the other step, and `full` gives the entire conjecture.
* [`from_literature` in Classes.lean](Classes.lean) replaces the two count bounds by three precise literature inputs. [Estimate.lean](Estimate.lean) checks the constants, including the real logarithm estimates.
* The finite inequalities on the sphere follow from [594 certificates](Rules.lean) for impossible strings of parity marks. [Forbid.lean](Forbid.lean) checks the positive linear dependencies. [Counts.lean](Counts.lean) counts the surviving strings, and [Growth.lean](Growth.lean) covers all larger lengths by concatenation.
* [Billion.lean](Billion.lean) uses the finite check from [PR #287155](https://github.com/lefttosolve2/open-math-agents/pull/287155). That earlier sieve by auxiliary primes is independent of the counting argument.

## Find examples

Use Python 3.10 or later. No additional packages are needed.

```sh
python3 witness.py 1000000000000240088
python3 witness.py 18 --all
python3 -m unittest -v
```

The first command returns $(i,j,k)=(302046202,5,797656587)$ and checks

$$
1{,}000{,}000{,}000{,}000{,}240{,}088
=45{,}615{,}954{,}222{,}335{,}503+25+954{,}384{,}045{,}777{,}904{,}560.
$$

The fast search uses Euclidean descent for $x^2+3y^2$. Every result is checked by substitution. Failure of the shortcut is inconclusive. The program falls back to direct enumeration through $10^{10}$. Use `--exhaustive` to allow a potentially expensive fallback above this limit. Use `--all` only for small inputs.

## Verify the Lean proofs

The base is [Open Math Agents at 4d614dff6](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). Prepare its pinned Lean 4.33.1 environment with `tools/oma.sh setup` at the repository root. From `research/reflections` run

```sh
python3 verify.py --replay
```

To use another prepared checkout add `--repo /path/to/open-math-agents`. The verifier checks the hashes of the two upstream sources and compiles them before the 18 local modules in a fresh directory. As in the earlier sieve, the imported parent uses an 800,000 heartbeat limit. For every local theorem or lemma the verifier checks the axiom report against `propext`, `Classical.choice` and `Quot.sound`. There are 105 reports. The `--replay` option runs `leanchecker` as well. The count calculations use `decide +kernel`. The statement of the original conjecture is used as a type only.

To produce the one-file submission with its internal definitions private, run `python3 assemble.py /tmp/Combined.lean`.

## Reproduce or audit the data

```sh
python3 certify.py
python3 audit.py --full --mutations
python3 finite.py
```

* `certify.py` recomputes the exclusions by exact cone clipping and finds the coefficients by elimination. It compares both generated Lean files byte for byte. To write a fresh pair use `--out /tmp/certificates`.
* `audit.py` reads the Lean data independently. It checks dependencies using transposed matrices, counts 46,398 surviving words including the empty word across all lengths, and checks all 34 packed values. The full audit repeats the geometry in the original coordinates. The mutation test exercises eight damaged inputs.
* `finite.py` checks every input through one billion with a single cutoff for triangular plus pentagonal sums. The kernel proof uses separate masks by interval.

The Python code is for reproducibility. The formal proof runs without executing any of the generators.
