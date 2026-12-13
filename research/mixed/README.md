# Two sharp tests for sums of three polygonal numbers

Write $P_s(x)=(s-2)x(x-1)/2+x$ for $x\ge0$, and use $G_s(z)$ for the
same polynomial with $z$ allowed to be negative. Consider

$$n = G_m(z)+P_j(x)+P_k(y),\qquad z\in\mathbb Z,\quad x,y\in\mathbb N,\quad 3\le j\le k.$$

There is **no upper bound on the number of sides** $j,k$. For each $m$,
ask which pairs represent every integer in $[0,N]$. The following answer
holds for **every** $N\le10^9$. Bounds include both endpoints.

| $m$ | The candidate set is exact precisely when | Size | Last excluded pair | First missing value |
|---|---|---:|---|---:|
| 7 | $1722\le N$ | 52 | $(3,46)$ | 1,722 |
| 5 | $923\le N$ | 67 | $(3,39)$ | 923 |

Thus passing the small test implies coverage through one billion.
Reducing either cutoff by one breaks the implication. In [All.lean](All.lean)
see `Mixed.Cut7.plateau` and `Mixed.Cut5.plateau` for the equivalences,
`gap` for the implications, and `full` for the explicit candidate lists.

## Relation to A255916

These cases use the definitions of [A255916](https://oeis.org/A255916)
in the [Lean statements](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/255916.lean).
The sets in the two formal conjectures contain 44 and 66 pairs. The
finite candidate sets are their disjoint unions with the following extras.

* For $m=7$, add $(3,k)$ with $k\in\{34,35,36,37,38,40,43\}$ and $(4,38)$.
* For $m=5$, add $(3,57)$.

The Lean results leave the behavior beyond $10^9$ open. In particular,
each of the nine extras would need a missing value above $10^9$ for the
corresponding classification in the formal conjectures to hold.
An independent C++ calculation also covers all nine through $10^{10}$.
Only the $10^9$ bound is certified here in Lean.

## How the proof works

1. [Cut7.lean](Cut7.lean) and [Cut5.lean](Cut5.lean) prove necessity.
   They adapt the clipping arguments and negative witness tables from
   [the heptagonal reduction](../../reductions/OeisA255916.conjecture_2.R1.lean)
   and [the pentagonal reduction](../../reductions/OeisA255916.conjecture_3.R1.lean)
   at `4d614dff6` under the repository's Apache 2.0 license.
   All negative witnesses are bounded, so a short interval suffices.
   The two sharpness proofs also supply every value below the last gap.
2. [ABand.lean](ABand.lean) proves the coverage test. Each set bit of
   a finite mask $A$ witnesses a sum $G_m(z)+P_k(y)$. Truncation can
   discard witnesses. It cannot insert one. Starting at $i=b$, update
   $B_b=A$ by $B_{i+1}=A\mathbin{\mathrm{OR}}(B_i\gg((j-2)i+1))$.
   A set bit at position $r$ of $B_i$ certifies a representation of
   $P_j(i)+r$. All bits below $(j-2)i+1$ being set covers the gap up to
   the next $j$-gonal number.
3. [rows.py](rows.py) turns the 2,289 bands in [plans.tsv](plans.tsv)
   into 119 Lean modules. A row uses the indices $b$ through $h-1$ and
   checks the gaps starting at $\ell$, for the half-open target interval
   $[P_j(\ell),P_j(h))$. The last columns count blocks of 64 signed indices,
   the maximum $k$-gonal index and the mask width. Lean checks each
   instantiation with `decide +kernel`. The aggregate theorem refers directly
   to the statements of the 119 row theorems, so the generator, plans
   and C++ program are outside the trusted proof.

## Reproduce

Use the parent repository at `4d614dff6d0d852ea1a7c84b9658fae20d8c6363`
with this research directory in place. The setup used Lean 4.33.1,
formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and
mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
tools/oma.sh setup
cd research/mixed
python3 verify.py --jobs 3
```

The verifier checks the source hash of the OEIS statement, starts in
a fresh build directory and checks the dependencies of 143 declarations.
It permits only `propext`, `Classical.choice` and `Quot.sound`. Parallel
checks use several GiB per worker. The default is one worker. Add
`--emit /tmp/mixed-rows` to keep the generated row modules for inspection.

The independent [audit.cpp](audit.cpp) uses the polynomials directly.
It clips both side counts at the cutoff plus one, finds the last gaps
and builds bitsets of $G_m(z)+P_j(x)$ before trying $P_k(y)$ word by
word. This orders the summands differently from the Lean proof.

```sh
g++ -std=c++20 -Wall -Wextra -Wpedantic -O3 audit.cpp -o /tmp/mixed-audit
/tmp/mixed-audit --quick   # cutoffs and all 119 pairs through 1,000,000
/tmp/mixed-audit           # cutoffs and all 119 pairs through 1,000,000,000
/tmp/mixed-audit --extras  # nine extra pairs through 10,000,000,000
```

The longer run requires a bitset of about 1.25 GB. A gap, incorrect
count or different last pair causes a nonzero exit status.
