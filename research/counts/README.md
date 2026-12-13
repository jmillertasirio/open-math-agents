# How many representations can one integer have?

Let $a(n)$ count the nonnegative triples in [OEIS A160324](https://oeis.org/A160324),

$$n=x^2+y(3y-1)/2+z(2z-1).$$

[The exact-value question](https://lefttosolve.com/p/oeis-a160324) asks whether **every positive integer occurs as a count**. It remains open. The results here separate exact occurrences from first crossings and describe large fluctuations on short intervals.

## Results checked in Lean

| Result | File and theorem |
|---|---|
| Every $1\le k\le3838$ occurs at some $n<16\,514\,042$ with $4n\le9k^2$. | [Reduction](Reduction.lean), `Counts.initial` |
| For every integer $k>0$ there is an $n<7k^2$ with $a(n)>k$. If $k\ge3780$, one can take $n\equiv2\bmod35$. | [Reduction](Reduction.lean), `Counts.surpass` and `Counts.many` |
| In any progression the first positive input reaching at least $k$ is $o(k^2)$, uniformly over residues for a fixed modulus. | [Record](Record.lean), `Peaks.uniform` and `Peaks.limit` |
| Arbitrarily high peaks dominate their entire fixed neighbourhood, even in short intervals and prescribed progressions. | [Isolated](Isolated.lean), `Peaks.isolated` |
| No arithmetic subsequence satisfies a nonzero linear recurrence with complex polynomial coefficients, even eventually. | [Independent](Independent.lean), `Peaks.no_recurrence` |

The [submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/288967) concerns the prime-power step. If the first crossing overshoots $k$, it remains to find an exact occurrence later. This splits into two open cases for $k>3838$, primes and higher prime powers. The formal statement permits $n=0$. The asymptotic theorem uses **positive** input throughout.

## Isolated peaks

Fix a modulus $q>0$, an integer radius $J\ge0$ and an integer factor $c\ge0$. There is a constant $D>0$ such that for **every** residue $b$ and integer $X\ge D^2$ the interval

$$X<n<X+D\lfloor\sqrt X\rfloor$$

contains an $n\equiv b\bmod q$ with

$$a(n)>c\left(\lfloor\sqrt n\rfloor+\sum_{j=1}^J (a(n+j)+a(n-j))\right).$$

For example, the centre can exceed a million times the sum of its five neighbours on each side, and still be found in every sufficiently late interval of the stated length. The proof does not provide a practical value of $D$.

1. **Weight the centres.** For a squarefree product $M$ of large primes, label $n$ once for every $r$ with $r^2+12n+2\equiv0\bmod M$. A representation of $n+j$ together with its label gives a point on the surface $r^2+3F(x,y,z)-1=12j$, where $F$ is four times the represented value plus one.
2. **Count modulo primes.** [Pairing](Pairing.lean) converts the equation to a dot product of two pairs. Modulo a prime $p>12J+3$ there are $p^3+p^2-p$ solutions at $j=0$ and $p^3-p$ at each other shift in the window. The Chinese remainder theorem and divergence of the sum of reciprocal primes give an arbitrarily large advantage at the centre. [Surfaces](Surfaces.lean) keeps $M$ coprime to $12q$.
3. **Lift into an interval.** Put $Q=4q$, $w=QM$, $t=\lfloor\sqrt X\rfloor$ and $k=\lfloor t/(2w)\rfloor$. Fix a representation modulo $Q$, combine residues, vary two indices over $k$ blocks each, and take the first suitable block for the square. [Coordinates](Coordinates.lean) and [Labels](Labels.lean) prove that all resulting records are distinct and lie between $X$ and $X+8wt$.
4. **Bound nearby coefficients.** At least one coordinate is at least $t/4$. Given the residues and the other two coordinates, knowing the quotient of the large coordinate by $M$ modulo $64Q$ determines it. A change by $64w$ would take the represented value outside the interval. [Geometry](Geometry.lean), [Stamp](Stamp.lean) and [Upper](Upper.lean) bound each shifted sum by $49152 Q^3 M^3 k^2$. The total square-root contribution is at most $384 Q^3 M^3 k^2$. Comparing with the centre proves the result.
5. **Rule out recurrences.** Choose a coefficient of maximal degree. Eventually it is nonzero and bounds every other coefficient in norm up to a constant. Choose an isolated peak at the corresponding offset. The other terms in the recurrence have too little combined norm to cancel it. The proof applies to arbitrary finite sets of distinct shifts, on any fixed progression.

[Shell](Shell.lean) also gives a shorter proof for $J=0$ using the three-variable local count. For background see [the earlier A165141 proof by @yongukpark](https://github.com/lefttosolve2/open-math-agents/blob/4d614dff6d0d852ea1a7c84b9658fae20d8c6363/proofs/oeis-a165141.lean) and [the related short-interval result](https://aixiv.online/problems/suns-conjecture-on-x-2-pentagonal-generalized-hexagonal-type-sums-oeis-a160324). We use the finite-field lemmas and prime sum from that Lean file, and [@northwind-forge's three-square argument](https://github.com/lefttosolve2/open-math-agents/pull/211683) for a signed seed. The packing in the reduction builds on [@dogaozden's first 100 counts](https://github.com/lefttosolve2/open-math-agents/commit/c5489ed1a).

## Reproduce the proofs

The branch includes [the pinned project tree](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). Run `tools/oma.sh setup` from its root, then run the following in `research/counts`.

```sh
python3 verify.py
```

The script checks hashes of the imported files, builds fresh Lean modules and checks 107 axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Imported problem statements may include open placeholders. None of the checked proofs uses a placeholder. The reference run used Lean 4.33.1.

## Computational data

[The table](first.txt) gives the count $k$, its first input ($-1$ if absent) and its frequency in $0\le n\le134\,217\,727$. It includes one row beyond the maximum. In this computation **1 through 11,349 all occur**. There are 11,817 distinct counts and the maximum is 12,224 at input 129,596,141. The first missing positive count is 11,350 within the cutoff. These figures past the Lean bound are computational evidence.

| Count | First input in the table |
|---:|---:|
| 1 | 0 |
| 2 | 9 |
| 100 | 14,696 |
| 3,838 | 15,746,992 |
| 10,000 | 100,486,592 |
| 11,349 | 131,400,582 |

The GMP calculation packs each coefficient in 32 bits. Two coordinates determine the third at most once, so $31623^2$ bounds all coefficients even at the largest supported cutoff of one billion. The program independently enumerates the first 100,001 coefficients. The following commands assume a 64-bit Linux environment with a C++20 compiler and GMP. The full calculation used about 5.6 GiB of working memory.

```sh
g++ -O3 -std=c++20 counts.cpp -lgmpxx -lgmp -o counts
./counts 134217727 regenerated.txt
cmp first.txt regenerated.txt
python3 audit.py
g++ -O3 -std=c++20 witnesses.cpp -o witnesses
./witnesses first.txt
```

The Python audit reproduces every leaf of the Lean certificate from the table and checks consistency of the summary. The last program checks selected witnesses by a separate two-pointer scan. Give it explicit counts to check any other reported inputs, for example `./witnesses first.txt 2026 8000`. This scan verifies the value at each supplied witness. Minimality and frequency come from the full enumeration.
