# How often must a counting sequence add several numbers at once?

Clark Kimberling's [Method B](https://oeis.org/A055168) starts with a number and appends a segment at each step. A segment lists every number seen so far in order of first occurrence. Each number is followed by its frequency before that segment. The five cases [A055171](https://oeis.org/A055171), [A055174](https://oeis.org/A055174), [A055177](https://oeis.org/A055177), [A055180](https://oeis.org/A055180) and [A055183](https://oeis.org/A055183) start at 1 through 5 respectively.

Let $N(t)$ be the number of distinct entries after $t$ segments. **For every positive starting number, infinitely many stages add at least two distinct new entries.** We give a finite bound for the wait and an explicit rate at which $N(t)-t$ tends to infinity. The OEIS question for each of the five starts asks whether every positive integer occurs. That remains open. Even a large value of $N(t)$ leaves room for gaps.

## Bounds

For any of the five starts and any $a\ge 8$, some step $i\to i+1$ satisfies

$$
a\le i\le a+2320\,(N(a)+1)^4,\qquad N(i+1)\ge N(i)+2.
$$

For every integer $k\ge0$, we also have

$$
16t\ge 464^{4^k}\quad\Longrightarrow\quad N(t)\ge t+12+k.
$$

The bounds favor simple constants over tight estimates. They apply directly to the five Lean stage functions in [Results.lean](Results.lean). The proof for an arbitrary positive start $p$ gives

$$
16t\ge (16(\max(8,p)+3))^{4^k}\quad\Longrightarrow\quad N(t)\ge t+2+k.
$$

See [Singleton.lean](Singleton.lean) and the more flexible [Scale.lean](Scale.lean) for bounds that use any verified initial excess.

## The proof

[Proof.md](Proof.md) gives the argument. One part compares how soon a number is reported with how many distinct numbers there can be by the end of a finite interval. Counting reports in both directions bounds the time spent with a unique most frequent number. In the other part a tie persists, forcing the maximum frequency to rise by one at each step except for a bounded tail. A nonnegative integer sum decreases by an exact amount on that stretch.

[Seeds.lean](Seeds.lean) checks two instructive examples outside the singleton hypothesis.

* Several early [A055183 discussion notes](https://lefttosolve.com/p/oeis-a055183) said that the list `[10,10,11,11,12,12]` never produces a 1. At stage 10 there is no 1. At stage 11 there is exactly one. When the common frequency first reaches 10, that value is already present.
* The initial list `[1,1,1,1,2]` does omit infinitely many positive integers. At every stage $t$ its entries are precisely 1 and the even numbers from 2 through $2t+2$. Its largest frequency equals $2N(t)$, just outside the strict inequality in the waiting-time theorem.

## Verification

With the project environment from `tools/oma.sh setup`, Python 3.10 or newer and Lean 4.33.1, run from this directory

```sh
python3 audit.py
python3 verify.py --replay
```

When using a separate checkout, give the second command `--repo /path/to/open-math-agents`. It checks the SHA-256 of each original statement, compiles the local sources in a temporary directory and checks the axiom report for every theorem. The flag adds a replay with Lean's checker. No proof here uses an assumed statement from the project. Only the usual Lean axioms of propositional extensionality, choice and quotient soundness are allowed.

The independent Python audit regenerates the first 10,000 terms of each sequence. It compares hashes of canonical two-column files with [b055171](https://oeis.org/A055171/b055171.txt), [b055174](https://oeis.org/A055174/b055174.txt), [b055177](https://oeis.org/A055177/b055177.txt), [b055180](https://oeis.org/A055180/b055180.txt) and [b055183](https://oeis.org/A055183/b055183.txt). It also exercises the two examples and the exact descent identity. For A055174 the displayed segment ending in `2,4,1,3,2,5` includes the first pair of the next segment. The sequence of terms agrees with the segment rule.

## Credit and scope

The statement files are by @jsnider3. The duplicate-removal argument in [Fold.lean](Fold.lean) follows the loop invariant in [the existing A055171 reduction](../../reductions/oeis-a055171.R1.lean). In the [A055174 working notes](https://lefttosolve.com/p/oeis-a055174), @Qianfanshuihe previously proved qualitative divergence of the surplus for start 2, using persistent leaders, a weighted deficit argument and a comparison of young and old rows. @jaykobdetar gave the even-only example. The exact finite comparison, the quartic time bound and the uniform extension to every positive singleton are the focus here.

This is a research supplement, separate from the project's queue of proofs and reductions.
