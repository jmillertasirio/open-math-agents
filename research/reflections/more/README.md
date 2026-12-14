# How often does a triangular number plus a square plus a pentagonal number occur?

Let $a(n)$ count triples of **nonnegative** indices $(i,j,k)$ with

$$
n=\frac{i(i+1)}2+j^2+\frac{k(3k-1)}2.
$$

[OEIS A240088](https://oeis.org/A240088) gives lists for the first few values of the count. [Rows.lean](Rows.lean) records the sets obtained by enumerating the equation directly.

**Unconditional result.** For $0\le n\le10^9$, the complete lists with $a(n)\le9$ contain 112 integers. In particular $a(553)=7$ and $a(n)\ge10$ for $554\le n\le10^9$. See `classified_finite`, `last` and `first_above` in [Final.lean](Final.lean).

| Count | Number of inputs | Last input |
|---:|---:|---:|
| 0 | 0 | — |
| 1 | 1 | 0 |
| 2 | 2 | 18 |
| 3 | 10 | 168 |
| 4 | 12 | 78 |
| 5 | 13 | 243 |
| 6 | 10 | 130 |
| 7 | 23 | 553 |
| 8 | 25 | 455 |
| 9 | 16 | 515 |

**Conditional result.** Under the three class number inputs below, the same lists are complete with no upper limit on $n$. With $D=48n+8$ and natural logarithms we also get

$$
a(n)>\frac{\sqrt D}{45(\log D)^2}\quad(n>10^9),
\qquad
a(n)>\frac{119\sqrt D}{2400(\log D)^2}\quad(D\ge12\cdot9^{15}).
$$

See `classified`, `at_least_ten`, `rate` and `rate_large` in [Final.lean](Final.lean). The assumptions appear in their types. These results extend the [reflection argument](../ARGUMENT.md) behind [PR #293676](https://github.com/lefttosolve2/open-math-agents/pull/293676). The submission concerns only positivity. This supplement is separate.

## Counting representations with the walk

Use $N=12n+2$ and $D=4N$. Let $r_3(N)$ count ordered signed integer triples of squared norm $N$. The definitions of the walk $F$, reversal $J$, cyclic permutation $R$, mark $e$ and cones are in [Sections 1–2 of the earlier argument](../ARGUMENT.md). In particular a normalized point $t=(x,y,z)$ has residues $(1,-1,0)$ modulo three. Each such point accounts for at most twelve original triples.

Rotate $t$ to $(a,b,c)=R^{-e(t)}t$. Then $a,b$ are odd, $c$ is even, $a-c\equiv 1\bmod 3$ and the sum is a multiple of six. Call $t$ outgoing if $a\le c$ or $c\le b$. In the second case, if the first inequality fails, replace $(a,b,c)$ by $(-b,-a,-c)$. This keeps the congruences and achieves $a\le c$.

Set

$$
X=c-a,\qquad Y=(a+c-2b)/3,\qquad Z=(a+b+c)/6.
$$

We have $X\equiv5\bmod 6$, $Y$ odd and $X^2+3Y^2+24Z^2=24n+4$. The triple $((|Y|-1)/2,|Z|,(X+1)/6)$ contributes to $a(n)$. **At most four outgoing points give the same triple.** Indeed $X$ and the magnitudes of $Y,Z$ are fixed. Since $c=2Z+(X+Y)/2$ is even, $X+Y\equiv0\bmod4$ determines the sign of $Y$. The sign of $Z$ and the decision to replace the frame give at most four possibilities. The transformation is invertible and there is just one cyclic rotation restoring the prescribed residues. See [Project.lean](Project.lean) and [Fiber.lean](Fiber.lean).

In aligned coordinates $JFt$ is obtained from $t$ by subtracting the same quantity from all three entries. This preserves the outgoing condition. If neither $t$ nor $Ft$ is outgoing, the two comparisons for $Ft$ and $JFt$ put $Ft$ in its cone. In particular, a walk with no outgoing point in positions $0,\ldots,L$ has an admissible word of length $L$ starting at position 1. See [Arrows.lean](Arrows.lean).

Take $L=2s+1$ with $N<3\cdot 9^{s+1}$. As before the word determines its initial point, using the cone at its midpoint. Since the walk is injective, the positions $1,\ldots,L$ determine position 0 as well. If $A_L$ bounds the number of admissible words, at most $A_L$ starting points have no outgoing point among positions $0,\ldots,L$. For each position at most $4a(n)$ starting points are outgoing there. Summing gives the **unconditional inequality**

$$
r_3(N)\ \le\ 12\big(A_{2s+1}+8(s+1)a(n)\big).
$$

This is `all_triples` in [Total.lean](Total.lean). The argument applies to any finite collection of triples on the sphere. In particular squarefreeness is unnecessary.

## Three explicit external inputs

[Conduct.lean](Conduct.lean) lists the hypotheses. With $N=N_0 f^2$ and $N_0$ squarefree, $N_0\equiv2\bmod4$ and $f$ is odd. Put $D_0=4N_0$. Write $H(D)$ for the Hurwitz class number. Here all weights are one, since the fundamental discriminant $-D_0$ is at most $-8$. [Classes.lean](../Classes.lean) counts all reduced positive forms including imprimitive forms.

1. `SphereFormula` is Gauss's formula $r_3(N)=12H(D)$ in this residue class. See [Mortenson, Theorem 1.4](https://arxiv.org/pdf/1702.01627#page=3).
2. `ConductorFormula` expresses $H(D)$ as $H(D_0)$ times a product. For $p^e\parallel f$ the factor is
   $$p^e+\big(1-\chi_{-D_0}(p)\big)\sum_{j=0}^{e-1}p^j.$$
   This is the prime-power expansion of the divisor sum on [page 1 of Williams](https://arxiv.org/pdf/1711.10519#page=1). Each factor is at least $p^e$.
3. `Fundamental` is the lower bound $h(-D_0)>\sqrt{D_0}/(5\log D_0)$ from [Jaswal, Theorem 1.3](https://manvirjaswal.github.io/papers/class-number-3000/), restricted to this family. That theorem assumes (H), which excludes real zeros in $(7/8,1)$ for every real primitive Dirichlet character. The [OpenAI formalization overview](https://github.com/openai/math/blob/main/lean/docs/003.md) reports a stronger half-plane result. This is recent unrefereed work. I have not independently checked that formalization or Jaswal's derivation, and this package does not import either proof.

As $H(D_0)=h(-D_0)$, the three inputs give

$$
r_3(N)/12=H(D)\ge f h(-D_0)>\frac{\sqrt{D}}{5\log D}.
$$

The numerical conclusions actually need only a finite set of $12h$ points with $5h\log D>\sqrt D$. See `Input` in [Rates.lean](Rates.lean).

## Comparing the bounds

For $n>10^9$ we have $D>48\cdot 10^9$. Choose $s\ge10$ with $3\cdot9^s\le N<3\cdot9^{s+1}$.

* For $s=10$, $A_{21}=911$ is valid. If $a(n)\le9$, the upper bound divided by twelve is at most $911+72\cdot11=1703$. But $\sqrt D/(5\log D)>1752$, using $219000^2<48\cdot10^9$ and $\log 219000<12.5$.
* For $s\ge11$, [Prism.lean](Prism.lean) supplies bounds satisfying $6(s+1)(A_{2s+1}+72(s+1))<3^s$. Check $11\le s\le15$ by the table of word counts. Increasing $s$ by five costs at most $A_{10}=159$ and $159(s+6)\le243(s+1)$. But $6(s+1)H(D)>3^s$ by the lower bound and $D\ge12\cdot9^s$, again excluding $a(n)\le9$.

For the growth bounds, $2(s+1)<\log D$. Take $R=9$ for $s\ge10$ or $R=600$ for $s\ge15$. The same word counts give $R A_{2s+1}\log D\le\sqrt D$. For $s=10$ use the preceding comparison at 219000. For $s\ge11$ one uses $3\cdot3^s\log D\le 2(s+1)\sqrt D$ from [Effective.lean](Effective.lean). When $s\ge15$, use $400(s+1)A_{2s+1}<3^s$. Combining with the sphere inequality gives

$$
(R-5)\sqrt D < 20R(\log D)^2 a(n),
$$

which gives both displayed estimates.

## The finite certificate

* For $0\le n\le960$, [Small.lean](Small.lean) multiplies three generating polynomials evaluated at 65536. The entire box of indices has $44\cdot31\cdot26=35464$ elements, so the digit at position $n$ is the exact count with no carries.
* From $31^2=961$ onwards [Ten.lean](Ten.lean) uses a mask of triangular plus pentagonal sums and a counter at each offset above a square. Shifting the masks by $2j+1$ changes the origin from $j^2$ to $(j+1)^2$. The counter adds at most one per square index. A fifth mask records that ten has been reached. [Reps.lean](Reps.lean) proves that ten different square indices give at least ten triples. Lean checks all 88 intervals by kernel reduction. [Abundant.lean](Abundant.lean) joins the intervals.

## Reproduce

Use the [prepared upstream environment](../README.md). From `research/reflections` run

```sh
python3 verify.py --more --replay
python3 more/panels.py --sanitize
python3 more/check_rows.py
```

Add `--repo /path/to/open-math-agents` to the first command for another prepared checkout. It builds the original 18 modules, then 25 new ones. It checks 105 plus 182 axiom reports and replays the local modules. Some intervals use about 9 GiB of private memory in addition to mapped library files. Allow substantial time for the full run.

The second command needs a C++20 compiler with undefined-behavior checks. It reproduces the 11 generated modules byte for byte. The last command independently enumerates the small triples and checks the entire remaining range with one fixed cutoff of 6,200,000. It uses ten masks for the thresholds one through ten, updating in descending order. Neither external program is needed by the Lean proof.
