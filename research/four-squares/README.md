# A kernel-checked proof of Sun’s 1–3–4 conjecture

For each nonnegative integer $n$, consider representations

$$
n=x^2+y^2+z^2+w^2,\qquad x+3y+4z=s^2,\qquad x,y,z,w,s\in\mathbb N.
$$

**Theorem.** A representation exists exactly when $n$ is outside the four families

$$16^k\cdot 8,\qquad16^k\cdot 24,\qquad16^k\cdot 40,\qquad16^k\cdot 344 \qquad(k\ge0).$$

[Complete.lean](Complete.lean) proves both the [Left to Solve statement](../../statements/oeis-a335624.lean) in terms of the number of representations ($\mathrm{complete}$) and the displayed formulation ($\mathrm{explicit\_result}$). Both are in namespace `FourWindows`.

## Prior results and scope

The theorem was conjectured by Zhi-Wei Sun in [OEIS A335624](https://oeis.org/A335624). Julio Leandro Sotomayor Pimentel gives a [computer-assisted proof](https://doi.org/10.5281/zenodo.22718412) in a September 2026 preprint. Its abstract gives an analytic threshold of $17\,000\,000\,000$ away from multiples of 16. The quaternion method also has antecedents in [Machiavelo and Tsopanidis](https://arxiv.org/abs/2003.02592) on the 1–3–5 problem.

Here the entire verification, including the finite computation, is done in Lean. The argument uses a norm-26 transformation and reflections with denominator 3. A bound using two different reflection choices reduces the large-number threshold. The proof covers the following two steps of the existing reduction.

| Case | Analytic proof | What the bit masks verify |
|---|---:|---|
| $8\nmid n$ | $n\ge345\,960\,000$ | Every smaller target |
| $n=8m$ for odd $m$ | $m\ge420\,500\,000$ | Every smaller odd $m$ except $1,3,5,43$ |

The second row uses squared norm $2m$ and linear form $2s^2$, then doubles all four coordinates. Its threshold in the original variable is $3\,364\,000\,000$. The existing scaling result and four exclusions finish the proof for all $n$.

## How to check it

Use this branch of the [pinned repository](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). From the repository root run `tools/oma.sh setup` if necessary. Then, in the directory containing this README, run

```sh
python3 audit.py
python3 verify.py
```

[The first program](audit.py) is a short independent arithmetic check. It reconstructs both masks from the actual triples, checks the consecutive intervals, tests the four exceptions by direct search and verifies the table modulo 13. It needs only the Python 3.11 standard library. Its output is not used by Lean.

[The second program](verify.py) verifies the SHA-256 digests of five inputs from the pinned repository. It compiles them and every Lean file here in an empty temporary directory, then checks the axiom reports for 17 declarations, including both final results. It allows only `propext`, `Classical.choice` and `Quot.sound`. The upstream statement includes an unproved assertion. The audit checks that no conclusion depends on it. The original file and proof sources are unchanged. The script distinguishes the two identically named solution theorems by appending H3 or H4 when compiling their temporary copies.

The argument builds on the following contributions.

* [The statement](https://github.com/lefttosolve2/open-math-agents/pull/32359) by @JeremyDevs and [the reduction](../../reductions/oeis-a335624.R1.lean) by @deepqntm.
* [The scaling lemma](../../proofs/oeis-a335624.R1.H3.lean) and [the four exceptions](../../proofs/oeis-a335624.R1.H4.lean) already in the project.
* [Legendre’s three-square theorem](https://github.com/lefttosolve2/open-math-agents/pull/210530) by @northwind-forge. The verifier uses the entire `ThreeSquares` namespace of that file.

## From three squares to four

Here is the main lemma of [Transfer.lean](Transfer.lean). Let $t\ge0$ be the desired value of the linear form and write $N=26n-t^2$. Suppose $N=a^2+b^2+c^2$ and $N\not\equiv1\pmod3$. There is a representation of $n$ with linear form $t$ if any one row holds.

| Height bound | Additional hypotheses |
|---|---|
| $25N\le t^2$ | None |
| $49N\le3t^2$ | $N\equiv0\bmod4$ or $N\equiv3\bmod8$ |
| $9N\le t^2$ | The preceding parity condition and $N\equiv2\bmod3$ |

The third row gives the extra room for the longest gaps in the choice of $s$.

**Congruences.** Choose signs so that $3\mid a+b+c$. This is possible by the hypothesis modulo 3. Put $u=(a+b+c)/3$. Reflection replaces $(a,b,c)$ by $(a-2u,b-2u,c-2u)$ and preserves $N$. In one of these triples a signed sum is congruent to $6t\bmod13$. This is a finite fact checked by `table13` on all four coordinates modulo 13. There are 2,353 tuples with $a^2+b^2+c^2+t^2\equiv0$. The shift for the reflected triple is $18(a+b+c)$ modulo 13 since $3^{-1}=9$ there.

After sign changes take $a+b+c\equiv6t\bmod13$. Now

$$2(a+4c+3t)(b+4c+3t)\equiv0\pmod{13}.$$

Interchanging $a,b$ if necessary gives $a\equiv-4c-3t$ and $b\equiv3c-4t$. These congruences are invariant under cycling the coordinates.

**Inverse transformation.** Choose a cycle with $a\equiv t\bmod2$. Then $b\equiv c\bmod2$. The congruences give four integers

$$
26(x,y,z,w)=(t-3a-4b,\;3t+a+4c,\;4t+b-3c,\;c+3b-4a).
$$

Their squared norm is $n$, and $x+3y+4z=t$. Use $|w|$. The weakest height bound already guarantees $y,z\ge0$ by Cauchy–Schwarz. The first bound also gives $3a+4b\le t$. Under either extra parity condition all three coordinates have the parity of $t$, so all cycles work. The average of $3a+4b$ over the three cycles is $7(a+b+c)/3$. Its square is at most $49N/3$, giving the second row.

**Third bound.** Assume failure. Every admissible triple now has $3a+4b>t$. For any two such triples let $L_1,L_2$ be those two linear forms evaluated on the original triple. If $3(L_1+L_2)=pa+qb+rc$ with $p^2+q^2+r^2\le324$, then

$$6t<pa+qb+rc\le18\sqrt N\le6t,$$

a contradiction. This is `clash` in Lean.

When $13\mid t$ negation supplies the contradiction immediately. Otherwise write $c\equiv kt\bmod13$. Cycling reduces to five values of $k$, since it sends $k$ to $-3-4k\bmod13$. For $k=0,1$ use two signed permutations, giving coefficient triples $(0,18,0)$ and $(0,-3,3)$ respectively. For $k=2$ all three coordinates are $2t\bmod13$. A suitable reflection and permutation give $(-1,5,5)t$ modulo 13, then another reflection goes to case 0 or 1.

For $k=3,4$ use one of the normals $(1,1,1),(1,-1,-1),(1,-1,1)$. At least one reflection is integral, since $N\equiv2\bmod3$. The first one, when available, goes to case 0 or 1. The other two give the following coefficients for the inequality above.

| $k$ | $(1,-1,-1)$ | $(1,-1,1)$ |
|---:|---|---|
| 3 | $(2,-2,-2)$ | $(11,7,2)$ |
| 4 | $(-1,1,-2)$ | $(2,-2,2)$ |

Thus all five possibilities lead to contradictions.

## Choosing a height

[Choice.lean](Choice.lean) uses $j=\lfloor A^{1/4}\rfloor$. For odd $n$ take $A=26n$ and $t=s^2$ with $j-2\le s\le j$. Choose the residue of $s\bmod3$ to avoid $N\equiv1$. The parity condition on the three-square theorem is automatic. For $s\ge305$ we have $25(s+3)^4\le26s^4$, giving the first bound.

For even $n$ with $8\nmid n$ take the same $A,t$ and prescribe $s\equiv n/2\bmod2$. Then $N$ is 8 modulo 16 or 3 modulo 8. For the second row of the problem use $A=13m$, $t=2s^2$ and target $2m$, so $N=4(A-s^4)$. Choose $s$ odd exactly when $m\equiv3\bmod8$. Then $A-s^4$ avoids both 0 modulo 4 and 7 modulo 8. In both constructions Legendre’s theorem provides the initial triple.

If $A\equiv2\bmod3$ take $s$ of the prescribed parity divisible by 3 within the six consecutive choices ending at $j$. The third height bound follows from $9(s+6)^4\le10s^4$ for $s\ge235$. Otherwise take $s$ of the prescribed parity prime to 3 within four choices. Use $49(s+4)^4\le52s^4$ for $s\ge268$. These inequalities are polynomial identities with nonnegative remainders after translating by the lower bound.

## Checking the finite ranges

[Windows.lean](Windows.lean) proves the soundness of the bit operations. The only inputs for [the first mask](Cert1.lean) and [the second mask](Cert2.lean) are small parameters and candidate natural numbers. Lean checks the entire bit pattern by reduction with `decide +kernel`.

| $d$ | $s$ at most | $K$ | Mask length | Set bits | Fourth-coordinate bound |
|---:|---:|---:|---:|---:|---:|
| 1 | 58 | 170 | 420,000 | 312,643 | 18,600 |
| 2 | 47 | 220 | 720,000 | 502,944 | 29,000 |

For $0\le4z\le ds^2$ put $h=ds^2-4z$, $v=\lfloor3h/10\rfloor$ and $u=h-3v$. Use triples $(u+3i,v-i,z)$ for $0\le i\le\min(v,K)$. Their squared lengths are

$$u^2+v^2+z^2+10i^2+2(3u-v)i.$$

The coefficient $3u-v$ ranges from 0 to 9. Reusing these ten quadratic progressions makes building the starting mask efficient.

Let $B$ be this mask. At fourth coordinate $w$, bit $j$ of the current mask witnesses $w^2+j$. Advancing to the next square shifts the mask right by $2w+1$, then takes the bitwise union with $B$. The first $2w+1$ bits cover the necessary residues up to $(w+1)^2-1$. The verifier uses overlapping blocks and proves coverage by combining their checked intervals. For $d=2$ it asks only for numbers $2\bmod4$ and allows the four missing indices $2,6,10,86$. These give exactly the four base exceptions after scaling.
