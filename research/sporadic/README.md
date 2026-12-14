# A generalized heptagonal number plus ordinary pentagonal and hexagonal numbers

Every nonnegative integer $n$ has a representation

$$n=\frac{5a^2-3a}2+\frac{b(3b-1)}2+c(2c-1),\qquad a\in\mathbb Z,\quad b,c\in\mathbb N.$$

The indices can be chosen with $\gcd(10a-3,6b-1,4c-1)=1$.
See `HexMix.polynomial` in [SevenFiveSix.lean](SevenFiveSix.lean).
At $n=0$ all three indices can equal zero.

[HexMix.sun_756](A255916.lean) instantiates the exact proposition
`OeisA255916.IsSumOfGmPjPk 7 n 5 6` in the Formal Conjectures library.
This settles the $(5,6)$ row of Sun’s first list in
[OEIS A255916](https://oeis.org/A255916). Of the four sporadic pairs in
the [Left to Solve problem](https://lefttosolve.com/p/OeisA255916.conjecture_2),
the three pairs $(5,9),(6,7),(8,9)$ are separate cases.

## Proof

Put $N=120n+47$ and $Q(x,y,z)=3x^2+5y^2+15z^2$. We seek a primitive
solution with $x=3-10a$, $y=1-6b$, $z=1-4c$. Only the second and third
coordinates have upper bounds. The choice of which coordinate can change
sign is important in this proof.

1. [Seed.lean](Seed.lean) gives a primitive representation of $N$ with
   all three entries odd. For the existence argument the order of
   coefficients is $15,5,3$. A rational solution and primitive local
   solutions give a primitive integral representation in the genus.
   A reduced form calculation leaves that diagonal form and
   $2r^2-2rs+8s^2+15t^2$. A descent at 3 handles the latter. Binary
   transformations handle the parities.
2. Now return to the order $3,5,15$. Reducing modulo 3 gives $3\nmid y$.
   Orient $y\equiv1\bmod6$ and $z\equiv1\bmod4$ by negating them if
   necessary. Suppose that every primitive point of this norm and
   orientation with $x$ odd has $y>1$ or $z>1$.
3. For $q=144,288,864,1728$, the coordinate $y$ is invertible modulo
   $q$. Set $(i,j)=(x/y,z/y)\bmod q$. After negating $x$ when needed,
   $i\equiv1\bmod4$ and $j$ is odd. These pairs are the cells of a
   table. When the modulus grows, only the cells above surviving pairs
   need to be checked.
4. On a cell write $(x,y,z)^T=At$ with $t=(y,u,v)^T$ and
   $At=(iy+qu,y,jy+qv)^T$. An integral matrix $B$ gives another
   admissible point $Bt$ if its weighted Gram matrix equals that of $A$,
   its rows agree with those of $A$ modulo $2,6,4$ respectively, and
   its determinant divides $6^{24}$. For primitivity, a prime dividing
   $Bt$ would divide all components of $t$ or divide 6. The input
   is primitive and $N$ is coprime to 6.
5. There are three ways to exclude a cell. For a direct sign argument,
   take several such matrices. At each matrix one of the last two rows
   has strictly negative dot product with $-t$ under the assumed failure.
   A binary tree selects a row in each disjunction. Every leaf supplies
   positive integer weights whose sum of selected rows is zero, a
   contradiction. For a projection, all possible normalized ratios of
   $Bt$ belong to cells excluded earlier. Finally, on certain cycles
   each projection can stay in the live set only by going to the next
   cell in the cycle.
6. To handle a cycle, compose its rational transformations and iterate
   the product. For each coordinate $s$ the matrix identities in
   [Signs.lean](Signs.lean) give

   $$D(s_{i+3}-s_i)=C(s_{i+2}-s_{i+1}),\qquad D\ge2,\quad \gcd(D,C)=1.$$

   Induction gives $D^k\mid s_{i+1}-s_i$ for all $i\ge k$. The norm
   bounds all coordinates, so the orbit reaches a fixed point. A
   rank calculation puts that point on a line with known primitive
   direction. Primitivity fixes the norm. Whenever that norm is 47
   modulo 120 the certificate supplies a witness satisfying both
   inequalities.
7. The last table excludes every pair, contradicting the existence
   of the oriented seed. Hence there is a point with $y\le1$ and
   $z\le1$. Since $x^2\equiv4\bmod5$, we may still choose
   $x\equiv3\bmod10$. [Translate.lean](Translate.lean) proves the
   formulas for the indices and the gcd, including the endpoints.

## Certificate

[certificate.txt](certificate.txt) contains the integer data in elimination
order. A `B` row identifies a cell. The next row is either a direct sign
tree `G` or a projection `I`. A `C` block lists the hops `J` of a cycle
and ends with its fixed direction and witness `A`. Matrices are in row
order. [audit.py](audit.py) is a separate exact integer verifier and file
format reference.

| Modulus | Candidate cells | Direct sign or projection records |
|---|---:|---:|
| 144 | 2,592 | 96 |
| 288 | 9,984 | 2,679 |
| 864 | 65,745 | 48,040 |
| 1,728 | 70,820 | 70,609 |

There are 5,043 sign trees with 82,601 leaf certificates. The 115 cycles
have 220 hops and 107 distinct fixed norms. Of those norms, 25 are 47
modulo 120. Some paths visit the same cell. The proof needs only that
the final set of live cells is empty.

[pack.py](pack.py) regenerates 19 Lean modules from the plain text.
It encodes 2,373 rational matrices in [Dictionary.lean](Dictionary.lean).
The 17 segments prove 410 implications about excluded cells.
[Tables.lean](Tables.lean) chains those implications, starting with the
empty exclusion set. The proof checks the certificates inside Lean with
`decide +kernel`. Neither the search nor the Python verifier is a premise.

## Verification

The core proof uses Lean 4.33.1 and
[Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
From this directory run the following with Python 3.11 or later.

```sh
python3 audit.py
python3 test_audit.py
python3 pack.py
python3 verify.py --mathlib /path/to/prepared/lake/project --replay
```

To include the application in [A255916.lean](A255916.lean), prepare
[formal-conjectures at 9097e2f9](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
with `tools/oma.sh setup` at the repository root, then use
`python3 verify.py --replay` here. The optional `--repo` flag accepts a
separate checkout of the parent project.

The verification script builds in a fresh directory and checks the
axioms of 445 declarations in the core and two in the application.
It allows `propext`, `Classical.choice` and `Quot.sound`.
The optional `--replay` also runs `leanchecker` after each local module.
Allow several hours for the full build and replay. The largest segment
may need more than 16 GiB of memory. The stand-alone Python audit is
much quicker. The mutation tests include corrupted matrices, directions,
projections and missing records. `python3 pack.py` compares the modules
to the certificate, while `--write` regenerates them.

## Background and credits

The underlying method draws on
[Cao, Guo, Qiu, Feng and Gao](https://arxiv.org/abs/2606.26035) on A287616,
the projective calculation in [PR #284393](https://github.com/lefttosolve2/open-math-agents/pull/284393)
and the [ordinary triangular, pentagonal and heptagonal proof](https://github.com/jmillertasirio/open-math-agents/tree/4376b6dc5cac4b5fe4f5a92bb02c1a72e1a633f0/research/ordinary).
This proof reuses the primitive seed of the last result. The ordinary
hexagonal index fixes a different residue and direction on the triangular
coordinate. A new sign calculation and certificate implement this change.
No claim of priority is intended.

The starting Lean sources are the [primitive representation](../../proofs/OeisA287616.conjecture.R1.H1.lean)
and [parity proof](../../proofs/OeisA287616.conjecture.R1.H2.R1.H1.lean)
at commit `4d614dff6d0d852ea1a7c84b9658fae20d8c6363`, with contributions
by @Hashflower, @sturdy4days, @jared-jasinski, @OrangeHeadz, @rgoldman73-dev
and others. The doubled polygonal identity comes from @zipzagster.
Source changes and adaptations are identified in the files. The project
license is [Apache-2.0](../../LICENSE).
