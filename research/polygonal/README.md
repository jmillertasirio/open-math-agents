# An exact certificate for the odd ternary form in A287616

[Left to Solve](https://lefttosolve.com/p/OeisA287616.conjecture) asks for a formal proof of Zhi-Wei Sun's conjecture on three polygonal numbers. [Cao, Guo, Qiu, Feng and Gao](https://arxiv.org/abs/2606.26035) give a proof of the conjecture and explain which parts of their formalization were left to external results or symbolic computation. This directory gives a different way to handle the all-odd step. The search uses the same quadratic form and elementary isometries. Its certificate uses projective residue classes, strict linear inequalities and rational rotations.

The precise target is `OeisA287616.conjecture.R1.H2.R1.H2` in [the second reduction](../../reductions/OeisA287616.conjecture.R1.H2.R1.lean). We prove a stronger existence statement for every primitive odd input. It implies the requested rank decrease whenever the starting triple fails the desired congruences.

## Statement

Write $Q(u,v,w)=15u^2+5v^2+3w^2$ and fix $N=120n+23$ for a nonnegative integer $n$. A triple is primitive if its coordinates have gcd one.

**Claim.** If $N$ has a primitive representation by three odd integers, it has a primitive representation by positive integers with

$$u\equiv1\pmod 2,\qquad v\equiv1\pmod 6,\qquad w\equiv1\pmod {10}.$$

For the reduction, this gives a triple with zero defect penalty. Its coordinate sum is at most $3N$ since each coordinate is at most its square and each square is at most $N$. Every starting triple in the target has a positive defect penalty multiplied by $3N+1$. This proves the strict rank drop.

The other steps needed for the full conjecture are [the primitive seed](../../proofs/OeisA287616.conjecture.R1.H1.lean), [the mixed-parity step](../../proofs/OeisA287616.conjecture.R1.H2.R1.H1.lean), and the two reductions. The [first reduction](../../reductions/OeisA287616.conjecture.R1.lean) uses $u=2x+1$, $v=6y+1$ and $w=10z+1$ to convert a good representation into

$$n=x(x+1)/2+y(3y+1)/2+z(5z+1)/2.$$

## Complete Lean proof

[All.lean](All.lean) proves the original assertion in two forms, as `Polygonal.complete` using the pinned problem definition and as `Polygonal.explicit_sum` with the three summands written out. The new file [OddCase.lean](OddCase.lean), submitted in [PR 284393](https://github.com/lefttosolve2/open-math-agents/pull/284393), handles the all-odd step. It depends only on the reduction requested by the project. Combining its conclusion with the existing proofs gives the universal theorem. The final check is symbolic for all $n$.

Use this branch with the [pinned base](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363). The Lean 4.33.1 project uses [formal-conjectures at 9097e2f9](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From the repository root, run `tools/oma.sh setup` once if needed. From the directory containing this README, run

```sh
python3 audit.py
python3 test_audit.py
python3 pack.py
python3 verify.py
```

The first two commands check the readable proof and reject 11 corrupt variants. The third recreates the 402,796-byte block of Lean data and theorem declarations from that proof and compares every byte. There are 806 distinct rational matrices in the dictionary. The packing program writes no source files.

The last command rebuilds the proof from source and checks the dependencies of eight declarations. It checks the SHA-256 digests of the three upstream modules and two prior proofs before using them. It gives the two existing solution theorems distinct names in a temporary directory so they can be imported together. All other declarations in those proofs stay unchanged. The upstream problem file includes an unproved statement of the conjecture. The axiom checks ensure no such placeholder is used to prove the conclusions.

The Lean proof is self-contained given the stated imports. It does not call Python or require the search program. The kernel checks all input matrices, residues, sign-tree branches and cycles with `decide +kernel`. The 54 stages allow memory to be reclaimed between checks. The Lean order removes the first vertex of each cycle by the cycle lemma and the other 25 vertices by jumps in reverse order. This accounts for 4,445 ordinary eliminations in Lean versus 4,420 in the readable certificate.

## Reproducing the finite check

Run `python3 audit.py` in this directory. It needs only the Python 3.11 standard library and `certificate.txt`. All the arithmetic is integral. The certificate supplies witnesses, so checking it does not require rerunning a search, trusting floating-point calculations, bounding $n$, or assuming termination of an unbounded search.

| Modulus | Classes at entry | Eliminations by `B` | Classes on cycles | Classes left |
|---:|---:|---:|---:|---:|
| 144 | 2,592 | 2,357 | 0 | 235 |
| 432 | 2,115 | 2,063 | 54 | 0 |

There are 1,138 geometric covers with 18,179 strictly positive linear dependencies, 1,060 subdivisions, 4,843 transitions including cycle edges, and 29 cycles. The final lines of the checker list the norms of the primitive fixed vectors and confirm that the surviving set is empty.

## Why these checks suffice

Assume the claim fails. Reducing $Q=N$ modulo 3 and 5 gives $v^2\equiv1\pmod3$ and $w^2\equiv1\pmod5$. Negate the middle and last coordinates independently so that $v\equiv1\pmod6$ and $w\equiv1\pmod{10}$. Call a primitive, odd representation with these two congruences **oriented**. We allow either sign of $u$. By the assumed failure, every oriented representation satisfies $v<0$ or $w<0$. Indeed, neither coordinate can be zero, and if both were positive we could use $|u|$.

For $q=144$ or $432$, the middle coordinate is a unit modulo $q$. We can negate $u$ to arrange $u\equiv v\pmod4$. Record

$$a=u/v\bmod q,\qquad b=w/v\bmod q.$$

Use least nonnegative residues. The normalized class has $a\equiv1\pmod4$ and $b$ odd. Its elements have the form $A t$ with $t=(v,x,y)^t$ and

$$A=\begin{pmatrix}a&q&0\\1&0&0\\b&0&q\end{pmatrix}.$$

Maintain the invariant that the normalized class of **every** oriented representation is still in the live set. At 144 the set starts full. At 432 we take all nine lifts of each surviving class modulo 144. An elimination record `B` proves that a live class is impossible. We now justify every rule used in that proof.

### Integral changes of representation

At any stage with parameter matrix $A$, an image matrix $B$ is checked by the identities

$$A^t D A=B^t D B,\qquad D=\operatorname{diag}(15,5,3),\qquad
\det B\mid 6^{24}.$$

The rows of $B-A$ must vanish modulo 2, 6 and 10 respectively. Thus $Bt$ has the right norm and residues. If a prime divided all of $Bt$, then by the adjugate identity it would divide every coordinate of $(\det B)t$. The prime cannot be 2 or 3 since it would divide $N$. Hence it divides all of $t$ and all of $At$, against primitivity. This proves that each image of an oriented point is oriented.

For context, typical search moves use either sign $s=\pm1$. One replaces $(u,v)$ by $(h,3sh-2v)$ for $2h=u+sv$, or $(u,w)$ by $(u-h,w+5sh)$ for $3h=u-sw$, or $(v,w)$ by $(v-3h,w+5sh)$ for $4h=v-sw$. The checker tests the resulting matrices directly.

### Three ways to eliminate a class

* **Subdivision (`P`).** For $p=2$ or 3, split on $x-sy\equiv jv\pmod p$ or on $y\equiv jv\pmod p$, using all $0\le j<p$. The parameter $v$ is a unit, so these cases exhaust the input. The checker substitutes $x=px'+sy+jv$ or $y=py'+jv$ in $A$ and verifies each subproof.
* **Projection (`I`).** For a legal matrix with rows $U,V,W$, put $r=U_0/V_0$, $s=W_0/V_0$ modulo $q$. The zeroth coefficient of the middle row is 1 modulo 6. Both projected coordinates of $Bt$ lie together in the translate of the subgroup generated by
  $$(U_j-rV_j,\ W_j-sV_j)\qquad (j=1,2)$$
  through $(r,s)$. To see this, subtract $(r,s)$ and multiply by $Vt$. The coefficient of $t_0$ vanishes. Division by $Vt$ is legal. The checker enumerates that translate by repeated addition, normalizes the first coordinate up to sign, and verifies that no resulting class is live.
* **Strict inequalities (`G`).** Each legal matrix offers a pair of rows $V,W$. At least one has strictly negative scalar product with $t$. A finite binary tree splits on these two alternatives. At every leaf the checker adds between one and four of the selected rows with positive integer weights and obtains the zero vector. Its scalar product with $t$ would be strictly negative. This contradiction covers the whole class, including boundary cases.

### Why a cycle forces a fixed point

A `C` record has one or more `J` steps. A step has a legal matrix $B$ and a rational matrix $R/k$ satisfying $RA=kB$. It uses the projection check with one exception. Among all projections with live normalized class, only the stated **signed** next pair is allowed. Hence the transformed point is already normalized for the next step. The signed condition matters when multiplying the matrices.

The steps close up, and the checker multiplies the rational maps to get $T/d$ with $d>0$. If a point in the starting class existed, repeatedly applying the cycle would give an integral sequence $x_{i+1}=Tx_i/d$ with constant positive norm $N$. The `A` record supplies an integer $c$ with $d\nmid c$ and the checker verifies

$$(T^2-cT+d^2I)(T-dI)=0.$$

Consequently $z_i=x_{i+1}-x_i$ satisfies $d(z_{i+2}+z_i)=c z_{i+1}$. Set $m=d/\gcd(c,d)>1$. If all $z_i$ from index $r$ onwards have every coordinate divisible by $m^r$, the recurrence after division by $m^r$ gives divisibility by $m^{r+1}$ from index $r+1$ onwards. Induction starts at $r=0$. All coordinates of every $z_i$ are bounded by $2N$, so some $z_i$ vanishes.

Two rows of $T-dI$ have nonzero cross product. An explicitly checked primitive integer vector spans the kernel, which therefore has dimension one. Any primitive fixed point is this vector or its negative. For every such vector of norm 23 modulo 120 the checker verifies a positive primitive witness of the same norm and the required three residues. This contradicts the assumed failure. A point starting anywhere else on the cycle reaches the starting class after finitely many steps, so the whole cycle may be removed.

The final live set is empty. The signed odd starting representation would have a normalized class in it, a contradiction.

## Reading the data

Each `B q a b` line is followed by a prefix tree of `P`, `I` or `G` records. Matrices are row-major. `P p s` uses the second subdivision when $s=p$. `I` carries one matrix. `G` carries a count and that many matrices, followed by a binary tree in prefix order. A positive node number selects a matrix using one-based indexing, with the middle row on the left and last row on the right. A zero introduces a dependency with a count and pairs of path index and weight. Path index zero means the newest choice.

Each `C` line gives the cycle length. Its `J` lines give the source and destination pairs, $B$, $k$ and $R$. The final `A` line gives $d,T,c$, the primitive axis and its positive witness, using three zeroes when the norm is ineligible.
