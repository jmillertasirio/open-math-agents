# Four mixed heptagonal sums

Write $P_k(x)=((k-2)x^2-(k-4)x)/2$. In [Sun's list](https://oeis.org/A255916) the first summand is generalized. The [Left to Solve step](https://lefttosolve.com/p/OeisA255916.conjecture_2.R1.H1.R1.H3) asks about four pairs in

$$n=P_7(a)+P_j(b)+P_k(c), \qquad a\in\mathbb Z,\quad b,c\in\mathbb N.$$

**Every integer from zero to one billion is covered in each row.** The following additional results apply to arbitrarily large $n$. A row holds whenever $d^2$ divides its shifted argument for at least one $d$ in the specified range. The cofactor can share factors with $d$.

| $(j,k)$ | Shift | $d$ in the submitted reduction | $d$ in the expanded proof | Theorem in [AllSigns.lean](AllSigns.lean) |
|---|---|---|---|---|
| $(5,6)$ | $120n+47$ | 7, 11, 13, 17, 19, 23 | $2\le d\le 1000$ | `Lifts.Pent.sun_756` |
| $(5,9)$ | $840n+599$ | 19, 23 | $2\le d\le 1000$ | `Lifts.Pent.sun_759` |
| $(6,7)$ | $40n+23$ | 11, 17, 19, 21, 23 | $d=11$ or $17\le d\le1000$ | `Lifts.sun_767` |
| $(8,9)$ | $210n+211$ | 29, 37 | $29\le d\le1000$ | `Lifts.sun_789` |

[Reduction.lean](Reduction.lean) is the file submitted in [pull request 290898](https://github.com/lefttosolve2/open-math-agents/pull/290898). It proves that four sign problems suffice, constructing an initial integral representation in every case. [Extended.lean](Extended.lean) shows that each of those problems is equivalent to the more restricted sign problem obtained by imposing the larger table. Both versions leave work on large arguments. Separate branches contain the [unconditional Lean proof of the first row](https://github.com/jmillertasirio/open-math-agents/tree/39da49506c05009d283fd10ade840b4939ebea25/research/sporadic) and a [Lean and C++ argument for the second](https://github.com/jmillertasirio/open-math-agents/tree/96edd16c44d046e3c25a3b1e90511665d67634a3/research/nonagonal). The second argument still relies on an external calculation for its full sign step.

## Why signs remain

Completing the squares converts each term into a square with a congruence. For instance, $24P_5(b)+1=(1-6b)^2$. A value $y\equiv1\bmod 6$ yields an ordinary pentagonal term only if $y\le1$. The same issue arises for the other ordinary term. A generalized term has no inequality.

* The first two rows use primitive odd representations by $3x^2+5y^2+15z^2$ and $21x^2+35y^2+15z^2$. For the first form, the cofactors are 23 or 47 modulo 120. The transfer and parity proofs treat both as $24m+23$. For the second form the cofactors are 71 or 119 modulo 120. Primitive local and rational solutions are patched together, the resulting genus is classified, and integral transfers and descent give the desired parities. A common unit multiplier modulo 120 reduces the middle input of each finite transfer check to a divisor of 120 or zero.
* For the third row use three squares on five times the cofactor and division by a Gaussian integer of norm five. The form is $x^2+y^2+5z^2$. The first two coordinates correspond to heptagonal terms and can be exchanged.
* For the fourth row begin with a primitive representation by $X^2+XY+9Y^2+70Z^2$. If the cofactor exceeds one, transformations at 3 allow $X=3(x+y),Y=x,Z=z$. This gives the seed form $21x^2+21xy+9y^2+70z^2$. Restoring a square takes it to the diagonal form $21u^2+15v^2+280w^2$ at four times the shifted argument. The table includes separate witnesses when the cofactor is one.
* For the bounded range, bit masks encode genuine sums. The proof shifts a mask of two summands by successive differences of the remaining polygonal term. A band covers consecutive values by checking the low bits at each shift. The third row sweeps the ordinary heptagonal term, then commutes the two ordinary terms.

## Restoring a square

The tables need only handle a divisor $p$ of $d$. They include composite values of $p$. Each map has a checked weighted Gram identity, and each input class has a residue check. If every map fails, at least one of two row vectors for each map has strictly positive dot product with the input. A binary tree branches on those alternatives. At each leaf a nonzero nonnegative combination of the selected vectors is zero. Taking its dot product gives a contradiction.

| Row | Factors in tables | Trees | Pairs of rows | Leaves |
|---|---:|---:|---:|---:|
| $(5,6)$ | 165 | 486 | 4,011 | 8,043 |
| $(5,9)$ | 170 | 1,196 | 9,947 | 19,857 |
| $(6,7)$ | 169 | 676 | 5,585 | 11,281 |
| $(8,9)$ | 174 | 500 | 4,119 | 8,385 |

The proofs in [LiftCore.lean](LiftCore.lean) use the cofactor theorems from the submitted file. For the pentagonal rows take $x\equiv y\bmod4$ and use $y$ as the invertible coordinate modulo $q\mid 6^6$. A cell $(i,j)$ means $x\equiv iy$ and $z\equiv jy$ modulo $q$. On this cell the input is $(iy+qu,y,jy+qv)$. The matrix data act on $(y,u,v)$. Each ten-bit index selects a certified coarse cell, with zero reserved for the explicitly listed exceptions.

[ExceptNine.lean](ExceptNine.lean) resolves the exceptions at $p=11,17,29$. For $p=11$ two cells modulo 144 split into eight modulo 288. Seven have direct certificates. Four other cells have no compatible destination under a specified reflection. The remaining cells are forced to stay in their own class under two rational reflections $A/a$ and $B/b$. For the two linear forms $L$ cutting out each line, the identities are

$$L(AB+BA)=C L,\qquad C\text{ odd},\quad ab\text{ even}.$$

If every value of $L$ on the trapped family is divisible by $2^j$, applying both orders of the reflections gives divisibility by $2^{j+1}$. Hence both linear forms vanish. Primitivity fixes the scale on each line. Only $n=51$ survives the norm test, and $51=P_5(6)$.

### Densities of the square criteria

These are densities of sufficient conditions, independent of the billion bound. For each row let $S$ be the primes at most 1000 coprime to the coefficient of $n$ in the shift $M$. Form $q=\prod_{p\in S}p^{\lfloor v_p(M)/2\rfloor}$. The criterion fails just when $q$ is in the indicated short list. A qualifying prime works directly. Among smaller prime factors, the first partial product reaching the threshold is at most $28^2$. Thus a qualifying divisor can always be chosen within the bound.

| Row | Possible $q$ if the criterion fails | Density covered |
|---|---|---:|
| $(5,6)$ | 1 | 4.9993269834% |
| $(5,9)$ | 1 | 3.0201462956% |
| $(6,7)$ | 1, 3, 7, 9, 13 | 2.9066003806% |
| $(8,9)$ | 1, 11, 13, 17, 19, 23 | 0.8572751755% |

By the Chinese remainder theorem each fixed value $q$ has density $q^{-2}\prod_{p\in S}(1-p^{-2})$. [density.py](density.py) computes with exact fractions before rounding. This density calculation is separate from the Lean proofs.

## Reproduction

The fork uses upstream commit `4d614dff6d0d852ea1a7c84b9658fae20d8c6363` as the base. From a prepared checkout with the formal-conjectures project built by `tools/oma.sh setup`, run these commands from this directory.

```sh
python3 verify.py --replay
python3 audit.py
python3 regenerate.py
python3 density.py
```

`verify.py` hashes the formal statement and the two parent reductions, recompiles in a fresh temporary directory with automatic implicit arguments disabled, and checks theorem axioms. The optional `--replay` runs `leanchecker` on each local module. A clean run completed all 722 axiom checks and replayed every local module. The generated proof tables use large kernel reductions, so allow substantial RAM and time.

`audit.py` independently checks the two full grids, square coverage, all 2,858 trees, the residual lists and the 12 reflection matrices. It also recovers indices for 678 examples, checks that all 15 compact entries expand exactly to their larger counterparts, and rejects 25 corrupted samples. Use Python 3.10 or later with assertions enabled. `regenerate.py` uses GCC with C++20 to reproduce all 366 definitions in the two pentagonal tables and their exceptional section, including the indices and the explicit reflections. The C++ searches and Python checks are outside Lean’s trusted proof. Different standard libraries may choose different shuffles.

The two other table generators are in [research/square-lifts](https://github.com/jmillertasirio/open-math-agents/tree/1465efc344a82877b0ed54e35352f7d3bea8c872/research/square-lifts). The bounded verification uses the interval method from [research/mixed](https://github.com/jmillertasirio/open-math-agents/tree/63a21ff18475535091a6fba7b22a18ef24510b9a/research/mixed). All parameters needed for the four rows are directly in the submission.

## Sources

The proof adapts the A287616 primitive transfer and genus calculations from the upstream repository, with credits in the source, including @Hashflower, @sturdy4days, @jared-jasinski, @OrangeHeadz and @rgoldman73-dev. See also [Cao, Guo, Qiu, Feng and Gao](https://arxiv.org/abs/2606.26035) for the transfer and parity moves. The Legendre material credits @yongukpark, @JamesSlash and @amurthy04. The leading-minor argument adapts [@northwind-forge's work](https://github.com/lefttosolve2/open-math-agents/pull/210530). The doubled polygonal identity adapts @zipzagster’s reduction. The parent split is by @arindale. The repository's Apache-2.0 license applies.
