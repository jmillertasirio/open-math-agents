# Square divisors in two of Sun’s mixed polygonal sums

Let $P_k(t)=((k-2)t^2-(k-4)t)/2$. In the following results only the
first index can be negative. Both are unconditional implications, with
no bound on $n$ and no coprimality condition on the cofactor. The bound
1000 is on the base of a square divisor.

| Condition for $n\ge 0$ | Conclusion for some $a\in\mathbb Z$ and $b,c\in\mathbb N$ |
|---|---|
| $d^2\mid40n+23$ for $d=11$ or $17\le d\le1000$ | $n=P_7(a)+P_6(b)+P_7(c)$ |
| $d^2\mid210n+211$ for $29\le d\le1000$ | $n=P_7(a)+P_8(b)+P_9(c)$ |

For example, these cover every $n\equiv69\bmod121$ in the first row
and every $n\equiv3\bmod841$ in the second row. They also cover
composite bases, including $27$ in the first row and $121$ in the second.

[Square.lean](Square.lean) proves both claims using the original
`OeisA255916.IsSumOfGmPjPk` from Formal Conjectures. For the second
row it also proves $a(n)>0$ for the count in
[OEIS A255916](https://oeis.org/A255916), including the bounds in
its finite sums. These are partial results for the
[Left to Solve conjecture](https://lefttosolve.com/p/OeisA255916.conjecture_2).
They leave the cases outside the two conditions open.

## Proof

* In the first row write $40n+23=p^2m$. Then $m\equiv7\bmod8$.
  Apply the three-square theorem to $5m$ and divide a binary pair by
  a Gaussian integer of norm five. This gives $m=x^2+y^2+5z^2$.
  Choose signs so $px,py\equiv3\bmod10$ and $pz\equiv1\bmod4$.
  See [Legendre.lean](Legendre.lean) and [ScaleSix.lean](ScaleSix.lean).
* In the second row write $210n+211=p^2m$. The integer $m$ is odd
  and a unit square modulo 35. [K.lean](K.lean) represents it primitively
  by $X^2+XY+9Y^2+70Z^2$. For $m>1$ a change of variables at 3 lets
  us take $X=3(x+y)$, $Y=x$, $Z=z$, giving
  $m=21x^2+21xy+9y^2+70z^2$. We may arrange $py\equiv5\bmod7$,
  $pz\equiv1\bmod3$ and opposite parities for $x,y$.
  See [ScaleEight.lean](ScaleEight.lean). For $m=1$ the table
  contains direct witnesses for the 28 possible values of $p$.
* The tables use a divisor $p$ of $d$, which can itself be composite.
  In the first row, integral matrices multiply the form by $p^2$.
  In the second row, matrices with denominators dividing nine move
  to $21X^2+15Y^2+280Z^2=4p^2m$, with $Y\equiv5\bmod14$ and
  $Z\equiv1\bmod3$. Weighted Gram matrices certify the identities.
  Residue tests on the input classes certify integrality and orientation.
* For every cell, suppose every map fails the required inequalities.
  In the first row this means $Z>1$ or both $X,Y>3$, since the
  heptagonal terms can be interchanged. In the second row it means
  $Y>5$ or $Z>1$. Both give clauses saying at least one of two
  rows has positive dot product with the input. The trees in
  [Tree.lean](Tree.lean) branch on these disjunctions. Each leaf
  records a nonnegative, nonzero integer combination of the selected
  rows summing to zero, a contradiction.
* [Polygonal.lean](Polygonal.lean) recovers all three indices from
  the congruences and inequalities. In particular, the two ordinary
  indices are nonnegative.

| Table | Factors | Cells | Clauses | Tree branches | Leaf dependencies |
|---|---:|---:|---:|---:|---:|
| [Six](TableSix.lean) | 169 | 676 | 5,585 | 10,605 | 11,281 |
| [Eight](TableEight.lean) | 174 | 500 | 4,119 | 7,885 | 8,385 |

## Reproduction

From this directory, with the prepared Left to Solve checkout at
`../..`, run

```sh
python3 verify.py --repo ../.. --replay
python3 audit.py
python3 regenerate.py
```

The first command builds in an empty temporary directory with Lean 4.33.1.
It checks 209 declarations for unexpected axioms and runs `leanchecker`
on each local proof module. Only `propext`, `Classical.choice` and
`Quot.sound` are allowed. The verifier checks the hash of the imported
statement file. To check just the quadratic form results, pass
`--mathlib /path/to/prepared/project` instead of `--repo ../..`.

The second command independently decodes the matrices and trees in
Python. It checks the output congruences on a basis of each affine
lattice, recovers 343 numerical examples and rejects ten damaged
tables. The third command uses GCC with C++20 and Python to regenerate
the data in a temporary directory. Both files reproduced byte for byte
on the original machine. Lean checks the supplied data directly. The
search and the Python audit are optional.

## Credits

See the source comments for earlier arguments by @amurthy04, @JamesSlash,
@yongukpark, @northwind-forge and @zipzagster. The initial seed and
sign techniques build on my [squarefree argument](https://github.com/jmillertasirio/open-math-agents/tree/0d06110fd95b759d85dbb456bbe904fcb166f30b/research/heptagonal)
and [pentagonal and hexagonal argument](https://github.com/jmillertasirio/open-math-agents/tree/39da49506c05009d283fd10ade840b4939ebea25/research/sporadic).
See the [Apache-2.0 license](../../LICENSE).
