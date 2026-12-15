# Residue calculations for more than three marks

Some terms almost cancel across the four lengths in
$$G_f(k)=f(k)-f(k-1)-f(k-12)+f(k-13).$$
For these terms it is useful to keep the residue of every exponent exactly and only enclose its size. The calculation here concerns the [independent choices](../marks/README.md)
$$F(C,a)=\sum_{m,L}X^{Cm}\prod_{i=1}^s\left(\sum_{v\in B_L}X^{-a_i v}\right),\qquad 2\sum a_i<C.$$
Here $m$ is the length of a legal gap list $L$, and $B_L$ contains all suffix lengths, including $0,m$. See [the gap rule](../README.md) and the [recurrence by required borders](../../README.md).

For a row $(K,C,d,B,a_1,\ldots,a_s)$ in [jobs.txt](jobs.txt), [verify.py](verify.py) gives lower and upper bounds on each coefficient through $K$ after multiplying $F$ by
$$(1-X)(1-X^{12})f_d,\qquad f_d=X^d/(1-X^d).$$
If $C\ne2d$, also multiply by $f_{C/2}$. Each factor is an ordinary formal power series with nonnegative coefficients before the two differences.

## Recurrence by the least period

[MarkDAG.hpp](MarkDAG.hpp) uses a different recurrence from the signed inversion in [compact](../../compact/README.md). It keeps the actual newly added borders. Only the distinct period sets matter.

At positive length $m$ remove the constant set, the one containing every border. All other sets are called nonconstant. Let $S$ be the required proper, nonzero borders in decreasing order and let $b=\max(S\cup\{0\})$. The stored states have $m>2b$. For a nonconstant set the least positive period $p$ is at least two. The longest proper border is $m-p$.

* If $p>m/2$, its gap is free. Choose $j=m-p$ with $b\le j<m/2$. Take any set at $j$ satisfying $S$, including the constant set, and add $m$ to its borders. Only $m=1$ must be excluded. Use a running sum over $j$.
* Otherwise $2p\le m$. A required $v\ge p$ forces $p\mid m-v$ by the overlap rule on periods $p$ and $m-v$ and the minimality of $p$. Such a mark can then be dropped, since all these multiples of $p$ are periods. Thus when $p\le b$ we need only try divisors of $m-b$.
* Set $x=m\bmod p$ and $y=p+x$. Contract the period repeatedly down to length $y$. Keep the marks smaller than $p$ and require border $x$ if positive. On return add precisely
  $$y+p,y+2p,\ldots,m.$$

Here is why the last step works and which sets to exclude. A set at $y$ with border $x$ has period $p$. It has a unique lift through the repeated contractions. If it has a proper divisor $u$ of $p$ as a period, the lift has period $u$ by repetition of its first $p$ letters. Conversely a lift with a smaller least period has that period dividing $p$ by overlap at length $m$. The smaller period persists on restriction to $y$. If any proper divisor is a period at $y$, the least period there also divides $p$, since $y\ge p\ge2u$. Consequently we exclude precisely the children with least period a proper divisor of $p$. The constant child is already omitted. For the other children the least period of the lift is $p$. All its borders smaller than $y$ are exactly the proper borders of its length-$y$ prefix, since $y$ is a border. Every larger border must be one of the indicated lengths by the least period rule.

If the child is a stored state, first include it in full and then subtract the disjoint classes with forbidden least period, applying the same contraction recursively. A child with $2b\ge m$ after updating $m,S$ must have least period at most $m/2$ dividing $m-b$. In that case enumerate only the admissible divisors. The free child can also force such a divisor and has no exclusions. Calls at a forced length always decrease it. For a stored parent, children needing a stored row have length at most $2m/3$ since $p+x\le2m/3$. This permits parallel computation between consecutive length cutoffs in ratio at most $3/2$.

### Canonical states

If $a>b>c$ are prescribed borders with $b+c\ge a$, the prefix of length $a$ has periods $a-b,a-c$. Replace $b,c$ by $a-g$, with $g=\gcd(a-b,a-c)$. This is equivalent by overlap and the multiples rule. Continue taking gcds with $a-v$ while the next prescribed $v\ge g$. The two original periods are distinct and their sum is at most $a$, so $3g\le a$. Consequently the inserted $a-g$ exceeds the sum of the next two retained marks. This explains the indexing by lists in which each head exceeds the sum of the next two. Intermediate forced states need only the decreasing marks.

Start with budget $N=\lfloor K/(C-\sum a_i)\rfloor$. A stored row $(m,S)$ has cost
$$u=2^r m-\sum_{i=1}^r 2^{r-i}S_i,\qquad r=|S|.$$
The cost is at least $m$. Removing a mark cannot raise the cost, nor can increasing a mark or decreasing the length with marks held fixed. A canonical replacement increases the largest replaced mark and drops at least one other. At a contraction drop the automatic marks first. Inserting $x$ as the largest mark at $y$ would give the previous cost on the remaining marks with length $2y-x=2p+x\le m$. Sorting maximizes the subtracted sum. Discarding duplicate and trivial marks is safe. A free child also has no larger cost. This proves closure under all required accesses. For a new head $a$ above an old row with limit $t$, the new limit is $\lfloor(t+a)/2\rfloor$. It is enough to allocate this row when $3a+2\le t$.

## Histogram and retained region

For each subset $M$ of the labelled marks maintain counts by
$$q=\sum_{i\in M}\lfloor a_i v_i/B\rfloor,\qquad
 r=\sum_{i\in M} a_i v_i\bmod d.$$
Mark choices are independent, including repeated marks. The residue coordinate has stride $\gcd(d,a_i:i\in M)$. When a disjoint set of new borders is added, process each mark once in a fixed order. For masks containing that mark add the counts from the mask with it deleted, shifted by its pair $(q,r)$ for each new border. This enumerates the choices of exactly the marks using new borders. No update uses its own destination as a source for the same mark. [Buckets.hpp](Buckets.hpp) adds the full length in a single pass after summing the recursive contributions. A previously accumulated free sum has yet to receive the full length.

Write $L_0=C-\sum a_i$. Keep a cell if
$$ L_0u + B\sum_{i\in M}\lfloor a_i u/B\rfloor-Bq \le K+sB.$$
Store in order of increasing $\sum_{i\in M}\lfloor a_i m/B\rfloor-q$. The retained positions for a fixed mask are an initial segment. In going from a requested output to a source, $u$ only decreases. Deleting a mark assigned to a new border $v\le m\le u$ also cannot increase the left hand side. This proves validity of the truncation through every operation including the reuse of earlier free sums. The constant sets use untruncated storage.

At the output $u=m$, use the full mask. If the true exponent is at most $K$, then
$$Cm-Bq\le K+s(B-1).$$
Such a cell must have been retained. For each occupied cell the true value $V=\sum_i a_i v_i$ lies between $Bq$ and
$$\min\left(m\sum a_i,\ Bq+\sum_i\min(a_i m,B-1)\right).$$
Move both endpoints inward to the first and last integers congruent to $r$ modulo $d$. For the coefficient of any $X^j$, the contribution from $X^{Cm-V} f_d$ cannot decrease when $V$ increases by $d$. The same holds with the extra factor $f_{C/2}$. Use the smaller endpoint to lower bound positive terms and the larger to upper bound subtracted terms. Interchange them for an upper bound. The resulting inequalities hold simultaneously at all lengths.

## Integer range

The storage uses the ring of integers modulo $2^{64}$. Compression to shorter words is lossless for the stored residues. To interpret the final counts as ordinary integers it suffices to bound $\sum_L H^s$ at each contributing length, where $H=|B_L|$. [Height.cpp](Height.cpp) computes the first four sums, with powers zero through three, in signed 128-bit arithmetic. The same recurrence applies with a translation $H\mapsto H+t$ when $t$ borders are added. The checks on the stored moments give bounds $2^{41+11j}$ at order $j$. Each contribution from a stored state after a translation by at most 2,048 has absolute value below $2^{41+12j}$ by the binomial theorem. There are fewer than $2^{32}$ such visits per row and length block. The pending free sum has at most 2,048 child lengths. At each of these lengths it counts a subset of all sets there plus the constant term. Its final translation adds one. These bounds leave room in 128 bits.

At length $m$ the constant term has $H=m+1$. Every other list has $H\le(m+3)/2$. Indeed, if the final run of ones has length $t>0$, the preceding gap must exceed $t$ by the gap rule. All earlier gaps are at least two. Thus $m\ge2h-1$ for $h$ gaps, which also holds when there are no ones. For $s>3$ use the third moment of the nonconstant lists times $\lfloor(m+3)/2\rfloor^{s-3}$, then add $(m+1)^s$. For $s=5$ improve the bound before adding the constant term. Put $L=\lfloor(m+3)/2\rfloor$ and let $S_j$ sum $H^j$ on nonconstant sets only. Take $a=\lfloor S_2/\max(1,S_1)\rfloor$. For every $0\le x\le L$,
$
\begin{aligned}
x^5&\le x^5+x(L-x)(x-a)^2(x+L+2a)\\
&=(L^2+2aL+3a^2)x^3-2a(L+a)^2x^2+a^2L(L+2a)x.
\end{aligned}
$
Thus the first three moments suffice for a second upper bound. Take the smaller of the two, then add $(m+1)^5$. For the job through $m=1179$, the first bound alone does not fit at 69 lengths. With this improvement the largest bound in that job is $8\,834\,434\,692\,994\,694\,751$.

The script requires the result to be less than $2^{64}$ for each length in a job. It also compares the first two moments with the [previous independent computation](../../compact/charge.tsv).

## Checks

Run from `shape` with GNU C++20 and Python 3.11 or later.

```sh
python3 -B blocks/verify.py --sanitize --jobs 2
python3 -B blocks/verify.py --jobs 4 --save work/blocks
```

The first run checks 109,945 occupied cells and 24,224 signed differences against binary words through length 16. It also tests six choices of a cap on free gaps. The second run builds the height table and executes [the 32 listed jobs](jobs.txt) one at a time. A particular job can be reproduced separately with `--only` followed by its name after `--save work/blocks`.
