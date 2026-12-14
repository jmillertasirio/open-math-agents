# Computing the sum of border signs

For $B$ a border set at length $m$, let $\sigma(B)=\sum_{v\in B}(-1)^v$ and let $h(B)$ be its number of proper borders, including 0 when $m>0$. Alongside the [ordinary count](README.md) $C(m,S)$ compute

$$W(m,S)=\sum_{B\supseteq S}\sigma(B).$$

This makes it possible to recover the [parity statistic](../shape/Asymptotics.md) through the full length of the table. The algorithm uses two numbers per cell and the same states as the ordinary count.

| Column of [charge.tsv](charge.tsv) | Meaning |
|---|---|
| `n`, `a` | Length $m$, count $A(m)$ |
| `full` | $\sum_B\sigma(B)$ |
| `proper` | $\sum_B\sigma(B)-(-1)^m A(m)$ |
| `height` | $\sum_B h(B)$ |
| `h_full` | $\sum_B h(B)\sigma(B)$ |
| `square` | $\sum_B\sigma(B)^2$ |

At length 7,680 the number of period sets is 117,894,550,523,555,994 and the sum on proper borders is 54,104,859,354,642,757. The full and proper sums extend to 7680. The final three columns extend to 3840, with dashes thereafter. For those columns use the single-mark rows. Indeed

$$\sum_B h(B)\sigma(B)=\sum_{v<m} W(m,\{v\}),\qquad
\sum_B\sigma(B)^2=\sum_{v\le m}(-1)^v W(m,\{v\}).$$

The program checks the first moment by summing ordinary counts over the same single marks with signs.

## Contracting a forced period

Put $\epsilon_m=(-1)^m$. The mark reductions by gcd in the [counting algorithm](README.md) preserve the underlying family of words, so they preserve every weight here. When all other marks $T$ are less than the forced period $p\le m/2$, write

$$m=(e+1)p+x,\quad x<p,\quad y=p+x.$$

The contraction bijection keeps exactly the borders at most $y$. The least positive period $u$ of the original word divides $p$, since both periods are at most $m/2$. Every period $i<ep$ is a multiple of $u$, by taking the gcd with $u$ and using $i+u\le m$. Conversely all those multiples occur. Thus the missing signs are from borders $m-ju$ for $0\le j<ep/u$. Their sum is $\epsilon_m\delta(p,u)$ where

$$\delta(p,u)=\begin{cases}
 ep/u & u\ \text{even},\\
 (ep/u)\bmod 2 & u\ \text{odd}.
\end{cases}$$

Write $C_v$ for the count with period $v$ and the other marks fixed. Write $C^*_u$ for the count with **least** period $u$ and those same marks. For $v\le m/2$ we have $C_v=\sum_{u\mid v} C^*_u$.

For odd $p$ add $\epsilon_m(e\bmod2)C_p$ to the contracted weight. For even $p$ add

$$\epsilon_m e\sum_{v\mid p} (-1)^v\varphi(p/v) C_v.$$

Indeed the sum of the coefficients over $u\mid v\mid p$ equals $p/u$ for even $u$ by the divisor sum for the totient. For odd $u$ it is zero. Pair the even and odd $v$ by odd part, writing $2^a$ for the exact power of two in $p$. The odd $v$ gives the factor $\varphi(2^a)$ with negative sign, and the even $v$ give the positive factor $\sum_{j=0}^{a-1}\varphi(2^j)=2^{a-1}=\varphi(2^a)$.

## The grouped recurrence

The free contribution for a longest proper border $j<m/2$ is the pair

$$(C(j,S),\ W(j,S)+\epsilon_m C(j,S)).$$

For $1\le d\le m/2$ the weight $w_d=M(\lfloor m/(2d)\rfloor)$ from (1) in the [counting note](README.md) works also with signs. On each individual set with least period $u\le m/2$, the weights on multiples of $u$ sum to one. We need to accumulate the signs removed when contracting $d>b$, with $b$ the largest mark. It is important to account for this before using a zero $w_d$ to skip a lookup.

Here let $C_t$ and $C_u^*$ use all the marks $S$. For $z\le\lfloor m/2\rfloor$ put

$$B(z,u)=\sum_{1\le j\le z/u} w_{ju}\delta(ju,u),\qquad
K(t)=\sum_{i\le m/(2t)}\mu(i)B(\lfloor m/2\rfloor,it).$$

The $\delta$ in each summand uses $e=\lfloor m/(ju)\rfloor-1$. In particular its even-$u$ expression is $j(\lfloor m/(ju)\rfloor-1)$. Its odd-$u$ expression is one exactly for odd $j$ and even $\lfloor m/(ju)\rfloor$. Hence $K(t)$ depends only on $\lfloor m/t\rfloor$ and the parity of $t$. Inverting $C_v=\sum_{u\mid v}C^*_u$ gives the total correction, apart from the factor $\epsilon_m$, as

$$\begin{aligned}
\sum_u \big(B(\lfloor m/2\rfloor,u)-B(b,u)\big)C^*_u
 &= \sum_{t\le m/2} K(t) C_t
 -\sum_{\substack{u\le b\\u\mid m-b}} B(b,u) C^*_u .
\end{aligned}$$

In the last sum, any least period $u\le b$ has to divide $m-b$, by subtraction. This identity gives the two loops.

* **Large periods.** For $d>b$ put $y=d+(m\bmod d)$, $S'=S\cup\{m\bmod d\}$. Add $w_d$ times the pair at $(y,S')$, and $\epsilon_m K(d) C(y,S')$ to the signed component. Even when $w_d=0$, $K(d)$ can be nonzero. At quotient two $K(d)=1$, and at quotient three it is two for even $d$ and zero for odd $d$.
* **Small periods.** Group $d\le b$ by $g=\gcd(m-b,d)$. In decreasing divisor order start with
  $$\left(\sum_{j\le b/g} w_{gj},\quad
    \sum_{j\le b/g} K(gj)-B(b,g)\right).$$
  Subtract the finished pairs for strict multiples of $g$ dividing $m-b$ and at most $b$. For the resulting $(w,f)$ add $w$ times the entire pair with period $g$ and marks $S$ and add $\epsilon_m f C_g$ to the signed component. The period $g$ already forces the mark $b$. The subtraction implements the grouping for $w,K$ and simultaneously expresses the least-period subtraction in terms of ordinary period counts.

The extra lookups in a forced contraction involve only divisors of its period, hence need no larger budget than that contraction. The code uses the $5/8$ cutoff proved in the [counting note](README.md). Counts and sums have checked 64-bit storage or checked 32-bit storage for deeper rows at low budget. Coefficients are checked before conversion. With at most $N$ terms per summation, 32-bit coefficients and 64-bit inputs, the signed 128-bit accumulators have ample room.

## Verification

Run from this directory with the ordinary tables in place.

```sh
python3 check_weights.py --only-files
python3 check_weights.py --sanitize
```

The file test compares every ordinary count and checks all the available overlaps with `starts.tsv` and the independent [gap census](../shape/census.tsv). The second command compiles again, compares 71 different sizes and tests all 15,608 intermediate pairs at $N=201$ by an independent procedure. It computes $\sum_{v=0}^m (-1)^v C(m,S\cup\{v\})$ using the original Python recurrence for each entry. For 356 small states there is also a direct enumeration of all binary words. Dense and blocked runs must agree exactly.

```sh
g++ -std=c++20 -O3 -march=native -fopenmp weighted.cpp -o weighted
OMP_NUM_THREADS=6 ./weighted 7680 --borders weights.txt > new-charge.tsv
cmp charge.tsv new-charge.tsv
```

This took about 141 minutes and 33.4 GiB of resident memory on the test machine. The optional `--borders FILE` writes a length followed by count and full sign sum for each required border in increasing order, starting with zero. The results are finite computations. They do not by themselves give a sign theorem at larger lengths.

To compare every count with the ordinary algorithm, generate its border file with `OMP_NUM_THREADS=6 ./compact 8192 --shape new-starts.tsv --borders counts.txt > new-results.tsv`. Then run

```sh
python3 check_weights.py --only-files --compare-marks counts.txt weights.txt
```

All 7,378,561 single-mark counts agreed in the overlap, including the empty and full marks. The sums of both components also matched all the corresponding columns of `charge.tsv`.
