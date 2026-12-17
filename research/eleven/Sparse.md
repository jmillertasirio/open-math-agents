# How many exceptions can remain?

This page proves the initial estimate and develops the tools used in the [stronger five-ninths bound](Ninth.md).

Let $U(k)=k(9k-7)/2$, with $k$ a nonnegative integer. Write $E(X)$ for the number of positive integers at most $X$ that have no representation as a positive practical number plus $U(k)$.

**Theorem.** For every integer $X\ge0$,

$$
E(X)\le 10^{23} X^{7/12}.
$$

In particular $E(X)/X\to0$. An infinite exceptional set is still possible. The bound improves on $E(X)\le X$ for $X>10^{55.2}$. For example it gives $E(10^{120})\le10^{93}$. The [finite computation](Finite.md) and [residue count](Count.lean) give much more information for smaller inputs.

The proof is in [Sparse.lean](Sparse.lean), in the namespace `Hendecagonal.Sparse`. Its final theorems are `exceptional_bound` (integer powers), `quantitative` (real powers) and `density_zero`. All finite inequalities used in the proof are checked in Lean. The optional [Python program](paths.py) repeats the arithmetic with ordinary arrays of integers.

In a 27 November 2026 note on [the problem](https://lefttosolve.com/p/oeis-a373615), @eliayousf reported a density-zero restriction using smooth moduli. The proof here gives an explicit rate using path counts and paired roots. See [Scope.md](Scope.md) for the earlier window arguments.

## Main idea

For each hypothetical exception we follow two sequences of remainders as we trade powers of two for powers of three. Each sequence has few possible changes of remainder. A congruence at one end fixes a sum, and a congruence at the other end fixes a difference. Taken together, these constraints allow us to reconstruct the input from the changes and three short integer labels.

We count even the integers that might have representations but fail the sufficient prime-chain test from [Hendecagonal.lean](Hendecagonal.lean). Every actual exception fails this test by [Listed.lean](Listed.lean).

## Two polynomial roots

Use $F(x)=U(2x)=18x^2-7x$ and $G(y)=U(2y+1)=18y^2+11y+1$. For any modulus $M=2^a3^b$, we can choose $x,y$ with

$$
F(x)\equiv G(y)\equiv n\pmod M,
\qquad 9(x+y)+1\equiv0\pmod{2^a},
\qquad 2y+1\equiv2x\pmod{3^b}.
$$

Indeed $F$ permutes residues, since $18(x+x')-7$ is a unit modulo $M$. The two linear equations for $y$ now have a simultaneous solution and

$$
G(y)-F(x)=(2y+1-2x)(9(x+y)+1).
$$

We can reduce the last two equations to smaller powers as needed. See `find_pair`.

## A window a failure must avoid

We count failures in a short interval $T\le n\le1001T/1000$. Put

$$
Q=2^{14},\qquad L=\lfloor394Q/1000\rfloor=6455,\qquad H=\lfloor2Q/5\rfloor=6553.
$$

Call a scale $z$ admissible when $18L^2z^2\le T$ and $1001T\le1000\cdot18H^2z^2$. The scales we use are $2^a3^b$ with $a\ge1$. In a block write $z=tq$ with $t$ even. Set $R=\lfloor x/t\rfloor$ or $\lfloor y/t\rfloor$ and take a smooth period $m$ made of twos and threes, with $tm\mid M$.

For $h=R\bmod m$ the following inequalities suffice for success, where $\sigma$ is the sum of positive divisors.

$$
h<Lq,\qquad
18(Hq)^2\le \lfloor m\sigma(2m)/2\rfloor+F(h).
$$

To see this, take $v=x\bmod(tm)$ in the even case or $v=y\bmod(tm)$ in the odd case. Thus $th\le v<t(h+1)$. The corresponding polygonal value $P=F(v)$ or $G(v)$ satisfies $t^2F(h)\le P<18t^2(h+1)^2\le n$. The positive integer $(n-P)/(tm)$ is at most $t\sigma(2m)/2\le \sigma(tm)$. The prime-chain multiplication lemma applies since $tm$ is even and smooth. This is the `window` lemma from the [earlier proof](Proof.md).

## A block of exchanges

For each of the finite choices of $q,N$ below, take $P_i=2^{e_i}3^i$ for $0\le i\le N$. Choose the least $e_i\ge0$ giving $P_i\ge(251/256)Qq$. The actual periods for the original coordinates are $tP_i$. Work in the scaled coordinate $R$ and set $r_i=R\bmod P_i$.

For each $i$ test all six periods $m=P_i/2^j$, $0\le j\le5$. Lean checks divisibility, the adjacent-period relations and every window inequality in `Safe`. The universal auxiliary modulus $2^{104}3^{61}$ is a multiple of all these $m$. To choose the lower end of the window, put $D=18(Hq)^2-\lfloor m\sigma(2m)/2\rfloor$. Take $h_0=0$ if $D\le0$ and $h_0=\lfloor\sqrt{D/18}\rfloor+2$ otherwise. The checked inequality is $F(h_0)\ge D$.

A failure must avoid each interval

$$
[vm+h_0,\,vm+\min(m,Lq)),\qquad 0\le v<2^j
$$

in the variable $r_i$. At adjacent periods put $g=P_{i+1}/3$. Then $g\mid P_i$ and $P_i\le4g$, so $r_{i+1}-r_i=dg$ for $d\in\{-3,-2,-1,0,1,2\}$.

### Counting allowed paths

Represent $r_i$ by any integer cell $k$ with

$$
r_i\le kq\le r_i+(i+4)q.
$$

Advancing the cell by $\lceil dg/q\rceil$ preserves the inequalities at the next step. Remove a cell only if all possible remainders in it are covered by a window. Specifically for an interval $[l,u)$ above remove

$$
k_{\min}\le k<\lfloor u/q\rfloor,\qquad
k_{\min}=\begin{cases}0&l=0,\\ \lfloor l/q\rfloor+i+5&l>0.\end{cases}
$$

This deliberately allows extra paths at the edges. The terminal row has value one in each remaining cell and zero elsewhere. Going backwards, sum the six successor entries for every remaining cell. Count an out-of-range entry as zero. These counts bound the number of possible total changes $r_N-r_0$ from each starting cell. Multiplication by $t$ gives the actual change for $x$ or $y$ since the remainder modulo $t$ never changes.

Lean packs the rows into base $2^{161}$ digits and uses shifts, masks and addition. The bound $2\cdot8^N<2^{161}$ and the proved digit identities prevent interference between digits. Folding all $2^{16}$ entries with bitwise OR gives an upper bound on every entry. For $N=41$ add $2^{35}$ to each entry before folding. The OR is below $2^{38}$, so the original entries are bounded by $2^{38}-2^{35}$. The independently computed maxima are shown below.

| Powers of two traded | Powers of three gained | Maximum paths in one cell | Certified bound |
| --- | --- | --- | --- |
| 84 | 53 | 416,961,534,396,993 | $2^{49}$ |
| 65 | 41 | 225,335,788,460 | $2^{38}-2^{35}$ |

## From one block to an entire path

At the start of a block take the initial remainder in any interval $[\ell,\ell+R_0]$ with $R_0\le 2z'$ for every admissible scale $z'$. The cell $k=\lfloor\ell/(tq)\rfloor+3$ works simultaneously for the whole interval. For each possible change in remainder the output lies in a translate of the same interval. Thus we can multiply the displacement bounds for successive blocks, paying for the grid only at the very start. This is `Controls.trans`.

For $T\ge T_0=18L^2(2^{65}3^{11})^2$ there is always an admissible $z=2^a3^b$ with $a\ge1$ and $0\le b\le52$. Order the 53 such scales in $[2^{65}3^{11},2^{66}3^{11})$, then append the doubled first scale. Lean verifies overlap of the intervals for $T$ at each consecutive pair. Doubling the scales multiplies those intervals by four, giving all $T\ge T_0$.

While $a>84$, take $q=2^{84}$ and $t=z/q$. The two rows in the table change $z$ by factors $3^{53}/2^{84}>1$ and $3^{41}/2^{65}<1$ respectively. At least one new scale is admissible because

$$
1001(L3^{53})^2\le1000(H2^{19}3^{41})^2.
$$

The actual endpoints are $zQ$ and $z'Q$. In either row, with $r$ twos traded and displacement bound $c$, we have $c^{12}\le2^{7r}$. On reaching $z_f=2^u3^v$ with $1\le u\le84$ the total core cost $c$ therefore satisfies $c^{12}\le2^{7(a-u)}$. Use $M=2^{a+104}3^{a+b+61}$ throughout, with the original $a,b$. At each exchange the exponent of two and the sum of both exponents decrease, so this supplies every required modulus.

### The two ends

Two short extra blocks keep the numerical constant small. They use the same checked windows, grid and displacement calculation. A left block of length $k$ with $q=3^k$ ends at $zQ$. A right block of length $N$ with $q=2^k$ starts at $z_f Q$.

| Initial $b$ | Left $k$ | Left cost $p$ | Final $u$ | Right $k$ | Right $N$ | Right cost $f$ |
| --- | --- | --- | --- | --- | --- | --- |
| 0–10 | 0 | 1 | 1–17 | 0 | 0 | 1 |
| 11–20 | 11 | $2^{11}$ | 18–31 | 17 | 11 | $2^{11}$ |
| 21–30 | 21 | $2^{20}$ | 32–45 | 31 | 20 | $2^{19}$ |
| 31–41 | 31 | $2^{29}$ | 46–60 | 45 | 29 | $2^{27}$ |
| 42–52 | 42 | $2^{39}$ | 61–74 | 60 | 38 | $2^{36}$ |
| | | | 75–84 | 68 | 43 | $2^{40}$ |

Choose the left and right rows independently. Write the new endpoint periods as $A=Wr$ and $B=sV$ with $W,s$ powers of two and $V,r$ powers of three. Here $r=3^{b-k}$ using the left $k$, and $s=2^{u-k+14}$ using the right $k$. In particular $256\mid s$. The checked rows give $zQ\le A\le2zQ$, $z_f Q\le B$, $WV\mid M$ and

$$
p^{12}r^5(2^{a+14})^7\le 2^{80} W^7,\qquad
f^{12}s^{12}\le2^{155}(2^{u+14})^7.
$$

Multiplying and using the core bound, we get

$$
(rs\,p c f)^{12}\le2^{235}A^7.
$$

The starting remainder modulo $A$ fits into $32768$ cells of width $z$, since $A\le 2Qz$. Every admissible scale is at least $z/2$. Thus this width is allowed in every block, and at most $32768\,p c f$ distinct displacements arise for either root, over **all** failures in the interval.

## Reconstructing the number

Write $x_0=x\bmod A$, $x_1=x\bmod B$, and similarly for $y$. Label the input by

$$
\left(
x_1-x_0,\ y_1-y_0,\
\left\lfloor\frac{x_0+y_0}{W}\right\rfloor,\
\left\lfloor\frac{x_1+B-y_1}{V}\right\rfloor,\
\left\lfloor\frac{n-T}{WV}\right\rfloor
\right).
$$

The two linear congruences determine $x_0+y_0$ modulo $W$ and $x_1+B-y_1$ modulo $V$, since 9 and 2 are invertible in the respective moduli. The middle two quotients recover the exact sum and difference. The displacements now give $x_0$ and $x_1$ uniquely. Thus $F(x)$ determines $n$ modulo $W$ and $V$, hence modulo $WV$. The last quotient determines $n$ exactly. This proves injectivity even when we choose an arbitrary available pair for each failure.

The middle two quotients have at most $2r$ and $2s$ possibilities respectively. Admissibility gives $T\le3A^2$ and $T\le3B^2$, so $256(n-T)<AB$. The last quotient has at most $rs/256$ possibilities. For the number $m$ of failures in this interval we have

$$
m\le (32768\,p c f)^2(2r)(2s)(rs/256)
=2^{24}(rs\,p c f)^2.
$$

Since $A^2\le2T$ this gives

$$
m^{12}\le2^{288+470+7} T^7\le(5\cdot10^{19})^{12}T^7.
$$

## Summing the intervals

Put $Y=\lfloor1000 X/1001\rfloor$. If $Y+1\ge T_0$, the last interval from $Y+1$ through $X$ has the preceding bound. Apply induction up to $Y$. The factor 2000 pays for summing these intervals, since

$$
2000^{12}\cdot 1000^7\le1999^{12}\cdot1001^7.
$$

Thus the initial interval contributes at most $1999/2000$ of the claimed bound, and the last interval contributes at most $1/2000$.

If $Y+1<T_0$ then $X\le11T_0/10$. From the [exact residue count](Count.lean) the number of failures through $X$ is at most

$$
105712+1352340\bigl(\lfloor X/37182145\rfloor+1\bigr).
$$

For $X>10^{10}$ this is at most $X/26$. The remaining comparison is $(11T_0/10)^5\le(26\cdot10^{23})^{12}$, with the left argument rounded down. For $X\le10^{10}$ the result follows immediately. This completes the proof for every $X$.
