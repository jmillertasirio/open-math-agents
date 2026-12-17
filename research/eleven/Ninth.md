# A five-ninths bound for the exceptional set

For each integer $X\ge0$, let $E(X)$ count positive integers at most $X$ which are not the sum of a practical number and an ordinary 11-gonal number. The [Lean proof](Ninth.lean) establishes

$$
E(X)\le 5\cdot10^{18} X^{5/9}.
$$

In particular **at most one in a million** positive integers through $X$ can be exceptions once $X\ge10^{56}$. This is a bound on the entire initial interval. It still allows infinitely many exceptions.

The theorems are `Hendecagonal.Sparse.five_ninths` and `Hendecagonal.Sparse.one_in_a_million`. The integer form, `Hendecagonal.Sparse.Ninth.exceptions9`, raises both sides to the ninth power.

The argument strengthens the [earlier estimate](Sparse.md) in two ways. Longer blocks give a smaller exponent. Recording the two paths together saves a factor of $2^{28}$ in the counting step. We keep the earlier definitions and endpoint blocks, so the proofs can be checked in order.

## Setup

We use the notation of [Sparse.md](Sparse.md). The inputs in a frame satisfy $T\le n\le1001T/1000$. Put $Q=16384$, $L=6455$, $H=6553$. For $T\ge T_0=18L^2(2^{65}3^{11})^2$ we can choose $z=2^a3^b$, with $a\ge1$ and $0\le b\le52$, so that

$$
18L^2z^2\le T,\qquad 1001T\le1000\cdot18H^2z^2.
$$

We follow two roots $x,y$ of the even and odd polynomial congruences. The starting and ending periods after adjoining both short blocks will be denoted by $A=Wr$ and $B=sV$, with $W,s$ powers of two and $r,V$ powers of three. We use $4096\mid s$. This follows from the right block, which leaves at least 15 powers of two.

## A finer grid

Divide the admissible range into subintervals with endpoints $l,h$. The requirements are now

$$
18l^2z^2\le T,\qquad 1001T\le1000\cdot18h^2z^2.
$$

They overlap because $1001l_{\text{next}}^2\le1000h^2$ at each boundary. As long as $a>168$ take $q=2^{168}$ and write $z=tq$. We keep the periods $P_i$ of the earlier argument but halve the cell width to $q/2$. Test the periods $P_i/2^j$ for $j=0,1,2,3$ with the same window rule using $lq,hq$. A failure must pass every one of these tests. The table gives the cost of each block, meaning the number of possible changes in remainder for a given starting cell.

| $l$ | $h$ | Twos traded $d$ | Threes gained $N$ | Certified cost $c$ |
| --- | --- | --- | --- | --- |
| 6455 | 6475 | 149 | 94 | $2^{83}-2^{81}$ |
| 6471 | 6487 | 149 | 94 | $2^{83}-2^{81}$ |
| 6483 | 6504 | 168 | 106 | $2^{93}$ |
| 6500 | 6521 | 168 | 106 | $2^{93}$ |
| 6517 | 6538 | 168 | 106 | $2^{93}$ |
| 6534 | 6553 | 168 | 106 | $2^{93}$ |

The new period is $z'Q$ with $z'=z3^N/2^d$. The inequalities $L3^N\le l2^d$ and $h2^d\le H3^N$ make $z'$ admissible, and $c^9\le2^{5d}$ in every row. The common multiple $t\cdot2^{182}3^{106}$ for each table divides the original root modulus $2^{a+104}3^{a+b+61}$ because the current two-exponent exceeds 168 and the sum of the two exponents never increases.

### Checking the counters

Lean uses 100-bit digits for the path counts. Each row comes with a test that masking every digit down to its low 97 bits leaves the row unchanged. Start at the terminal row. Given this bound on the following row, adding the six shifts uses fewer than $2^{100}$ units per digit. The row can now be masked and checked in turn. This inductive order prevents an overflow from invalidating the test itself. For the 94-step certificate add $2^{81}$ to each starting digit before folding by bitwise OR. The resulting upper bound is $2^{83}$. The [independent calculation](paths.py) uses separate integers and checks each intermediate row as well.

The finer grid works on any interval of width $R$ satisfying $2R\le3z'$ for every admissible scale $z'$. For a block $z'=tq$ we have $R\le3t(q/2)$, so the starting cell $\lfloor\ell/(tq/2)\rfloor+4$ suffices for an interval beginning at $\ell$. Taking $R=z$ for the original scale works, since the ratio of any two admissible scales is at most $3/2$. Each displacement still sends the entire starting interval into a translate of the same width.

## Keeping the endpoint costs

Let the long exchanges stop at $2^u3^v$ with $1\le u\le168$. Write $D=2^{a+14}$ and $J=2^{u+14}$. The product $c$ of their costs satisfies $c^9 J^5\le D^5$.

Prepend the short left block of the [earlier proof](Sparse.md) with cost $p$. Its inequality was $p^{12}r^5D^7\le2^{80}W^7$. Since $A=Wr\le2zQ\le2^{84}D$, cubing that inequality and multiplying by $r$ gives

$$
(p^9r^4D^5)^4D\le2^{240}W^{20}A
\le2^{324}W^{20}D.
$$

Hence $p^9r^4D^5\le2^{81}W^5$. On the right, first finish the earlier exchanges until the two-exponent is at most 84, then use the earlier short right block. Write $f$ for their combined cost. The previous estimate gives $f^{12}s^{12}\le2^{155}J^7$. Cubing and using $J\le2^{182}$ shows $f^9s^9\le2^{162}J^5$.

Putting $C=pcf$ and multiplying all three bounds gives

$$
(rsC)^9\le2^{243}A^5.
$$

This governs changes from any interval of width $R$. To exploit the bound, we must count the two possible changes without losing two factors for the number of cells.

## A shorter encoding

Write $x_0=x\bmod A$, $x_1=x\bmod B$, and likewise for $y$. As in the earlier proof,

$$
9(x_0+y_0)+1\equiv0\pmod W,\qquad
2(x_1+B-y_1)\equiv1\pmod V.
$$

Also $A\le32768R$ and $8192R<B$. Indeed $A\le2zQ$, and $B\ge y_*Q$ for some admissible final scale $y_*$ with $2z\le3y_*$. The following six entries distinguish the failures in the frame.

| Entry | Number of possibilities at most |
| --- | --- |
| $\lfloor x_0/R\rfloor$ | $32768$ |
| $\lfloor(x_0+y_0)/W\rfloor$ | $2r$ |
| Index of $x_1-x_0$ in its interval's list of changes | $C$ |
| Index of $y_1-y_0$ in its interval's list of changes | $C$ |
| $\lfloor(x_1+B-y_1)/V\rfloor\bmod(s/4096)$ | $s/4096$ |
| $\lfloor(n-T)/(WV)\rfloor$ | $rs/256$ |

The second entry and the first congruence recover the exact sum $S=x_0+y_0$. The first entry supplies an interval $[\ell,\ell+R]$ for $x_0$. Consequently we also know an interval of width $R$ for $y_0$, starting at $\max(0,S-\ell-R)$. Each of the next two indices now refers to a known list. Lean uses a bijection of that finite set with an initial segment of the natural numbers.

After recovering the changes, $x_1$ and $y_1$ each lie in known intervals of width $R$. Thus $x_1+B-y_1$ lies in an interval of width $2R$. Entry five and the second congruence determine it modulo $B/4096$, which is greater than $2R$. This recovers the exact final difference. The sum, difference, changes and last quotient now determine $n$ as [before](Sparse.md). For the last range we use $T\le3AB$, so $256(n-T)<AB$.

If there are $m$ failures, multiplication of the six counts gives

$$
16m\le(rsC)^2.
$$

The earlier count paid $2^{24}(rsC)^2$. Saving the two independent cell choices is what makes a substantially smaller uniform constant possible.

## The intermediate range

Let $T_1=18\cdot3260^2\cdot(2^{56})^2$. When $T_1\le T<T_0$, choose the largest $u$ with $18\cdot3260^2\cdot(2^u)^2\le T$. Then $56\le u\le83$ and the scale $R=2^u$ fits the wider interval $[3260,6553]$ in the sense above.

One 35-step block with $q=2^{55}$ works here. The seven overlapping bands have endpoints

$$
(3260,3600),\ (3598,3970),\ (3967,4400),\ (4397,4850),\quad
(4847,5400),\ (5397,5960),\ (5957,6553).
$$

The same 100-bit verification gives $C=2^{39}$ in every band. Use $A=W=2^{u+14}$, $r=1$, $s=2^{u-55+14}$ and $B=s3^{35}\ge A$. The root modulus is $2^{u-55+182}3^{106}$. The six-entry count still applies. Here $(rsC)^9\le 2^{244}A^5$ is equivalent to $4u\le332$.

## Assembly

Throughout both ranges $A^2\le2T$. With $V_0=25\cdot10^{14}$ the frame bound is

$$
16^9m^9\le(rsC)^{18}\le2^{488}A^{10}\le2^{493}T^5
\le16^9V_0^9T^5.
$$

Use $Y=\lfloor1000X/1001\rfloor$. For $Y+1\ge T_1$ apply this bound to the frame starting at $Y+1$ and induction below it. Since $2000^9\cdot1000^5\le1999^9\cdot1001^5$, the sum costs a factor of 2000. If $Y+1<T_1$, then $X\le11T_1/10$ and the trivial estimate $E(X)\le X$ suffices, as $\lfloor11T_1/10\rfloor^4\le(2000V_0)^9$. This proves the stated bound with $2000V_0=5\cdot10^{18}$.

Finally $(10^6\cdot5\cdot10^{18})^9\le(10^{56})^4$. Multiplying the integer bound by $(10^6)^9$ gives the one-in-a-million result.
