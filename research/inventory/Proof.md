# A bound on intervals with one new label per step

## Counting visits

Write $S_i$ for the distinct labels, $N_i=|S_i|$, $C_i(x)$ for the count of $x$ and $M_i=\max_x C_i(x)$. Let $H_i(x)$ count the labels $y\in S_i$ with $C_i(y)=x$. The segment formula is

$$
C_{i+1}(x)=C_i(x)+[x\in S_i]+H_i(x).
$$

Call $C_i(y)=x$ with $y\in S_i$ a visit by $y$ to $x$ at time $i$. It writes $x$ in stage $i+1$. Each active row grows strictly, so it visits a particular target at most once. Let $V_b(x)$ be the set of visitors to $x$ at times less than $b$. For $a\le b$,

$$
C_b(x)\le C_a(x)+b-a+|V_b(x)|.
$$

If $x$ first enters at $i+1$, then $C_b(x)=b-i-1+|V_b(x)|$ for $b\ge i+1$.

Suppose $1\in S_a$ and every label is positive and below $M_a$. These conditions persist. The maximum rises strictly and its old value always enters as a new label, so $N_{i+1}\ge N_i+1$ and $M_i>N_i$ from $a$ onward. See [Fold](Fold.lean), [Growth](Growth.lean) and [Reports](Reports.lean).

## A finite comparison

Fix $b\ge a$ and $u$ with $N_b\le b-a+u$. A row active at $a$ visits $b-a$ distinct targets before $b$, missing at most $u$ members of $S_b$.

Suppose $y$ enters at $i+1$, with $a\le i<b$. If $x\in S_a$ visits $y$ at $j<b$, then $j\le i+u$. Indeed, the $j-a+1$ outputs of $x$ from time $a$ through $j$ are at most $y\le M_i$. They are disjoint from the $b-i-1$ later record values $M_{i+1},\ldots,M_{b-1}$. The two sets fit into $S_b$.

Choose a set $F$ of more than $u$ targets, all less than $N_a+u$. If every member of $S_a$ visits $y$ before $b$, all those visits have occurred by time $i+u$. So $C_{i+1+u}(y)\ge N_a+u$. The row of $y$ had only $u$ earlier opportunities to visit targets. It cannot visit all of $F$.

Each new row therefore accounts for at least one missed visit in one direction or the other. Taking a union bound gives the inequality in [Delay](Delay.lean)

$$
N_b-N_a\le N_a u+\sum_{x\in F}\bigl(N_b-|V_b(x)|\bigr).
$$

There is a separate useful observation. If $x\in S_a$, $y\in S_i$, $a,i\le b$ and $b-i>N_b-(b-a)$, then $C_i(y)\le C_b(x)$. Otherwise all $b-i$ outputs from row $y$ starting at $i$ would be missed by row $x$ in the interval $[a,b)$. See [Span](Span.lean).

## The unique maximum

Suppose each transition from $a$ through $b-1$ adds exactly one label. Write $n=N_a$, $L=b-a$ and assume $M_a<2n$. Thus $N_b=n+L$ and $u=n$ works. The new labels are exactly the consecutive *records* $M_i$ in time order. Their numerical values might have gaps.

First suppose $M_i$ is attained by a unique row at every such step. The new label $M_i$ enters with count 1. Thus row 1 grows by at least two from stage $i+1$ to $i+2$.

For $L\ge n+3$, take $F=S_{a+1}$, of size $n+1$ and maximum $M_a<2n$. Every $x\in F$ has $C_b(x)\ge C_{b-n-2}(1)$ by the observation above with initial time $a+1$. This gives

$$
C_b(x)\ge 2L-2n-5,\qquad
N_b-|V_b(x)|\le 5n+4.
$$

The second estimate uses $C_b(x)\le M_a+L+|V_b(x)|$. The finite comparison now implies

$$
L\le n^2+(n+1)(5n+4)\le6(n+1)^2.
$$

The last bound also holds for $L<n+3$. This is [Fast](Fast.lean).

## The tied maximum

At consecutive steps with only one new label, a leader stays a leader. Its next count exceeds the old maximum, and the only such value it can report is the next maximum. Consequently a tie at $r$ persists through the remaining steps. The newborn then has count at least two. All previously active rows have counts at least two as well, so the count of 1 rises by exactly one at a time starting at stage $r+1$.

For $r<i$ and $i+n+2<b$, row 1 has reached $M_i$ by stage $j=i+n+1$, by the observation in [Span](Span.lean) with terminal time $j$. Since it started this consecutive run no higher than $M_i$, it reports $M_i+1$ by time $j+1$. That value is in $S_b$. Hence $M_{i+1}=M_i+1$ as a gap between these two records could never be filled during this interval. See [Straight](Straight.lean).

## Exact decrease

Define an integer

$$
E_i=M_i+\sum_{x\in S_i}(M_i-2-x)(M_i-C_i(x)).
$$

Only $x=M_i-1$ can make a negative contribution. Its deficit is at most $M_i$, so $0\le E_i\le M_i+N_i M_i^2$.

If $M$ and $N$ both advance by one, each old deficit falls by $H_i(x)$. The weight of each old row rises by one, while the newborn $M_i$ has weight $-1$. Summing the updates and grouping the visits by source gives

$$
\begin{aligned}
E_{i+1}-E_i
&=-M_i+\sum_{x\in S_i}(M_i-C_i(x))
-\sum_{x\in S_{i+1}}(M_i-1-x)H_i(x)\\
&=-M_i+\sum_{x\in S_i}(M_i-C_i(x))
-\sum_{y\in S_i}(M_i-1-C_i(y))\\
&=N_i-M_i.
\end{aligned}
$$

This is strictly negative. The exact amount matters for the power of $n$ in the final estimate. See [Energy](Energy.lean).

## Combining the bounds

A first tie $r$ must occur by $a+6(n+1)^2$ if the interval lasts longer. Write $d=r+1-a$, $k=N_{r+1}=n+d$, $m=M_{r+1}$. The bound on $C_b(x)$ applied at $r+1$ gives $m\le2n+d+k\le3k$. The earlier growth of row 1 gives $2d\le m+1$.

Leave aside the last $n+2$ steps. Starting at $r+1$, the remaining stretch has length $t$ and satisfies

$$
t(m-k)\le m+k m^2\le12 k^3.
$$

We have $k\le8(n+1)^2$. When $k\le4(n+1)$, use $m-k\ge1$. Otherwise $m-k\ge k/2$. Both cases give $t\le2304(n+1)^4$. Adding $d$ and the excluded tail, even if it consumes the whole remainder, gives the claimed $2320(n+1)^4$. See [Slow](Slow.lean) and [Bounded](Bounded.lean).

## Iteration and the starting value

Suppose $N_a\ge a+g$ with $g>M_0$. For any later stage $i$ we have $N_i\ge i+g$ and $M_i\le M_0+i+N_i<2N_i$. We may use the waiting bound at every later stage. If the surplus already exceeds $g$, keep the same stage. Otherwise apply the bound to find $j$ with

$$
N_j\ge j+g+1,\qquad j+g+2\le4096(a+g+1)^4.
$$

Since $4096=16^3$, iteration gives

$$
(16(a+g+1))^{4^k}\le16t\quad\Longrightarrow\quad N_t\ge t+g+k.
$$

For a positive singleton $p$ the maximum exceeds $i$ at every stage $i$. A record can already be present only if it equals $p$, so at most one record is lost. For $p\ge12$ the first seven steps have the same counts up to renaming, since all earlier maxima are at most 11. They give $N_7=11$. For $1\le p<12$ direct computation gives $N_8\ge10$ and $M_8>p$. It follows that $a=\max(8,p)$ and $g=2$ suffice in all cases. For starts 1 through 5 a second direct check gives $N_{16}\ge28$, so $a=16$ and $g=12$ also work. See [Scale](Scale.lean), [Rename](Rename.lean), [Singleton](Singleton.lean) and [Results](Results.lean).
