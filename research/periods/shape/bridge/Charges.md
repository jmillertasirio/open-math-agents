# Two lower bounds for cumulative signs

Use $\epsilon_v=(-1)^v$, $\sigma(L)=\sum_{v\in B_L}\epsilon_v$, $P_+=\sigma$, $P_-=1-\sigma$, and $\eta=1,-1$ respectively. The quantities needed here are
$$C_\eta(N)=\sum_{|L|\le N}P_\eta(L),\qquad
F_\eta(N)=\sum_{j=0}^{N-1} C_\eta(\lfloor j/2\rfloor).$$
In $F_\eta$ a free extension counts only the older signs, with the constant 1 included for the minus side. Write $T_s(x)=\sum_{|L|\le x} H^s$, with $H=h+1$, and $T=T_0$. For $N\ge1$ write $P(N)=\Phi(N+2)$.

[Charges.cpp](Charges.cpp) uses [the finite signed induction](../discrete/Finite.md) for the exact values through 7,680, upper bounds on marked counts and losses, and the propagation of a lower bound on $C_\eta/P$. We give a second way to bound $F_\eta-C_\eta$. The implementation can take the smaller of the old and new upper bounds. The [output](charges.tsv) reports minima of the resulting lower bounds on $C_\eta/P$, rounded down in millionths.

## 1. Signed marks with a moving endpoint

Define $Z(c;a,w)(X)$ as the sum over lists and one border $u$ of
$$P_\eta(L)+\eta w\epsilon_u\qquad\text{when }cm-au\le cX.$$
Here $m=|L|$, $c>a>0$ and $w$ is 1 or 2. The pair version $Z_2(c;a,b)(X)$ sums over two independent borders $u,v$ with $cm-au-bv\le cX$, $c>a+b$, giving
$$P_\eta(L)+\eta(\epsilon_u+\epsilon_v).$$
All endpoints $X$ may be real. Negative arguments give zero. Put
$$I Z(x)=\sum_{y=1}^{\lfloor x\rfloor} Z((x-y)/2).$$
In a displayed expression $I Z(c;a,w)(x)$ applies this operator to the function with parameters $c,a,w$.

### Exact part and cell convention

Use the [conditional weighted counts](../../compact/Weighted.md) at lengths through 3,840 for singles and 1,024 for pairs. For the latter [Pairs.cpp](Pairs.cpp) queries the same recurrence with budget 4,096. At each $m$ the arrays give the number and sum of $\sigma$ for lists containing the required borders. To get the forced part, including the empty list, subtract free extensions. For a free extension of an old list of length $l<m/2$, discard every requirement at $m$ and impose the other borders at $l$. The extension adds $\epsilon_m$ to $\sigma$. [Samples.cpp](Samples.cpp) checks the pair counts against the single counts by summing one coordinate with its sign. It groups the pair charges by $ru+v$ for $a=rb$ and $r=2,3,4$.

For a **half-open** real cell $[M,N)$ use every exact group already present at $M$. For each group entering strictly inside the cell include the negative part of its charge, meaning the smaller of that number and zero. Groups starting at $N$ enter the next cell. The code uses signed 128-bit totals.

For $IZ(x)$, writing $\theta=x-\lfloor x\rfloor$, the summands have arguments $(j+\theta)/2$ for $0\le j<\lfloor x\rfloor$. On each grid interval of such indices use the minimum lower bound among all half-open cells intersected after halving. Store a prefix sum with that constant slope. For $\lfloor x\rfloor$ in an interval one may take the minimum over all grid points from the lower endpoint rounded down through the upper endpoint rounded up, because each segment is affine. This rule allows either sign of the slope. The code checks that all these prefixes have been computed and that the contributing cells precede the one being priced.

### Outside the exact table

Use $L_\eta=\max(0,1/2-P_\eta)$ and the age arrays of [the earlier induction](../discrete/Finite.md). Their basis at age $r$ is $\binom{h-r}j$. Use the age convention of **that induction** here, including its small base. Bound a negative charge by $L_\eta+w-1/2$ for singles and by $L_\eta+3/2$ for pairs.

Write $f_0,\ldots,f_7=2,3,5,8,13,21,34,55$. Allow normalized border sizes $2/f_i$ for $i=0,\ldots,r$, plus a uniform interval from 0 to $2/f_r$ of mass $h-r$. This gives upper sums for increasing functions of the border, by the suffix rank argument. For singles split the interval in 20 parts and use the larger end of each. For pairs use six parts independently in each coordinate, allowing repetitions. A uniform weight in both coordinates uses
$$(h-r)^2=\binom{h-r}{1}+2\binom{h-r}{2}.$$
For upper border ratios $\alpha,\beta$, count through $cN/(c-a\alpha-b\beta)$, omitting the second term for singles. Skip this term if the integer cutoff is within the exact table. Otherwise one may include earlier lengths again in the nonnegative loss. Apply this method either to all lists or only to forced ones.

## 2. Recurrences for $Z$

At a nonterminal recursion level outside the exact range, use the preceding method for forced lists. Add the free contribution as follows. Let $s$ denote the total coefficient on the one or two marked borders, $j$ the number of marks and $W$ the sum of their sign multiplicities. On a free list $m=2l+y$ over length $l$, $y\ge1$, the new sign is $\epsilon_y$.

* For all marks full, use $F_\eta(cX/(c-s))$, with error at most $(1+W)T(cX/(2(c-s)))$.
* For all marks proper, use $I Z(X)$ or $I Z_2(X)$ with $c$ replaced by $2c$, with error $T_j(cX/(2c-s))$.
* For a pair with just the mark of coefficient $b'$ full, use
  $$I Z(2(c-b');s-b',1)(cX/(c-b'))$$
  with error $2T_1(cX/(2c-b'-s))$.

These follow by substituting $2l+y$ in the cutoff. Every error bounds an alternating sum over an initial segment of $y$. Use the integer floor for $F_\eta$ and the lower cell endpoint for its argument. It is nondecreasing because its increments have already been certified nonnegative. Use the upper endpoint for errors. In the last two cases allowing old borders up to $l$ gives the indicated bounds on $l$.

The program stores parameter sets after cancelling common factors. It can stop at any finite depth with the all-list estimate of Section 1. It requests depth eight for the three outer functions below, and depth three when reducing a pair to a single. Repeated requests share the first chosen expansion.

### Second option on forced lists

For $Z(c;a,1)$ at $(c,a)=(4,1),(3,1)$ take a second lower estimate for the forced part. The empty list costs at most zero on the plus side and one on the minus side. On step two use
$$m=4l+2y-u,\qquad \sigma(L)=\sigma(\text{old list})+\epsilon_y+\epsilon_u.$$
The mark can be the full length, the middle border $2l+y$ or an old border. Substitution gives the following three terms. The costs in the last column are subtracted.

| Mark | Signed term | Cost |
|---|---|---|
| Full | $IZ(4;1,2)(cX/(2(c-a)))$ | $T_1(cX/(3(c-a)))$ |
| Middle | $IZ(4c-2a;c,1)(cX/(2c-a))$ | $2T_1(cX/(3c-2a))$ |
| Old | $IZ_2(4c;c,a)(X/2)$ | $T_2(cX/(3c-a))$ |

For steps at least three allow $h+2$ loss per mark. Through $Y=cX/(c-a)$ this costs $2R_0+4R_1+2R_2$ using the [large-step counts](Steps.md) at $D=3$. Alternatively take $2R_0+R_1$ there for the full mark and integrate $3R_1+2R_2$ at cutoff $cX/(c-a+at)$ over $0\le t\le1$, with 16 left samples. This uses the bound $u/m\le1-i/h$ for the $i$-th proper border in decreasing order, and $h(h+2)=3h+2\binom h2$.

## 3. Lower bound for the original cumulative signs

For an integer $x$ in $(M,N]$, the free part is at least $F_\eta(x)-T(N/2)$. The empty list has nonnegative charge. On steps two, three and four use the following terms.

| Step | Output length over $l$ | Signed term | Error |
|---|---|---|---|
| 2 | $4l+2y-u$ | $IZ(4;1,1)(x/2)$ | $T_1(N/3)$ |
| 3 | $6l+3y-2u$ | $IZ(3;1,1)(x/3)$ | $2T_1(N/4)$ |
| 4 | $8l+4y-2u-v$ | $IZ_2(8;2,1)(x/4)$ | $T_2(N/5)+T_1(N/5)$ |

Here $u,v$ are old borders. On step two the added signs are $\epsilon_y,\epsilon_u$. Step three adds a further $\epsilon_y$. Step four arises from independent $u,v$. For $u\ne v$ the new signs are $\epsilon_y,\epsilon_u,\epsilon_v$. For $u=v$ the last copy through the free gap would be forbidden, and the same output length comes from repeating the preceding gap. The additional intermediate sign is then $\epsilon_y$, which accounts for the last error. These descriptions follow by writing the free gap as $l+y$ and the first copy as $2l+y-u$. For instance, on the diagonal the gaps before $l+y$ are three copies of $2l+y-u$.

For $5\le d\le8$ use the ordered profiles of [generate.py](generate.py), with output
$$dy+(d+1)l+\sum_i b_i u_i,$$
now with positive increasing prefixes. Adding at most $d$ signs costs at most $L_\eta+d-1/2$ per output. At age $r$ of the old list put $j=\min(r,3)$. Split according to the subset of the first $j$ prefix positions used. For each such position use the [age bound](Steps.md) on its normalized length, using the improved bound for a free first gap. Give the remaining $s$ positions the bound for position $j$ (zero at $j=0$). Their multiplicity is
$$\binom{h-j}{s}=\sum_i\binom{r-j}{i}\binom{h-r}{s-i}.$$
If the resulting length bound is $dy+al$, use $(N-al)_+/d$ for the number of choices of $y$. This means integrating the cumulative loss through $N/a$ and multiplying by $a/d$. Use upper right sums on the grid, allowing both rounding up to the grid at the integer part and a further charge for the fractional part.

Finally, through $N$ the remaining steps cost at most $R_1(N,9)$, since either charge on a list is at least $-h$. Subtract all errors from the signed terms and add $F_\eta$. This is a lower bound on $C_\eta$ throughout the cell. As in [the discrete proof](../discrete/Finite.md), the main ratio is interpolated in $1/P(x)$. A positive upper cost is divided by the lower bound on $P(M)$. A certified gain is divided by the upper bound on $P(N)$. In particular all divisions keep the required direction even when the auxiliary signed sums are positive.
