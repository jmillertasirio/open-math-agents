# Binary period sets and a parity statistic

**Status.** This is a mathematical argument to check. Its starting point, the rule for gap lists and the decomposition into progressions, has [Lean proofs](README.md). The estimates below are on paper. The [continuation](sign/README.md) addresses the final sign question for large individual indices.

Write $A(n)$ for the number of different period sets of binary words of length $n$ as in [A005434](https://oeis.org/A005434), and put $A(0)=1$. Include both the zero period and the full length. For a set $L$ at length $n$, let $B_L$ be its set of border lengths, obtained by subtracting each period from $n$. Write

$$H(n)=\sum_{L:\,\lvert L\rvert=n}\sum_{b\in B_L,\ b<n}(-1)^b,\qquad S(n)=H(n)+(-1)^n A(n).$$

Here $\lvert L\rvert$ denotes the **word length**. We use the same letter for a period set and its list of gaps. At a nonintegral argument, round a counting function's argument down. Use $\Delta f(n)=f(n)-f(n-1)$ and

$$G_f(k)=\Delta f(k)-\Delta f(k-12).$$

[Rowland's inequality](https://oeis.org/A005434/internal) is $G_A(k)>0$ for $k\ge14$.

## Results

Let $b(0)=1$, $b(n)=\sum_{0\le m<n/2}b(m)$ for $n>0$. The comparison function $b$ counts lists with only free gaps. For $n\ge1$ it is also half the number of partitions of $n+1$ into powers of two. The argument will show

$$b(n)\le A(n)\ll b(n),\qquad
A(n)-\sum_{m<n/2} A(m)\sim \tfrac12 A(2n/3). \tag{1}$$

Thus even the list count with a repeated or overlapping leading block has a main term. For the differences we obtain

$$\begin{aligned}
 A(n)-A(n-2)&\sim A(n/2),\\
 \Delta A(n)&=\mathbf1_{n\ {\rm odd}} A(n/2)+(-1)^n H(n/2)+o(A(n/2)),\\
 G_A(k)&=3\mathbf1_{k\ {\rm odd}} A(k/4)+3(-1)^k H(k/4)+o(A(k/4)).
\end{aligned}\tag{2}$$

In particular

$$G_A(k)+G_A(k-1)\sim3A(k/4). \tag{3}$$

So the sum of two adjacent gaps in the conjecture is eventually positive. If there is a constant $\epsilon>0$ such that

$$\epsilon A(n)\le H(n)\le(1-\epsilon)A(n) \tag{4}$$

for every sufficiently large $n$, then the conjectured inequality holds at every sufficiently large index. Equation (2) gives a converse if a **uniform** positive margin relative to $A(k/4)$ is required. A finite cutoff would also be needed to complete the conjecture.

For context, Rivals, Sweering and Wang established [the leading logarithmic growth rate](https://arxiv.org/abs/2209.08926). We give all estimates needed for (1)–(3) here.

## 1. Lists, runs and progressions

Take successive differences of the increasing list of periods, including the final difference to $n$. The gaps are positive. For $L$ already legal, writing $m=\lvert L\rvert$, we can put a gap $p>0$ in front exactly in the following cases.

* $p>m$. Call this gap free.
* $p$ is a nonempty prefix sum of $L$ and, writing $q$ for the first gap of $L$, we have $p=q$ or $q\nmid p$.

The empty list is legal. This is [`Gaps.grow`](Chain.lean) together with the empty case. In particular the gaps are nonincreasing and $h(L)$, their number, is the number of proper borders.

Remove the entire first run of equal gaps, say $k$ copies of $p$. Denote the remaining list by $L$, of length $m$ and height $h$. The total length is $m+kp$. Either $p>m$ or $p$ copies a prefix, $p>q$ and $q\nmid p$. In the latter case $m<p+q<2p$. Indeed, if $p+q\le m$, repeatedly subtract the period $q$ from the period $p$. A nonzero remainder is a smaller positive period than $q$. This uses [the elementary subtraction lemma](Foundation.lean). Consequently, for total length at most $N$ we have

| Last gap of the run | Bound on $m$ | Number of choices for $p$ at fixed $L$ |
|---|---:|---:|
| Free | $N/(k+1)$ | at most $N$ |
| Copied | $2N/(k+2)$ | at most $h$ |

There is a second useful decomposition. Stop at the **first free gap** $P$ and call the list after it $L$, of length $m$. Record each earlier gap as the number of terms in the prefix that it copies. Hold $L$ and those instructions fixed. The allowed values of $P$ are precisely the integers $P\ge m+1$ for any instructions that work once. See [Twin](Twin.lean) and [Frame](Frame.lean). The total length has the form

$$n=dP+m+\sum_u c_u u,\qquad c_u\ge0, \tag{5}$$

where $u$ ranges over nonzero prefix sums of $L$. This follows by adding expressions for the copied gaps. Each gap up to and including $P$ contains $P$ with a positive coefficient. Hence there are at most $d$ such gaps. The list belongs to one progression of step $d$ and starts at $P=m+1$.

For fixed $d$, a tail of height $h$ admits at most $O_d((1+h)^d)$ choices of instructions. Index choices determine the coefficients in (5) before the entries of the tail are specified. The only instruction set with all $c_u=0$ is $d$ consecutive copies of $P$. In fact the first departure from this repetition, reading from the free gap outwards, would need to copy a proper multiple of $P$ or include a positive part of the tail. The multiple is forbidden. The first three steps are described in [Seed](Seed.lean). The lengths at steps 2 and 3 are respectively $2P+m+u$ and $3P+m+2u$, allowing $u=0$ as well.

## 2. Elementary growth estimates

Put $D(N)=\sum_{0\le n\le N}b(n)=b(2N+1)$. Counting all-free lists gives the recurrence for $b$, hence $b\le A$. To see the partition identity, split partitions of an integer into powers of two according to whether a part 1 occurs. The count $p$ obeys $p(0)=1$, $p(2i+1)=p(2i)$ and $p(2i)=p(2i-1)+p(i)$ for $i\ge1$. Compare successive differences, starting with $b(1)=b(2)=1$.

We need the following estimates, with natural logarithms and fixed $\lambda>0$.

$$b(n)\asymp\Phi(n)=\sum_{r\ge0}\frac{n^r}{r!\,2^{r(r+1)/2}},\qquad
\frac{b(\lambda n)}{b(n)}\asymp_\lambda (n/\log n)^{\log_2\lambda}. \tag{6}$$

An all-free list with $r+1$ gaps is determined by positive integer excesses $e_i$ of the gaps over their tails, giving $n=\sum_{i=0}^r 2^i e_i$. Eliminate $e_0$. For $r>0$, subtract one from all the other excesses and count nonnegative lattice points of weighted sum at most $n+1-2^{r+1}$. Unit boxes based at these points contain the simplex of that size and lie inside the simplex of size $n-1$. The count is between the $r$th summands of $\Phi$ evaluated at $\max(0,n+1-2^{r+1})$ and at $n$. For $r=0$ it is one.

Consecutive terms of $\Phi(n)$ have ratio $n/((r+1)2^{r+1})$. The ratios decrease at least geometrically by a factor two. Hence $\Phi$ is within a constant of its largest term, attained at $r=\log_2(n/\log n)+O(1)$. There $2^{r+1}=O(n/r)$, so the lower volume bound is a constant fraction of this term for all large $n$. For $\Phi(\lambda n)$ the maximizing index moves by $O_\lambda(1)$, which gives (6) by comparing at both maximizing indices. Rounding and adding bounded constants do not change the estimates.

We will use the same ratio estimate for $D$, and

$$\log D(N)=\frac{\log^2 N}{2\log 2}+O(\log N\log\log N). \tag{7}$$

This follows by taking the log of the largest term. We write $f(n)\preceq g(n)$ to mean that $|f(n)|\le C(1+\log n)^C g(n)$ for $n$ sufficiently large. Fixed parameters can affect $C$. For $0<c<c'$,

$$f(n)\preceq b(cn)\quad\Longrightarrow\quad f(n)=o(b(c'n)). \tag{8}$$

Also $n b(cn)\preceq b(2cn)$ and $D(cn)\asymp b(2cn)$. All estimates in this note use fixed scale factors unless specified otherwise.

## 3. Cumulative bounds with arbitrary fixed powers of the height

We claim, for each fixed integer $j\ge0$,

$$\sum_{L:\,\lvert L\rvert\le N}(1+h(L))^j\ll_j(1+\log N)^jD(N)\qquad(N\ge1). \tag{9}$$

A copied run may require the next higher moment. To avoid an infinite sequence of estimates, use the same extra weight in every moment. Put

$$w(x)=\exp\!\left(\tfrac{13}{5}\log^2(\max(1,x))\right),\quad
W_N(h)=w(h/\sqrt{\max(1,N)}),$$

$$X_j(N)=\sum_{L:\,\lvert L\rvert\le N}(1+h(L))^jW_N(h(L)),\qquad
M_j(N)=\max_{0\le m\le N}\frac{X_j(m)}{D(m)}.$$

The following two weight comparisons will be used. Assume $N\ge16$.

* If $R\le N/2$, then $W_N(h+1)\le W_R(h)$. For $h\le2$ the left side is one, otherwise $(h+1)/h\le\sqrt 2$.
* If $R\le2N/3$ and $k\le\sqrt N$, then, for $s=0,1$,

$$(1+h)^s W_N(h+k)\ll N^{s/2} W_R(h). \tag{10}$$

Indeed $\log w$ has bounded derivative, so $w(x+1)\ll w(x)$. Also $(1+x)w(x)\ll w(\sqrt{3/2}\,x)$ because $(13/5)\log(3/2)>1$. Take $x=h/\sqrt N$.

We now bound $X_j(N)$ by removing the first run as in Section 1.

**One free gap.** For total length $n$ the residual length is at most $R_n=\lfloor(n-1)/2\rfloor$, and there is a single choice for the gap once the residual list is given. Summing these terms gives at most

$$\sum_{n=1}^N\sum_{i=0}^j \binom ji X_i(R_n).$$

We have $\sum_{n=1}^N D(R_n)=D(N)-1$. In particular, after division by $D(N)$ the coefficient on $M_j(\lfloor N/2\rfloor)$ is at most one.

**Other runs of bounded size.** Fix a large integer $K$ depending on $j$. For $k\le K$, $(1+h+k)^j\le (1+K)^j(1+h)^j$. A free run of size at least two costs at most $N$ choices and has $m\le N/3$. A copied run costs at most $h$ choices and has $m\le 2N/3$. Using (10) and then (6), the total contribution for these runs, divided by $D(N)$, is

$$\ll_{j,K}\frac{N D(N/3)+\sqrt N\,D(2N/3)}{D(N)} M_j(\lfloor 2N/3\rfloor)
\ll_{j,K} N^{-1/25} M_j(\lfloor 2N/3\rfloor).$$

In the second term $1/2+\log_2(2/3)<-1/25$.

**Intermediate runs.** For $K<k\le\sqrt N$ the residual length is at most $2N/K$. Use (10) with $s=0$. Even bounding the choices of $k,p$ by $N^2$ and the final height factor by $(1+N)^j$, the same estimate follows by choosing $K$ so large that $j+3+\log_2(2/K)<-1$.

**Long runs.** For $\sqrt N<k\le N^{9/10}$ we have $m\le2\sqrt N$ and $h+k\le 2\sqrt N+N^{9/10}$. The weight at the output is at most

$$\exp\left((0.416+o(1))\log^2 N\right).$$

The residual list count is at most $M_0(\lfloor 2N/3\rfloor)D(2\sqrt N)$ for large $N$. By (7) the ratio $D(2\sqrt N)/D(N)$ has log $(-3/(8\log 2)+o(1))\log^2N$, with $3/(8\log 2)>0.54$. The product still saves more than any fixed power of $N$, so it absorbs all the polynomial factors. For $k>N^{9/10}$ take $m\le2N^{1/10}$ and $h+k\le N$. The corresponding constants are $0.65$ and $0.99/(2\log 2)>0.71$. In both cases $M_0\le M_j$.

The empty list contributes $1/D(N)$. Combining the four estimates gives

$$\frac{X_j(N)}{D(N)}
\le(1+C_j N^{-1/25})M_j(\lfloor 2N/3\rfloor)
 +\sum_{i<j}\binom ji M_i(\lfloor N/2\rfloor)+1/D(N).$$

Apply this on the blocks $( (3/2)^{r-1},(3/2)^r]$, taking the maximum with the preceding blocks. The factors $1+O_j((3/2)^{-r/25})$ have bounded product. For $j=0$ the additive errors are summable, hence $M_0$ is bounded. For $j>0$ induction gives additive errors $O_j((1+r)^{j-1})$ at block $r$, hence $M_j((3/2)^r)=O_j((1+r)^j)$. This proves (9).

## 4. From cumulative bounds to fixed lengths

For each fixed $D_*\ge1$ and $j\ge0$, we claim

$$\sum_{\substack{\lvert L\rvert=n\\\mathrm{step}(L)\ge D_*}}(1+h(L))^j
  \preceq b\!\left(\frac{2n}{D_*+1}\right). \tag{11}$$

Choose $r$ with $(2/3)^r<1/(D_*+1)$. Read runs from the front until reaching a free gap, or until $r$ copied runs have been removed. Stop early if a run has more than $K$ copies. The constant $K$ here may be enlarged as needed.

Suppose $i\le r$ copied runs of size at most $K$ precede the stopping point. From a residual list of height $h$, these runs can be reattached in at most $K^i(1+h+rK)^i$ ways, by choosing a prefix and a multiplicity at each step. If all $r$ runs are copied, the residual length is at most $(2/3)^r n$ and (9) gives the bound. In the early stop for a run of size greater than $K$, remove that whole run too. The new residual length is at most $2n/K$. Even using the crude factor $n^{r+2}(1+n)^j$ for all reconstruction choices and the weight, (9) and (6) suffice for large enough fixed $K$.

Otherwise there are at most $rK$ gaps up to and including the first free gap. Record the copying instructions as in (5). The tail length $m$ satisfies $(D_*+1)m<n$. For each tail there are at most $(1+h+rK)^{O_{r,K}(1)}$ instruction sequences, and (5) determines $P$ uniquely when it exists. Apply (9) once more. This proves (11).

We will also use the cumulative form for steps at least $D_*$, with $D(2N/(D_*+1))$ in place of the right side, by summing (11). For example, for forced lists, meaning those with step at least two,

$$\sum_{\substack{\lvert L\rvert\le N\\ L\ {\rm forced}}}(1+h(L))^j\preceq b(4N/3). \tag{12}$$

At a single length $n$, the free term is $\sum_{m<n/2} A(m)\le C D(\lfloor(n-1)/2\rfloor)=C b(n)$ by (9). By (11) the forced term $T(n)$ satisfies $T(n)\preceq b(2n/3)$. This proves $b\le A\ll b$ and, by differencing the free sum,

$$|\Delta A(n)|\preceq b(2n/3),\qquad
A(n+O(1))=A(n)+o(A(n)). \tag{13}$$

We also have

$$H(n)=\sum_{m<n/2} S(m)+O\!\left(\sum_{\substack{\lvert L\rvert=n\\ L\ {\rm forced}}}h(L)\right)
      =\sum_{m<n/2}S(m)+O((1+\log n)^C b(2n/3)). \tag{14}$$

Indeed the proper borders after placing a free gap in front are exactly all the old borders, including the old full length. In the difference of two consecutive free sums, at most one term $S(m)$ is added. By (11) at $D_*=1,j=1$ we have $|S(m)|\preceq b(m)$, so $|\Delta H(n)|\preceq b(2n/3)$ as well.

## 5. Totals and new progressions

Write $T_d(n)$ for the step-$d$ count, and $B_d(n)$ for the number starting at $n$. Then $T_1(n)=\sum_{m<n/2}A(m)$ and $T_d(n)-T_d(n-d)=B_d(n)$ for $n\ge d$. These are [`sum_one`](Leading.lean) and [`increment`](Tracks.lean).

We use an elementary summation observation. If $v_m$ is bounded, periodic with fixed period and mean zero, then on any interval contained in $[0,X]$,

$$\left|\sum_m v_m A(m)\right|
 \ll_v A(\lfloor X\rfloor)+1+\sum_{1\le m\le X}|\Delta A(m)|
 \preceq b(4X/3). \tag{15}$$

Partial sums of $v$ are bounded, so this follows from summation by parts, (13) and (6). The bound also applies if $v$ is multiplied by a bounded monotone weight, using one more summation by parts.

Separate the repeated-$P$ progression with length $dP+m$ from all others in (5). Its contribution to $T_d(n)$ is

$$J_d(n)=\sum_{\substack{0\le m\le(n-d)/(d+1)\\m\equiv n\bmod d}} A(m). \tag{16}$$

Consequently $|\Delta J_d(n)|\preceq b(4n/(3(d+1)))$ for fixed $d\ge2$. Use (15) on the common interval and (13) on any leftover endpoint. For $d=2$, (15) applied to the difference from half the unrestricted sum gives

$$J_2(n)=\tfrac12 A(2n/3)+O((1+\log n)^C b(4n/9)).$$

Here we used the free sum for $A(2n/3)$, (11) for its forced term, and allowed bounded shifts in the endpoints.

For $T_d-J_d$, at least one positive prefix sum of $L$ occurs in (5). If $L$ starts with a free gap, that prefix sum is greater than $m/2$. Thus $m\le2n/(2d+3)$. If $L$ is forced, use $m<n/(d+1)$ and (12). In both cases $P$ is determined, and the possible instruction sets cost at most a fixed power of the height plus one. By (9) and (12),

$$T_d(n)-J_d(n)\preceq b(4n/(2d+3))+b(4n/(3(d+1))). \tag{17}$$

At $d=2$ the right side is $\preceq b(4n/7)$. All steps $d\ge3$ together contribute $\preceq b(n/2)$ by (11). This finishes (1), with error $\preceq b(4n/7)$ in the second formula.

For starts we have a saving because $P=m+1$ is fixed. We claim

$$B_d(n)=\mathbf1_{n\equiv d\bmod(d+1)} A((n-d)/(d+1))+E_d(n),\qquad
E_d(n)\preceq b(2n/(2d+3))\quad(d\ge2). \tag{18}$$

The first term is the repeated-$P$ case. For the other cases take a free first gap $q$ of $L$, with residual length $r<q$. As before $m\le 2n/(2d+3)$, hence $r<n/(2d+3)$. For each residual list and fixed instructions, the start length is strictly increasing in $q$, since it is $(d+1)m+d+\sum_u c_u u$, and the prefix sums are nondecreasing in $q$. Apply (9).

If $L$ is forced and of fixed step $s\ge2$, apply (5) again to $L$. Now $r<n/((s+1)(d+1))$. For fixed instructions at both levels the inner free gap is again determined, and (9) gives the desired bound. It suffices to consider finitely many $s$ in this argument. For $s\ge5$, sum (11) at threshold five over $m<n/(d+1)$ with the required height power. This gives $\preceq b(4n/(6(d+1)))$, which is within the bound in (18).

The free contribution to $A(n)-A(n-2)$ is exactly $A(\lfloor(n-1)/2\rfloor)$. For step two, use (18). For step three use (16) and (17) at lengths $n$ and $n-2$, differencing $J_3$ by (15). All larger steps together are $\preceq b(2n/5)$ by (11). Every error is $o(b(n/2))$, proving the first line of (2).

## 6. The twelve-step difference outside step two

For the free term,

$$G_{T_1}(k)=
\begin{cases}
 A((k-1)/2)-A((k-13)/2),& k\text{ odd},\\
 0,& k\text{ even}.
\end{cases}$$

When $k$ is odd this is $3A(k/4)+o(A(k/4))$ by three applications of the two-step estimate and (13).

For $d=3,4,6$, telescope $T_d(k)-T_d(k-12)$ as the sum of the $12/d$ starts at $k,k-d,\ldots,k-12+d$. Subtract the corresponding sum at $k-1$. At $d=4,6$ every term is $o(b(k/4))$ by (18). At $d=3$ the four starts visit each residue modulo four once. Thus the two nonzero main terms in (18) have arguments differing by $O(1)$ and cancel up to $o(b(k/4))$ by (13). For $d=7$, (15)–(17) already give $|\Delta T_7(k)|\preceq b(4k/17)$. All steps $d\ge8$ together are $\preceq b(2k/9)$ by (11).

There is one more step to check. At $d=5$, every progression has length

$$5P+m+4u,\qquad u\text{ a prefix sum of }L\text{ including zero}.$$

To see this, note that adding a copied gap raises the step by at most the previous step. A step-three list begins with two copies of $P+u$ and then $P$. To reach five from three, the prefix copied would have to be exactly those first two gaps, a forbidden multiple. A step-four list formed directly from step two has first slope two, so cannot next increase by one. The other way to reach four is to copy the first gap at step three. To reach five we must copy it once more.

The part $u=0$ has $|\Delta J_5(k)|\preceq b(2k/9)$. For $u>0$ and forced $L$, $m<k/6$ and (12) applies, giving the same bound for the total. For a free first gap $q$ of $L$ with residual list $R$ of length $r$, write $u=q+v$ for $v$ a prefix sum of $R$. Put $q=r+1+y$ and $P=m+1+x$. The exact equation becomes

$$k=15+5x+10y+16r+4v,\qquad x,y\ge0. \tag{19}$$

If $v>0$ and $R$ is free, $v>r/2$ so $r<k/18$. If $R$ is forced, use $r<k/16$. For each $R$ and $v$ there are $O(k)$ choices of $x,y$. Applying (9), (12) and (6), the total for $v>0$ is $\preceq k(b(k/9)+b(k/12))\preceq b(2k/9)$.

For $v=0$, sum $A(r)$ up to $(k-15)/16$, with the multiplier

$$\mathbf1_{r\equiv k\bmod5}\left(1+\left\lfloor(k-15-16r)/10\right\rfloor\right).$$

On differencing in $k$, replacing the multiplier in parentheses at $k-1$ by that at $k$ costs $O(D(k/16))$ including endpoints. The rest is a difference of residue indicators multiplied by a monotone weight of size $O(k)$. By (15) it is $\preceq k b(k/12)\preceq b(k/6)$. Thus $|\Delta T_5(k)|=o(b(k/4))$, completing all cases except step two.

## 7. A signed cutoff

For $c=4,8$ put

$$Q_c(x)=\sum_L\sum_{v\in B_L}(-1)^v\,\mathbf1_{c\lvert L\rvert-v\le x}.$$

The sum is finite. We claim

$$Q_c(x)=\sum_{r\le x/c} S(r)+o(b(2x/c))
        =H(2x/c)+o(b(2x/c)). \tag{20}$$

For the second equality use (14), allowing a bounded change of endpoint. For the first, we have to bound just the extra terms with

$$x/c<r=\lvert L\rvert\le x/(c-1),\qquad v\in B_L,\qquad v\ge cr-x.$$

Take $Y=x^{9/10}$. Terms with $v<Y$ have $r\le x/c+Y/c$. By (11) we can sum their absolute values at cost $\preceq (Y+1)b(x/c+Y/c)$. This is $o(b(2x/c))$. Indeed $b(x/c+Y/c)\ll b(x/c)$ by the maximizing-term estimate in (6), since $(1+O(x^{-1/10}))^{O(\log x)}=O(1)$, while $b(2x/c)/b(x/c)\asymp x/\log x$.

For $v\ge Y$, follow the suffixes of $L$ down to the suffix of length $v$. Each removal of a free first gap more than halves the length. There are two cases.

**A forced gap occurs before the marked suffix is reached.** Stop at the first such gap, leaving a list of length $s>v$. For fixed preceding free lengths and $s$, ignore signs, and count all possible forced lists and their marks. By (11) the number is $\preceq b(2s/3)$, hence by (6) at most

$$x^{-(9/10)\log_2(3/2)+o(1)} A(s)$$

uniformly for $Y\le s\le x$. To sum this bound, replace the forced list by any length-$s$ list, forgetting the mark. This preserves all the preceding free extensions. Each resulting length-$r$ list is counted at most $O(1+\log x)$ times, once per possible stopping depth. The cost over all $r$ is at most

$$x^{-(9/10)\log_2(3/2)+o(1)}D(x/(c-1))=o(b(2x/c)),$$

because $\log_2(c/(c-1))\le\log_2(4/3)<(9/10)\log_2(3/2)$.

**Only free removals lead to the mark.** First consider $v=r$. Its contribution is an alternating sum of $A(r)$ on an interval, bounded by (15). For $v<r$, fix all lengths on the chain down to the parent of the mark, of length $u$. The allowable $v$ form an interval ending at $J=\lfloor(u-1)/2\rfloor$. The lower bound may include both $Y$ and $cr-x$ and the interval can be empty. Every length-$v$ list extends uniquely along the given chain. By (15), the alternating sum over $v$ has magnitude $\preceq b(4J/3)$, which is at most

$$x^{-(9/10)\log_2(3/2)+o(1)}D(J)$$

if $J\ge Y$. Now $D(J)$ counts all choices of terminal list with length up to $J$, so the same stopping-depth bound applies. For $v=r$ the ratio of $b(4x/(3(c-1)))$ to $b(2x/c)$ also tends to zero by (8), even with logarithmic factors. This proves (20).

## 8. Completing the difference formulas

At step two a list of length $m$ with a marked border $v$ starts one progression at $3m+2+(m-v)=4m+2-v$. At each later integer the first difference of that progression alternates between $+1$ and $-1$. Hence

$$\Delta T_2(k)=(-1)^k Q_4(k-2). \tag{21}$$

The free term in $\Delta A(k)$ is $\mathbf1_{k\ {\rm odd}} A((k-1)/2)$. The step-three difference is $o(b(k/2))$ by (15)–(17), and the higher steps together are $o(b(k/2))$ by (11). Apply (20), (13) and the bound on $\Delta H$ to obtain the second line of (2).

For the twelve-step difference the exact window is

$$G_{T_2}(k)=(-1)^k\sum_{L:\,m=\lvert L\rvert}\sum_{v\in B_L}(-1)^v
  \mathbf1_{k-11\le4m+2-v\le k}. \tag{22}$$

We spell out which terms matter.

* When $v=m$, four consecutive values of $m$ enter for large $k$. Pair adjacent terms and use (13) to get a bound $\preceq b(2k/9)$.
* Suppose $v<m$ and $L$ is forced. Then $m\le k/3$. If the step of $L$ is one of $2,3,4,5$, apply (5) to $L$ itself. The residual length is at most $k/9$. For fixed instructions and fixed position of the mark, $4m-v$ is three times the length plus a prefix sum. It increases strictly as the inner free gap increases. Hence there are at most twelve possibilities for that gap. Count the remaining choices by (9), with a fixed height power, for a bound $\preceq b(2k/9)$. For step at least six use the cumulative form of (11) with one height factor, giving $\preceq b(4k/21)$.
* Suppose $L$ starts with a free gap and $v<m$. The residual list has length $r$ and a border $v$, possibly $r$. The possible $m$ are $2r+1+y$ for $y\ge0$. The number of $y$ satisfying the window is exactly
  $$\sum_{i=0}^2\mathbf1_{8r-v\le k-6-4i}.$$
  Indeed the window counts terms of a progression of step four up to $k$ minus those up to $k-12$. The first three terms remain.

Therefore

$$G_{T_2}(k)=(-1)^k\sum_{i=0}^2 Q_8(k-6-4i)+o(b(k/4))
            =3(-1)^k H(k/4)+o(b(k/4)).$$

Combining this with Section 6 proves the last line of (2). Adjacent signs are opposite, and both $A$ and $H$ change by $o(b(n))$ under bounded shifts. This proves (3).

### The remaining sign question

Formula (20) controls cancellation at moving cutoffs. It does not put $H(n)$ strictly between zero and $A(n)$ with a fixed proportional margin. The statistic in (4) is a signed sum over **proper** borders. It need not be positive on each individual list. For example the legal list $(2,2,1)$ has proper borders $0,1,3$, contributing $-1$. A proof of (4) needs some control of the relative counts of different lists.

The next note [relates this statistic to two real series](Transfer.md). The [interval calculation and tail estimates](sign/README.md) then give a proposed positive lower bound in both parity classes for all sufficiently large indices.
