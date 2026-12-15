# Separating the first 31 steps

Let $A(k)$ count distinct binary period sets, $G_f(k)=f(k)-f(k-1)-f(k-12)+f(k-13)$ and $w(k)=A(\lfloor(k-1)/4\rfloor)$. The [progression rule](../README.md) partitions $A(k)$ at positive lengths into counts $T_d(k)$ of step $d$. The [table](steps.tsv) gives every $T_d(k)$ for $d=1,\ldots,31$ through $k=8192$. The rest is obtained by subtracting these from the [full count](../../compact/results.tsv).

## What the calculation shows

For $14\le k\le8192$ the smallest and largest values of $G_A(k)/w(k)$ are
$$\frac{7890}{7729}\quad(k=280),\qquad \frac{548}{155}\quad(k=89).$$
Both occur only once in this range. At $k=280$ the stronger guess $48G_A\ge49w$ fails by exactly one. At every other tested point $48G_A>49w$. The [Lean certificate](../../README.md) checks both bounds and the two equality cases through $k=320$. It proves that at $n=267$ the gap is exactly 7,890 and the quarter-length count is 7,729. In particular Lean disproves the stronger universal inequality. The longer comparison here uses the full C++ table. The unrestricted Rowland inequality only asks for $G_A>0$ and remains open in this work.

Steps four and five illustrate why signed combinations help. Among the 4,097 arguments $4096\le k\le8192$, the following bounds hold for the contribution $G_f(k)/w(k)$. The [file of extrema](extrema.tsv) gives the locations, with the values rounded outwards to millionths.

| Terms included in $f$ | Lower | Upper |
|---|---:|---:|
| Steps 1 and 2 | 1.177086 | 2.062553 |
| Step 3 | −0.094071 | 0.115831 |
| Step 4 | −0.309825 | 0.319328 |
| Step 5 | −0.228976 | 0.220338 |
| Steps 4 and 5 together | −0.130241 | 0.149579 |
| All steps from 6 | −0.082052 | 0.084001 |
| All steps from 9 | −0.037666 | 0.035281 |
| All steps from 32 | −0.002211 | 0.001874 |
| All steps | 1.216151 | 2.033970 |

For example, keeping steps four and five together reduces the worst loss in this interval to less than a quarter of the sum of the two separate worst losses. The rows labelled “from” overlap.

The [calculation with marked borders](../marks/README.md) extends the first fifteen columns through length 16,384. For the stronger guess there is also a [proposed proof](../quarter/README.md) at $k\ge2^{29}$.

## Independent marks

The [Lean proof](../Projection.md) establishes the signed expansion for every step, with a finite cutoff that can cover any desired range of coefficients. A tail $L$ has total length $m$. Write $U_L$ for the set of its prefix sums, including zero and $m$. Define
$$P_L(z)=\sum_{u\in U_L}z^u.$$
For each $d$ we give integers $b_{d,\lambda}$ with $\lambda$ a tuple of positive weights adding to $d-1$. The generating function for the progression starts is
$$
\sum_{k\ge1}B_d(k)z^k
=z^d\sum_L z^{(d+1)m}\sum_\lambda b_{d,\lambda}
       \prod_{\alpha\in\lambda}P_L(z^\alpha).
$$
For $d=1$ there is one empty tuple with coefficient one. To count all the lengths reached by each progression divide the series by $1-z^d$.

For example the factor inside the sum over $L$ for step six is
$$P_L(z^3)P_L(z^2)+P_L(z^4)P_L(z)-P_L(z^5).$$
Each factor makes an independent choice, allowing empty, repeated and full prefixes. The subtraction removes one diagonal.

### Construction and proof

Use the [projection onto coefficients](../discrete/Proper.md). Fix the first free gap $P>m$. Read from it towards the front of the output. Record the coefficient of $P$ for each preceding gap, keeping these coefficients in their actual order at the front. They form a list $D$ with all free gaps minimal. Its sum is $d-1$. There are two types of copy.

* A copy ending before $P$ takes a nonempty prefix of $D$. It determines the endpoint in the actual list, and we add the coefficient vectors at these positions.
* A copy reaching $P$ takes all of $D$, then $P$, then one prefix $u_i$ of $L$. Its new coefficient is $1+|D|$ where $|D|$ is the sum before the copy. Record a new variable at this point. Its weight starts at one and the old weights double. This also doubles $d$.

To see which choices lift to legal gaps, consider the current run at the front of $D$. Let its repeated actual gap be $Q$. After that run there is length less than $2Q$. Indeed $Q$ was made either from a free gap or by a switch at an eligible prefix, in which case the new gap exceeds half the preceding length. The latter fact follows from the [run rule](../range/Envelope.md). When the run starts with the first copy of $P$ itself we leave that original $P$ in the remainder.

Inside the run only its first position can be copied. Beyond the run the only possible forbidden endpoint adds exactly $Q$ after it. This is the unique position used to create $Q$. If the run was created by stopping before $P$, the endpoint is before $P$ and is exactly the forbidden multiple in the projected list. If the run was created by reaching $P$, its creation used the most recent tail choice $u_i$. The forbidden endpoint now amounts to $u_{i+1}=u_i$. When $D$ is empty, the whole first choice is allowed, including the copy $P$ itself. This also proves the converse to the projection for these instructions. Every projected list with the indicated inequalities lifts uniquely.

The forbidden equalities are thus edges on a path of successive choices. Apply inclusion and exclusion over subsets of those edges. On each connected component sum the weights of its variables, choose one prefix independently, and sort the resulting weights since the factors commute. Each subset contributes sign $(-1)^{\text{number of selected edges}}$. The coefficient of $P$ in the whole length is $d$, and the weights of tail choices total $d-1$ by induction on the copies. Taking $P=m+1$ proves the series formula. The number of independent choices is at most $\lfloor\log_2 d\rfloor$ by the doubling rule.

[weights.py](weights.py) constructs the [214 signed rows](independent.txt) through step 31. In each line the first three integers are the step, number of weights and signed multiplicity, followed by the weights. The script checks the expansion by assigning each factor to the empty prefix or an ordered positive position and combining repeated positions. This recovers all 2,453 positive rows of the [ordered expansion](../range/profiles.py).

## Computing the table

[Spectrum.cpp](Spectrum.cpp) uses the positive rows. Fix distinct increasing positive positions $u_1,\ldots,u_s$ with weights $t_i$. A start occurs at
$$k=(d+1)m+d+\sum_i t_i u_i.$$
The number of tails at these positions is the [marked count](../../compact/README.md) with required borders $m-u_i$. The zero border may be dropped.

The program checks $d\ge2^s$ and $\sum_{i=j}^s t_i\ge 2^{s-j+1}-1$ for each suffix of each profile. Multiplying these suffix inequalities by the successive increments of the $u_i$ gives $\sum t_i u_i\ge V=\sum 2^{s-i}u_i$. We also have $V\le (2^s-1)m$. It follows that every start through $N$ satisfies
$$2(m+V)\le k\le N,\qquad (2^s+1)m+2^s+V\le N.$$
The marked row budget is $m+V$, so the blocked recurrence with budget $N/2$ supplies all the needed counts. The second inequality also prunes the search. The ordered positions are visited only once, even when many profiles use them. For each fixed initial segment the last position varies over an interval. Its counts go in a short buffer that can be reused for all compatible profiles. Multiplicities and accumulation are checked against signed 64-bit limits. Finally use $T_d(k)=T_d(k-d)+B_d(k)$ with zero initial values.

## A second count using only starts

[Starts.cpp](Starts.cpp) enumerates all tails followed by the minimal first free gap $P=m+1$, then all possible forced copies. To fit at least one forced gap requires $3m+2\le N$. After prepending $p$, another forced copy requires room for at least another $p$. The calculation records the first member of each resulting progression and accumulates along residue classes. For less frequent steps and heights it adds the members directly.

The age is the number of initial singleton runs capped at seven. Both height and age are constant as $P$ varies along a progression because the repeat and switch decisions are fixed. At age zero the number of available switches at length $k$ and height $h$ is $h-\lfloor k/Q\rfloor$. All multiples of the first gap $Q$ through $k$ occur as prefix sums. This number of multiples is invariant too. After the first run the remainder has length below $Q$ when $Q$ was free and in $[Q,2Q)$ for a switch. If the run includes $P$, use the whole run including $P$ for this test.

At $N=1024$ the program recorded 3,401,508,993 starts and recovered 189,308,663,117 forced lists. Its output matches all 176,461 data rows of the earlier [age calculation](../window/Ages.cpp) byte for byte. On the same machine, the two calculations used about 31 and 760 seconds of CPU time respectively. The optional second output gives the counts of every forced step $2,\ldots,k$ on each row $k$. This makes it possible to check the first 31 steps separately and the rest as a group through 1,024.

## Reproduction

Use Python 3.11 or later and GCC with C++20 and OpenMP. Run in this directory.

```sh
python3 -B verify.py
python3 -B verify.py --sanitize
OMP_NUM_THREADS=5 python3 -B verify.py --large
```

The first command checks the saved table and the two profile expansions. It verifies step one and the starts of steps two and three against the earlier files. All extrema are compared as rational numbers. The second command rebuilds the two programs with undefined-behavior checks and regenerates all the counts through length 1,024, including the triangular file of 523,776 forced step counts. It also checks all the forced step counts through 96 against direct enumeration of the gap lists. The last command also regenerates the 8,192 rows of the large table. In a five-thread build with native optimization this took about 13 minutes. The four-position pass alone applied 1,812,500,700,785 profiles to 63,282,089,686 marked counts. The output agreed exactly with a slower run that applied the weights one tuple at a time. The finite calculations in this directory use ordinary programs, separately from the [Lean checker](../../README.md).

To generate just the age file for the window calculation, compile [Starts.cpp](Starts.cpp) and run it with the same arguments as [Ages.cpp](../window/Ages.cpp).
