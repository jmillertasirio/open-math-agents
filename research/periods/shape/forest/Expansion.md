# Expanding a marked series

Take [the gap prescription](../README.md), its [projection](../spectrum/README.md) and the [independent-mark series](../marks/README.md)
$$F(C,a)=\sum_{m,L} X^{Cm}\prod_{i=1}^s\sum_{v\in B_L}X^{-a_i v},\qquad
C>2V,\quad V=\sum_i a_i.$$
The positive integers $a_i$ need not be distinct. The length $m$ is the sum of the gaps in $L$ and $B_L$ is the set of suffix lengths including zero and $m$. The empty list contributes one. Write $f_w=X^w/(1-X^w)$.

[terms.py](terms.py) expands a nonempty list by the first free gap $P$. If the old list to the right of $P$ has length $b$, then $P=b+y$, $y\ge1$. Number the independent projection choices by $i$ in order of creation. They are prefixes $x_i$ of this old list including both endpoints. The total length $M$ is
$$M=b+eP+\sum_i\alpha_i x_i,\qquad\sum_i\alpha_i=e-1,$$
where $e$ is the step of the inner progression. The **new borders** are the suffix lengths that include $P$. Each is of the form
$$z=b+tP+\sum_i\gamma_i x_i,\quad
1\le t\le e,\quad 0\le\gamma_i\le\alpha_i,\quad\sum_i\gamma_i=t-1.$$
Indeed $P$ contributes one to $t$ and no prefix. Each gap above it contributes its own coefficient of $P$ to $t$ and that same amount to the sum of the prefix coefficients. This follows inductively. A copy stopping before $P$ adds the existing vectors in the copied gaps. A copy through $P$ also adds one new prefix choice. The program lists all such suffixes by accumulating from $P$ to the front.

## Identity for one expansion

Choose the subset $U$ of the marks on new borders and specify their new borders. The marks on the complementary set $R$ remain on the old list. Put
$$Y=C-\sum_{i\in U}a_i,\qquad
w=eC-\sum_{i\in U}a_i t_i,\qquad
\beta_l=C\alpha_l-\sum_{i\in U}a_i\gamma_{il}.$$
The exponent becomes
$$Yb+wP+\sum_l\beta_l x_l-\sum_{i\in R}a_i v_i.$$
We have $w\ge eY$, $\beta_l\ge Y\alpha_l>0$ and $\sum_l\beta_l=w-Y$. The [adjacent exclusions](../spectrum/README.md) concern equality of two consecutive projection choices. They do not depend on $y$. Apply inclusion and exclusion, identifying the variables on the selected edges. This adds the corresponding coefficients. On writing $x_l=b-v_l$ in terms of old borders, the exponent has therefore become
$$2wb+wy-\sum_i a'_i v_i,
\qquad\sum a'_i=w-C+V<w.$$
Here $a'$ consists of the weights on $R$ and the group sums of $\beta$. Sum over $y$ to get $f_w$. The identity is
$$ F(C,a)=1+\sum_{e\ge1}\sum_{w,a'} c(e,C,a;w,a')\,f_w F(2w,a').$$
For $e=1$ there are no projection choices and one new border, so this includes all the free lists. For $F(1,())$ it gives precisely $T_e$ at step $e$. Each expansion maintains $C>2V$. Each geometric factor has positive order, so any coefficient uses only finitely many terms of the expansion.

## Plans

A node has a path $D=(d_1,\ldots,d_l)$, weights $a$, $C=2d_l$ and signed multiplicity $v$. Its series for the required difference is $v Q_D F(C,a)$, where
$$Q_D=(1-X)(1-X^{12})\prod_{w\in D}f_w.$$
A plan for lengths through $K$ specifies a cutoff for each node. [plan.py](plan.py) generates the whole plan deterministically. Equal nodes with equal cutoff are combined by adding multiplicities.

* Cutoff $-1$ takes the entire series from [Hist.cpp](../marks/Hist.cpp) through degree $K-\sum D$ before multiplication by $Q_D$. The budget test is given in [the archive documentation](../marks/README.md). If $C$ and all weights have common divisor $g$, read the coefficients at the divided parameters up to $\lfloor(K-\sum D)/g\rfloor$ and dilate by $g$. The selection [keep.txt](keep.txt) specifies only which histograms to compute and how far. The validity of each request is checked. Omitting one means paying a bound.
* Cutoff zero leaves the entire marked series for the loss calculation.
* Positive cutoff $c$ takes the empty list exactly and emits children by the identity for $1\le e<c$. This leaves the nonempty lists with inner step $e\ge c$ for the loss calculation.

[Exact.cpp](Exact.cpp) applies the differences, performs a running sum at each stride and accumulates the result by first step. It includes the leading shift $\sum D$. The code checks signed 128-bit arithmetic on each addition, subtraction and multiplication. For $d_1=1$ the even coefficients vanish separately at every node. The leading factor $(1-X)f_1=X$ supplies odd degree one, and the arguments after it, all descendant weights and all later strides are even. This also holds before summing any omitted branches.

## Bounds on a residual node

Take the right endpoint $N$ of a cell. Let $\pi(t)$ be the running maximum over $0\le i\le t$ of
$$\max(0,-v[X^i]Q_D).$$
Each marked assignment of exponent $z$ has adverse contribution at most $\pi(N-z)$, taken as zero at negative arguments. [Bound.hpp](Bound.hpp) computes $Q_D$ exactly through $K$ with checked integer arithmetic. It groups potential increases of $\pi$ into 96 intervals after the leading shift. Within each interval it puts the entire increase at the first place where the previous maximum was exceeded. This gives an upper bound at every argument. At a jump of size $u$ at $i$, pay $u$ times an upper bound on the number of assignments satisfying $z\le N-i$.

For the full marked series write $z=(C-V)m+\sum a_i x_i$ with prefix lengths $x_i=m-v_i$. Use the [prefix ranks and split by age](../bridge/Steps.md). Use 64 bins, rounding $a_i x_i/(Vm)$ down to a multiple of $1/64$. For each mark, prefix zero contributes one atom. The class with $r$ precise positive ranks uses their lower locations and a remaining uniform term of mass $h-r$, where $h$ counts gaps. Use $r=1$ for free first gap, $r=0$ for repeated first run and $r$ equal to the age through seven for switches. The empty list has just the zero prefix. After multiplying these polynomials, a total bin $b$ takes the cutoff
$$ m\le\left\lfloor\frac{64(N-i)}{64(C-V)+bV}\right\rfloor.$$
Use the cumulative powers of $h-r$ at that cutoff, obtained from binomial moments as in the prefix calculation. Include also the estimate using $r=0$ on the whole family and take the smaller total. With no marks there is only one term.

For a restriction $e\ge c$ use the same procedure with $r=0$. The uniform variables can be fixed at the same ranks for every choice of $P$ in a progression. The number of gaps is unchanged. For a given assignment of actual prefix ranks the exponent increases by at least $(C-V)c$ per unit increase of $P$, because all the prefixes are nondecreasing. If $J$ is the last adverse index of $vQ_D$ through $K$, measured **after** removing $\sum D$, each assignment therefore has at most
$$1+\left\lfloor J/((C-V)c)\right\rfloor$$
eligible free gaps at any single output length. The bound applies before relaxing the ranks and before integrating. Equivalently, first bound the count at each jump by this multiplicity times the indicator that the assignment fits at the smallest $P$. The actual rank inequalities at that smallest $P$ give the same uniform integrals.

For each power $h^s$, $0\le s\le3$, expand into $\binom hj$ with nonnegative coefficients. The two choices for each $j$ are [the count $R_j$ with multiplicity, or $F_j$](../bridge/Steps.md) times the bound above. More explicitly, the indicators for the different free gaps are nested as $P$ increases for fixed prefix ranks. We may keep just the first stated number of gaps, then relax their ranks. This gives a single nonnegative count whose $j$-th binomial moment is bounded both ways. Thus taking the smaller bound separately for each $j$ is valid. The coefficient arrays have rows $(1),(0,1),(0,1,2),(0,1,6,6)$.

[Cost.cpp](Cost.cpp) adds the upper bounds by outer step. The calculation uses the [bridge tables](../bridge/README.md) and upward rounding throughout the positive sums. The integer choices of bins, dilations, exponents and indices are separate from the floating point sums.
