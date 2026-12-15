# Displacements and their signed sums

Put $V(L)=\sum_{v\in B_L}v$, $H=h+1$ and $q=4\cdot 2^i$. We need bounds on
$$E_q(t)=\sum_{L,v\in B_L}(-1)^v\,\mathbf 1_{m-v/q\le t<m},\qquad
W_q(n)=\sup_{t\le n}|E_q(t)|.$$
Write $W_q^{\rm f}$ for the same supremum restricted to nonempty lists with a forced first gap. Set $M=\lfloor nq/(q-1)\rfloor$ and $w=n/(q-1)$. The implementation is in [Shift.cpp](Shift.cpp) and [Displacement.hpp](Displacement.hpp).

Use [the window method](../window/Movement.md) throughout, with the following refinements. It suffices to work up to $n=2^{23}$, with the input counts available through $2^{24}$. Use 24 values of $q$ and at the last one allow all marks through $M$. For $M\le4096$ sweep the displacement events exactly on all lists and also on forced lists, using the same argument for reusing $q=4096$ at higher $q$. Use running maxima in $n$.

The window argument on $V$ gives the two bounds on the free and forced parts of its cumulative sum. Here we also tabulate $HV$. Under free extension from an older list of length $b$, $HV$ changes to $HV+V+m(H+1)$. On forced lists multiply the same linear bounds on $V$ by $H$. Wherever the window proof needs $hV$, one may use this larger nonnegative quantity.

Write $\mathcal U g(n)=\sum_{j=1}^n g(\lfloor j/2\rfloor)$. Evaluate by adding the width of each grid cell times its upper endpoint estimate. All uses are on nondecreasing bounds. In particular $\sum_{z=1}^n g(\lceil(n-z)/2\rceil)=\mathcal U g(n)$.

## 1. Higher steps

For the forced part, the terms at step two for the middle and full marks are as in [the window calculation](../window/Movement.md). Section 2 below strengthens its bound for the old marks. Keep also the window estimate for step three. For steps at least $D$, $3\le D\le8$, use the minimum of
$$R_0+R_1,\qquad (1+w/D)(F_0+F_1),\qquad
F_0+F_1+w\left(F_0+\frac{F_0+F_1}{2D(D+1)}\right),$$
using [the counting bounds](Steps.md) at $M,D$. The last expression pays for one excess per mark. There are at most $d$ new marks each allowing $w/d$ further excesses. For all old marks combined this extra count is at most $V/(qd)$ on the old tail, bounded by $wH/(2D(D+1))$ since its length is at most $M/(d+1)$.

For $i<14$ take another estimate by expanding steps three through any of $3,\ldots,7$ and using this remainder. Mark a border $v$, choosing either the full border or the complement of an ordered positive prefix. Use the profile of $qm-v$. If the coefficient of the excess in $v$ is $l$, then the coefficient for $qm-v$ is $qd-l$ and the corresponding coefficient of the old tail length is $q(d+1)-1-l$. Use the [ordered prefix bound](../window/Counts.md) with cutoff $qn$. For each assignment the allowed excesses form an interval. At odd $l$ the sign alternates, so the multiplier is one. Otherwise use
$$1+\frac{w}{d}\begin{cases}1/(d+1)&l=0,\\2l/(d+l)&l>0.\end{cases}$$
For $l=0$ this is the bound for an old mark. For $l>0$, the suffix through $P$ has length at most $2lP$ including the tail. The gaps in it contribute $lP$ plus at most $(l-1)m_{\rm old}$ from the copied prefixes. The remaining gaps contribute at least $(d-l)P$. Thus the suffix is at most the stated fraction of the total length.

## 2. Retaining signs on old marks

For $a\ge3$ and $e=0,1$ consider the absolute value of the sum over lists of length $b$, old borders $v$, choices $u$ and $y\ge1$ of
$$\epsilon_v\,\mathbf1_{j-v/q\le t<j},\qquad j=ab+2y-eu.$$
When $e=1$, $u$ ranges over all borders independently. When $e=0$ omit $u$. Let $O(a,e,q;n)$ bound the supremum for $t\le an$. Step two uses $O(4,1,q;\lceil n/4\rceil)$. We also use the version on free lists alone when $e=0$.

Set $X=\lfloor an/(a-e-1/q)\rfloor$. A bound is the sum through $X$ of
$$H^{e+1}+H^e V/(2q).$$
Indeed $v>0$ and the number of possible $y$ is at most $1+v/(2q)$. One can restrict the same calculation to forced lists, replacing $H^{e+1}$ with $hH^e$ there.

### Peaks from conditional counts

For $q\le256$ and $X\le4096$ for singles or $X\le1024$ for pairs, take a second bound. At fixed $b$ tabulate the signed sum for
$$e q u < i\le e q u+v$$
by suffix summation in $v$. Use the arrays of single and pair counts, once on all lists and once on forced lists. The desired index starts at $\lceil q(ab+2-t)\rceil$ and increases by $2q$ for successive $y$. Hence use a second suffix sum at stride $2q$, followed by the running maximum of its absolute value as $i$ decreases. Only positive $i$ through $(eq+1)b$ matter. A nonpositive start can be advanced to the first positive term.

[Samples.cpp](Samples.cpp) records each rise in this maximum at
$$r=\left\lceil\frac{24i}{(eq+1)b}\right\rceil.$$
The contribution can occur only if $q(ab+2-an)\le (eq+1)br/24$. Add each rise at the first grid endpoint satisfying this condition, then take cumulative sums. For a free-only question one can use the sum of the all-list and forced bounds by subtraction and the triangle inequality.

### Recursion

Repeat at most six times. Charge the forced lists separately, unless the question is free-only. On the free part write $b=2l+z$, $z\ge1$.

* When all marks are proper, sum over $z$ using $\mathcal U O(2a,e,q;\cdot)(n)$.
* For $e=1$ and $u=b$, the remaining sum is the free-only question with parameters $(a-1,0,q)$ at $\lfloor an/(a-1)\rfloor+1$. If outside the table, the nonnegative raw count also suffices.
* It remains to take $v=b$ with $u$ omitted or proper. Then $u\le b/2$ if present. Put $Y=\lfloor an/(a-e/2-1/q)\rfloor$. Use $(1+Y/(2q))T_e(Y/2)$ with the $T_e$ of [the sign calculation](Charges.md).

At odd $a$ the last case has $e=0$. One may instead use $\lceil a/2\rceil T(X)$. For each $y$ the allowed $b$ form an interval. The sign alternates against the nondecreasing count of free lists of length $b$, so the final count bounds its absolute sum. The upper endpoint $\lfloor(t-2y)/(a-1/q)\rfloor$ takes each value at most $\lceil a/2\rceil$ times.

### Another forced estimate for pairs

For $q\le256$ outside the exact range, further split by age $k$ of a switched first gap, individually tabulated runs of size $k=2,\ldots,6$, and the residual class. Use these upper bounds for $u/b$, with each of the first $k$ choices counted once.

| Class | Choices $j=1,\ldots,k-1$ | Choice $k$ and upper endpoint of the remaining uniform interval |
|---|---|---|
| Switched | $2/f_j$ | $2/f_k$ |
| Repeated | $(k+2-j)/(k+2)$ | $2/(k+2)$ |

Here the full choice $u=b$ is separate. Use $f_i$ from [the rank estimates](Steps.md). The remaining $h-k$ choices admit an upper integral over the interval from zero to the last bound, by nonincreasing gaps. Use mass $h$ and 12 upper samples. In the residual class use just that integral with upper endpoint one.

For a sample $\alpha$ bounding $u/b$, the full $v=b$ costs $1+b/(2q)$ per list through $X'=an/(a-\alpha-1/q)$. For proper $v$ use a bound $v/b\le\gamma$, with $\gamma=2/3,(k+1)/(k+2),1$ for the three classes respectively. Through $Y'=an/(a-\alpha-\gamma/q)$ charge
$$h+(U+V'h)b/(2q),$$
where $(U,V')$ bounds the sum of the normalized proper borders by $U+V'h$. Use the bounds in [the window method](../window/Movement.md) after removing the full border. On the residual class use $(0,1/2)$. In these products replace $b$ by the integer upper endpoint. Multiply also by $h$ for the uniform part as above.

## 3. Summing the displacements before taking absolute values

For $q=4\cdot2^i$ with $2\le i\le19$ define
$$J_q(x)=\sum_{j\ge1}E_q(x-8j/q).$$
This is useful because the contribution of proper marks on free lists to $E_8(t)$ is exactly $J_{16}(t/2)$. We bound the absolute value through each grid endpoint.

For fixed $x$ put $l=\lfloor qx/8\rfloor$ and $r=\lfloor qx\rfloor-8l$. For a single $m,v$ the multiplicity is
$$\left(\left\lfloor\frac{r+v}8\right\rfloor-\max(0,qm/8-l)\right)_+.$$
This follows by counting the positive integers $j$ directly. On a cell $(a,n]$ and for $m\le a$, take the signed sum of the first floor. At each $a<m\le M$ use the largest absolute signed sum over the possible integer subtractions inside the positive part. [Displacement.hpp](Displacement.hpp) obtains these by grouping equal floor values and summing twice from high to low. Maximize over all eight residues. Use single-border counts through 4,096. Beyond this, allow the nonnegative price $H+V/8$ through $M$, even including smaller lengths again. This gives both all-list and forced bounds, valid on the cell.

Use also the following recursion at $i<19$.

* The forced part has a second bound by summing $W_q^{\rm f}$ at the indicated arguments. An upper sum over the grid uses $q/8$ samples per unit length.
* Proper marks on free lists give a sum of $J_{2q}((x-y)/2)$ over excesses $y\ge1$. Apply $\mathcal U$.
* For free full marks use $(1+M/8)T(M/2)$. The displayed multiplicity at $v=m$ increases up to $qm/8=l$ and decreases thereafter. Hence the positive integer levels each select an interval of $m$. On each such interval the sign alternates against a nondecreasing free count bounded by $T(M/2)$.

Take running maxima after choosing the better estimate. Consequently $W_8(n)$ admits the additional bound
$$W_8^{\rm f}(n)+T(M/2)+\sup_{x\le n/2}|J_{16}(x)|.$$
The comparison uses this and the original estimate. The $n$ used for this last formula is even whenever beyond the exact range.
