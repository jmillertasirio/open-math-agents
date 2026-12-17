# Removing the large-width exception

Put $P=56{,}598{,}313$, $M=P^2$. Call a prime **outside** if $p>487$, $p\ne P$ and $p^2\mid10^{p-1}-1$.

**Claim.** Every H2 certificate requires an outside prime. The same holds for any finite collection of nonempty cyclic decimal words with a square joint denominator and at least one nonconstant word. In the latter case the square of an outside prime divides the reduced denominator of a single word, hence also $10^w-1$ for its individual width $w$.

The proof below reduces this to one finite question about decimal digits. [Checks.lean](../Checks.lean) proves the implication from either of two explicit finite tests. The last section gives the exhaustive integer algorithms and explains why they check the required statement. The [run instructions and counts](README.md) cover both. The large enumerations are outside Lean.

## From many words to one pair

For each word use
$$
q_i=\frac{10^{w_i}-1}{\gcd(10^{w_i}-1,B_i,E_i)}
$$
where $B_i$ is its value and $E_i$ its cyclic digit differences. See [the word argument](../Words.md). Put $Q=\operatorname{lcm}_i q_i$. For H2 directly take the upper block from the [leading coefficient argument](../Proof.md). In either application $Q$ is a square and $Q\nmid9$.

Each $q_i$ either divides 11, covering an all-nines difference word, or is the denominator of a reduced pair $x/q_i,y/q_i$. Here reduced means $\gcd(q_i,x,y)=1$. In this orientation each output digit is the difference of the input digit and its successor. Every $q_i$ satisfies the period theorem of [the earlier argument](../Proof.md#the-period-theorem), including divisors of 11. The period theorem passes directly to $Q$. Every prime power in $Q$ divides at least one $q_i$, by taking the maximum valuation.

Consequently the prime-factor argument applies to $Q$. For the exclusion of 487, one only needs a single pair whose denominator is divisible by $487^2$ and divides $3^6\cdot487^2$. Such a pair exists if the largest prime of $Q$ is 487. See [Collection.lean](../Collection.lean) and [Blocks.lean](../Blocks.lean). Thus the largest prime of $Q$ is a base-ten Wieferich prime greater than 487.

## A fourth root that fixes everything else

Suppose no outside prime divides $Q$. Then its largest prime is $P$. By descending through the primes of $Q$, every prime factor belongs to
$$
\{3,7,11,13,23,31,127,487,599,P\}.
$$
In fact a prime $p\mid Q$ must satisfy $p^2\mid10^{p-1}-1$ or divide $s-1$ for some larger prime $s\mid Q$. The first option gives only $3,487,P$ under our supposition, using the table below 487. The second keeps us in this list since
$$
P-1=2^3\cdot3\cdot31\cdot127\cdot599
$$
and $Q$ is coprime to ten. Moreover $P^3\nmid Q$, since the largest-prime test with exponent three would require $10^{P-1}\equiv1\pmod{P^3}$, whereas the residue is $28699681514050945492243$.

Define
$$
K=395805367167210,\qquad H=1154745390822023.
$$
Binary powering gives $10^K\equiv H\pmod M$, $H^2\equiv-1\pmod M$ and $10^K\equiv1$ modulo every other prime on the list. In particular, every prime of $Q$ divides $10^{4K}-1$ and hence $Q\mid10^{4K}-1$ by the period theorem.

Choose one pair with denominator $q=MR$ dividing $Q$. It exists since $M\mid Q$ and no divisor of 11 can supply that prime power. We have $\gcd(M,R)=1$ and $10^K\equiv1\pmod R$. For the latter conclusion, the cofactor
$$
(10^K+1)(10^{2K}+1)
$$
of $10^K-1$ in $10^{4K}-1$ is coprime to $R$, as it is congruent to 4 at each prime divisor of $R$. These steps are checked in [Support.lean](../Support.lean) and [Split.lean](../Split.lean).

## Four simultaneous copies

Write $z=10^K$. Choose $u$ such that $x\equiv Ru\pmod M$. This $u$ is nonzero modulo $M$. Otherwise $zx\equiv x\pmod q$, so the output is fixed as well, since the input determines its entire digit sequence. In particular $Hy\equiv y\pmod P$, forcing $P\mid y$ since $H\not\equiv1\pmod P$. This contradicts joint reduction.

The input fractions obtained by multiplying $x/q$ by $1,z^2,z,z^3$, in that order, have fractional parts
$$
\left\{t+\frac uM\right\},\
\left\{t-\frac uM\right\},\
\left\{t+\frac vM\right\},\
\left\{t-\frac vM\right\},
\qquad v=Hu\bmod M,
$$
where braces denote fractional part and $t=\{x/q-u/M\}$. This follows by reducing modulo both $M$ and $R$. The four output fractions have the same signed sum zero modulo one, since
$$
1+z^2\equiv z+z^3\pmod q .
$$
At every digit position $i$, take their four fractional parts after shifting $i$ places. The sum of the first two minus the last two is an integer $c_i$ strictly between $-2$ and 2. Write $a_i,b_i,d_i,e_i$ for the corresponding **input** digits. Multiplying the output fractions by 10 and subtracting their leading digits gives
$$
c_{i+1}=10c_i-\Delta_i,\qquad
\Delta_i=|a_i-a_{i+1}|+|b_i-b_{i+1}|-|d_i-d_{i+1}|-|e_i-e_{i+1}|.
$$
Every $c_i$ belongs to $\{-1,0,1\}$. In particular all the constraints can be tested on the inputs alone. We allow *any* common shift $t$ and any initial carry in this set. This enlarges the search.

Multiplication by ten has order $P-1$ modulo $P$. Rotate the pair together to put $u$ into any desired nonzero class $r\bmod P$ if $P\nmid u$. If $P\mid u$ we can similarly arrange $u=rP$ modulo $M$. With $0<r<P$ this gives
$$
u=r+Pj \quad(0\le j<P),\qquad\text{or}\qquad u=rP .
$$
See [Represent.lean](../Represent.lean), [Trial.lean](../Trial.lean) and [Force.lean](../Force.lean).

## The exact finite question

For $n$ comparisons, take $N=n+1$ input digits. Every shift $t\in[0,1)$ is equivalent on this window to
$$
\frac{\lfloor M\,10^N t\rfloor}{M\,10^N}.
$$
Indeed, the four added shifts are multiples of $1/M$. Rounding down on this grid preserves the floor of each translated value times $10^j$ for $1\le j\le N$. This includes equality at a decimal boundary. Thus [Window](../Window.lean) asks for one integer $0\le A<M10^N$ and a string of $N$ carries. Use $t=A/(M10^N)$, compare $n$ adjacent digit pairs, and require the displayed recurrence throughout. [Carry.lean](../Carry.lean) and [Snap.lean](../Snap.lean) justify the test.

* **Forward** starts from each representative with $r=3$ and asks for this window starting there.
* **Backward** uses $r=1$ and places the representative at the position just **after** the $N$ input digits. Shift $u$ backwards $N$ steps before applying the same window test. This is legitimate because multiplication by ten is invertible modulo $q$. The full rotation can go backwards as well as forwards. The preceding residue from a current residue $u$ is
  $$
  \operatorname{prev}(u)=(u+(u\bmod10)M)/10
  $$
  since $M\equiv9\pmod{10}$. Its leading digit as a fraction over $M$ is $u\bmod10$.

For either convention, failure at a shorter window implies failure at a longer window by restriction to a prefix or suffix. [Checks.lean](../Checks.lean) states the two finite propositions separately. Each alone suffices.

## Exhaust the windows without iterating over the full grid

The four nonzero residues $u,-u,v,-v$ are distinct modulo $M$. Equality up to sign between $u$ and $v$ would imply $u\equiv H^2u\equiv-u$, impossible since $M$ is odd. This holds after any number of shifts. In either direction, the four possible thresholds split a common fractional suffix into five half-open intervals. A carry into the preceding position occurs for shift $s/M$ exactly when the suffix is **at least** $1-s/M$.

### Forward search

[forward.cpp](forward.cpp) uses a state consisting of a common-shift digit, the interval containing the common suffix just after it, and $c_i$. There are $10\cdot5\cdot3=150$ possibilities. All are allowed initially.

For the step at $i$, use the first two digits of each of $u_i/M,v_i/M$ and the order of the four remainders after those two digits. The other two shifts have complementary digits because none terminates. The remainder order has eight possibilities, determined by which of the two positive shifts are above $1/2$ and which complementary pair is closer to 0 and 1. The program replaces these four remainders by ranks $1/5,2/5,3/5,4/5$.

Enumerate two common-shift digits and one of the five suffix intervals. Use its lower endpoint after rank replacement. This preserves all carries. In detail, the choice of interval determines which of the four additions carry at the very end. Given those bits and the second digit, the second output of each addition and its carry to the first digit are determined. Those four new carry bits specify the old interval, since they say exactly which thresholds have been crossed. The order one step earlier is determined by the second digits, using remainder rank to break any ties. Finally the first digit gives the first output of each addition. These are the input digits used for $\Delta_i$.

The code builds a table of successors for each of the $10^4\cdot8$ patterns. Retain an edge only when $10c_i-\Delta_i$ is a permitted next carry. A genuine common shift supplies one such edge at every step. Even if joining edges enlarged the allowed set, it could not erase this path. Starting from all states, the reachable set becomes empty in at most 317 comparisons for every representative.

### Backward search

[backward.cpp](backward.cpp) keeps the four actual input digits at the current position, the four carries into the position on their left, and the current signed carry. Start after the last digit, trying the five suffix intervals by their exact lower endpoints. For each, prepend a digit $b$ of the common shift. With the known four shift digits $s_j$ and carry bits $\epsilon_j$, the sums
$$
b+s_j+\epsilon_j
$$
give the actual digits modulo ten and the new carry bits by division by ten. For the last digit this is done for all ten choices of $b$ and all three values of the final signed carry.

Each further step prepends another digit, using the predecessor formula above. The two adjacent columns determine $\Delta$. Require $\Delta+c_{\rm right}$ divisible by ten. The quotient is the new signed carry and belongs to $\{-1,0,1\}$ because $|\Delta+c_{\rm right}|\le19$. For fixed incoming mask, common digit and new signed carry, every piece of data needed for the next step is identical. This gives at most $16\cdot10\cdot3=480$ keys at each step. All legal choices have been included, and every representative runs out of states by comparison 332.

Both searches use only integer arithmetic. Residue updates are bounded by $10M$ and the product $Hu$ is reduced without forming it at full width. One program splits off multiples of $P$, the other uses binary doubling. See [probe.cpp](probe.cpp) for comparisons on the same windows and direct checks of the small tables.
