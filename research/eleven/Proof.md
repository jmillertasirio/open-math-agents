# How the reduction works

Let $U(k)=k(9k-7)/2$ for $k\ge0$ and $D=72n+49$. The upstream target asks for a prime list of product $m$ and an index $k$ with $n=m+U(k)$. Each prime must be at most one plus the sum of divisors of the preceding product. The list may be empty. Call a number with such a list a **chain product**.

[Hendecagonal.lean](Hendecagonal.lean) proves the restrictions below. [Listed.lean](Listed.lean) converts a chain product to a practical number using the [parent reduction](../../reductions/oeis-a373615.R1.lean) and [its first step](../../proofs/oeis-a373615.R1.H1.lean). See [the finite checks](Finite.md) for the full list of exceptions through $2\,592\,000\,000$.

## Extending a chain

Write $\sigma(m)$ for the sum of divisors of $m$. If $m$ is a chain product and $1\le c\le \sigma(m)+1$, then $mc$ is also a chain product. Repeatedly append the least prime factor of the unprocessed part of $c$. The sum of divisors never decreases when passing to a positive multiple. The same argument permits any power of $c$. In particular $2^a3^b$ is a chain product whenever $a\ge1$.

We also use $\sigma(cm)\ge c\sigma(m)$ for all positive $m,c$. Multiplying the divisors of $m$ by $c$ gives distinct divisors of $cm$.

## Short windows of roots

Separate the two index parities by setting

$$F(u)=U(2u)=18u^2-7u,\qquad G(v)=U(2v+1)=18v^2+11v+1.$$

The polynomial $F$ permutes the residues modulo $2^a3^b$. The factor $18(u+v)-7$ in $F(u)-F(v)$ is a unit there. For the other primes we use

$$72F(u)+49=(36u-7)^2.$$

Choose a power of two $z\ge2$ so the input falls in a band $18L^2z^2\le n\le18H^2z^2$. Suppose one of $F,G$ takes the value $n$ modulo $zN$ at $r+zX$ with $0\le r<z$. Fix $m\mid N$ with $2m$ a chain product, and let $w\le\sigma(2m)$. The lemma **window** gives a representation if

$$j=X\bmod m<L,\qquad 18H^2\le \lfloor mw/2\rfloor+F(j).$$

Indeed, at $v=r+zj$ the same polynomial gives a value $P$ congruent to $n$ modulo $zm$. Both parities satisfy $z^2F(j)\le P<18(v+1)^2\le18z^2L^2$. Thus $n-P=zmq$ with $1\le q\le zw/2$. The divisor sum of $zm$ is at least $(z/2)w$. This proves that $zmq$ is a chain product.

The test can use odd values of $m$ because $z$ supplies a factor of two. For each tested $m=2^a3^bc$, the seed records the extra factor $c$, the weight used for its divisors, and the bound needed to append it. A bit interval starts at a proposed lower endpoint satisfying the last inequality and ends before $\min(m,L)$. The integer square root used to propose the endpoint does not enter the correctness proof.

## A rectangle of even roots and its odd partners

Write $M=2^A3^B$, $K=2^AQ$, $N=MQ$. For the odd primes $p$ in these tests, a **simple root** is a nonzero solution of $x^2\equiv D\bmod p$.

* For $Q=5,49,121$ the simple-root test at $5,7,11$, respectively, supplies two distinct roots modulo the underlying prime. In the last two cases Lean checks the lifts modulo the square. The Chinese remainder theorem combines them with the smooth root modulo $zM$. After choosing the shorter arc, the quotient positions are $X$ and $X+Md$ with $1\le d\le Q/2$ and $d$ coprime to $Q$.
* For $Q=pr$ with two distinct primes, use two roots at each prime, allowing one repeated root if $p\mid D$. The four quotient positions are $X,X+S,X+T,X+S+T$ with $S=Mrd$ and $T=Mpe$. Here $d$ and $e$ are the shorter differences modulo $p$ and $r$. A repeated root gives $d=0$. For the single prime-power test set $S=Md,T=0$.

Only the two opposite corners are needed to recover the other two. Each middle corner has the correct residue modulo one factor from each end. The proof also uses

$$G(v)-F(u)=(2v+1-2u)(9(u+v)+1).$$

Impose the first factor modulo $3^B$ and the second modulo $zK$. This gives odd-indexed roots with the same two shifts. Write their starting position as $r'+zY$. With $0\le r,r'<z$ there is an integer $s=(9(r+r')+1)/z$ satisfying

$$1\le s<18,\qquad 3\nmid s,\qquad 9(X+S+T+Y)+s\equiv0\pmod K.$$

Reading the odd roots in reverse, from $V\equiv-1-Y-S-T\bmod N$, preserves both shifts. Now $V\equiv X+Is-1\bmod K$ for $9I\equiv1\bmod K$. A successful interval $[\ell,h)$ is read as $[m-h,m-\ell)$ in reverse.

## Checking all quotient residues

For each power of three, the checker builds a mask for period $P=2^a3^bQ$. It combines shorter periods by doubling, then removes positions where at least one of the four shifts succeeds. To move a set of possible failures from period $P$ to period $P'$, project it onto the residues modulo $\gcd(P,P')$ and take the full preimage modulo $P'$. Every actual failure survives this operation.

The final period divides $K$. Either no even failure remains, or the even and odd failure masks must be disjoint under each of the twelve possible translations $Is-1$. This is a sufficient test, so any missed witness could only make the test harder to pass. The adjacent bands cover from a chosen $L$ through $2L$. Choosing $z$ then covers all $n\ge18(2L)^2$. The largest starting value used is $L=6000$.

## What remains modulo the seven primes

[Count.lean](Count.lean) proves the exact count. The three small primes are $5,7,11$. The four others are $13,17,19,23$. A residue is covered if there is a simple root at a small prime, if a small prime divides $D$ and there is a simple root at one of the other four, or if there are simple roots at two or more of the other four.

For the complement, the three groups give the following counts.

| Modulus | First case | Count | Second case | Count |
| --- | --- | ---: | --- | ---: |
| $385$ | No small simple root | 72 | Also no small divisor | 30 |
| $221$ | No simple root | 63 | Exactly one | 110 |
| $437$ | No simple root | 120 | Exactly one | 218 |

The groups are coprime. We can choose zero or one simple root among the four larger primes, with the latter choice requiring no small divisor. The Chinese remainder theorem gives

$$72\cdot63\cdot120+30(110\cdot120+63\cdot218)=1\,352\,340.$$

All other $35\,829\,805$ classes modulo $37\,182\,145$ are covered above $105\,712$. This fraction measures the coverage of this modular test. Other methods can still work in any of the surviving classes.

## Removing square divisors

Suppose $d\ge5$ and $d^2\mid D$. A solution of $36x\equiv7\bmod d$ automatically satisfies $F(x)\equiv n\bmod d^2$. The modulus $d$ is coprime to $72$. Combine the linear congruence with the smooth root modulo $m$ to get $x<md$ with $F(x)\equiv n\bmod md^2$.

Use $m=2^a r$ in three adjoining intervals. The last column is the divisor sum before scaling.

| Lower base $r$ | Upper base $t$ | $\sigma(r)$ |
| ---: | ---: | ---: |
| 72 | 96 | 195 |
| 96 | 108 | 252 |
| 108 | 144 | 280 |

For $n>2\,592\,000\,000$ with $5d^4\le n$, the proof chooses a row with $18(md)^2\le n\le18(2^a td)^2$. This ensures $F(x)<n$. Writing $w=\sigma(r)$, the verified inequalities $18t^2\le5w^2$ and $18t^2\le25rw$ imply $d\le2^aw$ and $(n-F(x))/(md^2)\le d^2\,2^aw$. Both copies of $d$ and the last quotient can therefore be appended.

A new exception would satisfy $n<5p^4$ for every prime $p$ with $p^2\mid D$, so $p\ge151$. Writing $D=tp^2$ gives $t<360p^2$. Removing any product of such squares preserves the modular restrictions and gives a cofactor congruent to $1\bmod24$. The first possible cofactor is $3097$, by direct Lean checks of the 129 preceding candidates and of 3097 itself.

If $(pr)^2\mid D$ with $p\le r$ prime, removing just $p^2$ would leave at least $3097r^2$, a contradiction. This includes $p=r$. Thus the remaining cases are squarefree $D$, or $D=tp^2$ with squarefree $t$. A prime cube remains possible in the second case when $p\mid t$.
