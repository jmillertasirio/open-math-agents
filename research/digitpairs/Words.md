# Repeating words, with or without a common width

Consider a fixed decimal expression

$$
A_0\,B_1^h\,A_1\,B_2^h\cdots B_s^h\,A_s
$$

where the powers mean **concatenation**. Each $B_i$ is a nonempty word of width $w_i$. The $A_i$ are fixed and may be empty. Denote the represented number by $m_h$ and the adjacent absolute digit difference map by $D$. A hit means both $m_h$ and $D(m_h)$ are triangular.

Put $g=\gcd_i w_i$. Suppose the expression represents unbounded numbers and has infinitely many hits. The following restrictions hold.

1. If some $B_i$ contains two different digits, **one individual width** $w_i$ must admit a prime $p>487$, different from $56{,}598{,}313$, with
   $$
   p^2\mid10^{p-1}-1,\qquad p^2\mid10^{w_i}-1.
   $$
2. If every $B_i$ is a repdigit then there must be **at least six repeated blocks** and $\sum_i w_i/g\ge 8$.
3. In particular, for at most seven equal-width blocks, infinitely many hits would require a base-ten Wieferich prime outside the three entries used for comparison in [OEIS A045616](https://oeis.org/A045616).

These statements include subsequences of exponents without any regularity assumption. A block repeated $ah+b$ times with $a>0$ can also be used by grouping copies and, if necessary, translating $h$ by a fixed amount. The proof combines the formal work on cyclic words with two computer-assisted arguments. No claim about the completeness of the prime list is needed.

## Read the expression as two polynomials

Index repeated blocks in their order **from the right** for the rest of the proof. Put $X=10^{gh}$, $d_i=w_i/g$, $W_i=10^{w_i}-1$. Let $s_i$ be the sum of the $d_j$ strictly to the right of block $i$, and $e_i$ the number of fixed digits to its right. Write $b_i$ for the value of $B_i$ including the padding implicit in its width. Then the block contributes

$$
10^{e_i} X^{s_i}(X^{d_i}-1)\frac{b_i}{W_i}.
$$

Fixed digits contribute monomials with integer coefficients. Thus $m_h=f(X)$ with $f\in\mathbb Q[X]$ of degree at most $\sum_i d_i$.

For the output, replace each digit by its difference from the one immediately to its right, assigning zero at the units position. This gives $10D(m_h)$ for a word without left padding. For a repeated block use the cyclic differences, with the rightmost digit compared to the leftmost. Write $E'_i$ for the value of this word. The same formula holds with $E'_i$ in place of $b_i$, up to a correction to the **last** digit of the entire run. That correction is an integer times $10^{e_i}X^{s_i}$, because for $h\ge1$ its neighbor is fixed. The differences at fixed digits also give monomials.

If a word starts with padding zeros, remove the spurious difference from the last padding zero to the first nonzero digit. The first nonzero digit is in the same fixed part or the same position of the first copy of the same repeated block for every $h\ge1$. Its contribution to remove is a fixed digit times $10^{ah+b}$ with $a$ a nonnegative multiple of $g$ and $b$ a fixed integer. Its coefficient in $X$ has denominator supported only at 2 and 5. An all-zero word would give bounded values. Therefore $D(m_h)=d(X)$ for another rational polynomial of degree at most $\sum_i d_i$.

## The joint denominator is exact

Ignore factors of 2 and 5 in denominators. For each block set

$$
q_i=\frac{W_i}{\gcd(W_i,b_i,E'_i)},\qquad Q=\operatorname{lcm}_i q_i.
$$

The cyclic word in [Block.den](Blocks.lean) pairs each digit with the digit on the other side, putting the wraparound difference at the most significant position. This is a one-place rotation of $E'_i$. Multiplication by ten is invertible modulo $W_i$, so both conventions give the same $q_i$.

The formulas show that denominators of the coefficients of $f,d$ divide $Q$, after ignoring 2 and 5. Conversely, sum the coefficients of degrees $0$ through $s_i+d_i-1$. Every block to the right has both endpoints in that sum, and every block to the left has neither. The only nonintegral contribution away from 2 and 5 is $-10^{e_i}b_i/W_i$ for $f$, and $-10^{e_i}E'_i/W_i$ for $10d$. Their common denominator contains $q_i$. This proves equality with $Q$.

Both $8f+1$ and $8d+1$ have nonzero constant term. Indeed, a rational polynomial taking integer values at arbitrarily large powers of ten has a constant coefficient integral at 2. The nonconstant terms are all integral at 2 at sufficiently large powers. At every hit both polynomials take square values. By the [square-value lemma using Siegel's theorem](cubic/Proof.md#square-values-along-powers) they are rational polynomial squares.

For any prime away from 2 and 5, a rational polynomial square has even minimum coefficient valuation. To see this, divide the root by the power of the prime given by its minimum valuation. Its reduction modulo the prime is a nonzero polynomial, so its square remains nonzero. Multiplying by 8 and adding 1 preserves the negative minimum valuation of either original polynomial whenever there is a denominator at that prime. Thus **$Q$ is a square**, even when the individual $q_i$ are not.

## Apply the two obstructions

For a nonconstant block, [Block.widths](Blocks.lean) already gives the alternative that some individual width is divisible by $56{,}598{,}312$ or that the required outside prime exists. This part of the block argument is fully proved in Lean. [The four-rotation check](rotations/README.md) removes the width exception, via [checked_blocks](Checks.lean). The implication from the stated finite test is formal. The large test itself is checked by two C++ searches. Taking the finite set of the words here discards duplicates without changing the lcm.

If every repeated block is a repdigit, then $Q\mid 9$. Write $8f+1=L^2$. The same minimum-valuation argument shows that the coefficients of $L$ have denominators dividing $3\cdot10^r$ for some $r\ge0$. Suppose $\sum_i d_i\le7$. Since $f$ is nonconstant of even degree, $L$ has degree 1, 2 or 3. Put $P(T)=3L(10^r T)$. All nonconstant coefficients are integral. For any hit with $gh>r$, the value at $T=10^{gh-r}$ is an integer, giving integrality also of the constant coefficient. But then

$$
m_h=\frac{P(10^{gh-r})^2-9}{72}
$$

for infinitely many hits, contradicting the [cubic obstruction](cubic/README.md). For the count of blocks, the argument giving $P$ works regardless of degree. All exponents present in $f$ are among the $s+1$ partial sums of $d_i$ starting at zero. This follows from the block formula, because a fixed digit is shifted by just the repeated blocks to its right. Hence $P^2=9(8f(10^r T)+1)$ has at most $s+1$ terms. The [sparse square argument](Sparse.md) proves it must have at least seven, so $s\ge6$. This proves the second restriction.

## A test for a rational polynomial of any denominator

Suppose $f\in\mathbb Q[X]$ is nonconstant. Let $q$ be the least common denominator of its coefficients after removing the factors 2 and 5. Let $w$ be the order of ten modulo $q$, with $w=1$ for $q=1$. If $f(10^k)$ gives a term of A087597 for infinitely many $k$, then

* either $q\mid9$ and $\deg f\ge8$,
* or $q$ is a square and there is a prime $p>487$ outside the three listed above with $p^2\mid10^{p-1}-1$ and $p^2\mid10^w-1$.

Indeed, the square-value lemma and valuation argument already give $8f+1=L^2$ and $q$ square. For $q\mid9$, the cubic argument applies directly as before. To deal with every other $q$, we spell out why a finite collection of fixed words suffices. No assumption on the digits of the coefficients is needed.

Multiply $f$ by $10^r$ to clear powers of 2 and 5. Write $Z=10^r f(X)=\sum_{i=0}^d c_i X^i$ at $X=10^k$. Restrict to a residue of $k$ modulo $w$ with infinitely many hits. For $0\le i\le d$, the fractional part of

$$
S_i=\sum_{j=i}^d c_j X^{j-i}
$$

is fixed. The lower terms in $Z/X^i$ tend to zero with an eventually constant sign. Thus $\rho_i=S_i-\lfloor Z/X^i\rfloor$ is fixed for sufficiently large $k$. It is the fractional part of $S_i$ unless that part is zero and the lower terms are negative, in which case it is 1. In particular $\rho_0=0$ since $Z$ is integral at the hits. Every $\rho_i$ belongs to $[0,1]$ with denominator dividing $q$.

The leading part $\lfloor Z/X^d\rfloor$ is fixed. The $i$th padded base-$X$ digit, for $0\le i<d$, is

$$
\lfloor Z/X^i\rfloor-X\lfloor Z/X^{i+1}\rfloor
   =X\rho_{i+1}+c_i-\rho_i .
$$

Choose a fixed $L\ge r$ with $10^{-L}|c_i-\rho_i|<1/q$ for every $i$. If $0<\rho_{i+1}<1$, the first $k-L$ places of this digit are the first $k-L$ decimal digits of $\rho_{i+1}$, since $10^{k-L}\rho_{i+1}$ stays at distance at least $1/q$ from any integer. Its last $L$ places are fixed, because the fractional part of $10^{k-L}\rho_{i+1}$ is fixed. For $\rho_{i+1}=0$ or 1, the same decomposition holds with an initial run of zeros or nines, using the fact that the digit lies in $[0,X)$.

Each prefix is therefore periodic with period dividing $w$. Write $k-L=wh+s$ with $s$ fixed. Group each prefix as $h$ copies of a width-$w$ word and $s$ fixed digits. Dropping the $r$ trailing zeros of $Z$ affects only a fixed suffix. We have exactly the kind of repeated word considered above. If all repeated blocks were repdigits, the coefficient denominators of $f(10^{L+s}X)$ away from 2 and 5 would divide 9 by the block formula and polynomial identity on infinitely many points. Those denominators have lcm $q$. So for $q\nmid9$ there must be a nonconstant block, proving the second alternative.
