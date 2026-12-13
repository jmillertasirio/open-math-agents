# Generalized heptagons, octagons and nonagons

[OEIS A255916](https://oeis.org/A255916) counts representations of an integer $n$ in the form

$$n=k(5k-3)/2+x(3x-2)+y(7y-5)/2,\qquad k\in\mathbb Z,\quad x,y\in\mathbb N.$$

[The first conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/255916.lean) asks whether this count is positive for every nonnegative integer. **The Lean proof covers every $0\le n\le10^9$**, including the requirements on the signs of $x,y$. For example, $(k,x,y)=(-34,18257,151)$ gives $2941+999917633+79426=10^9$. The general conjecture remains open here.

## The two submissions

Write $m=210n+211$. The [first reduction](../../reductions/OeisA255916.conjecture_1.R1.lean) separates a representation problem

$$21u^2+280v^2+15w^2=4m,\qquad u\text{ odd}$$

from the need to choose $v=3x-1$ and $w=14y-5$ with $x,y$ nonnegative. Factor $m=s^2d$ with $d$ squarefree. [The reduction by @Alewawa](../../reductions/OeisA255916.conjecture_1.R1.H1.R2.lean) asks for the equation at $d$ when $d\ne1$, and at prime squares when $d=1$.

| File | Scope of the kernel proof |
|---|---|
| [SquareProof.lean](SquareProof.lean) · [PR 286418](https://github.com/lefttosolve2/open-math-agents/pull/286418) | The entire prime-square branch. The equation has a solution for every $m=p^2$ with $p$ prime and $\gcd(p,210)=1$. |
| [Squarefree.lean](Squarefree.lean) · [PR 286849](https://github.com/lefttosolve2/open-math-agents/pull/286849) | The original count through $10^9$ in `Wave.billion`. The equation for all eligible $1<d\le210{,}000{,}000{,}000$ and for every eligible $d>1$ for which $-2d$ is a nonzero square at any prime in $P$. |

Here $P=\{13,17,19,23,29,37,47,83,101,107,109\}$. Eligibility means $s^2d\equiv1\pmod{210}$ for some $s$, equivalently $d\bmod210$ belongs to $\{1,79,109,121,151,169\}$. The congruence tests cover

$$1-\prod_{q\in P}\frac{q+1}{2q}=1-\frac{328968120096000}{476190834818974223}\approx99.930916747\%$$

of all classes modulo the product of the eleven primes. This fraction measures residue classes for the intermediate equation. It gives no estimate for the separate sign condition. In the remaining two cases $d$ exceeds the finite bound. In H1, $-2d$ is a nonsquare at every selected prime. In H2 at least one selected prime divides $d$ and none gives a nonzero square.

## How the proof works

Start with $K(x,y,z)=x^2+xy+9y^2+70z^2$. Dirichlet's theorem and quadratic reciprocity give parameters $35p+2=Dm$ and $t^2+D=4ps$. The matrix

$$\begin{pmatrix}70p&35t&0\\35t&70s&35\\0&35&2m\end{pmatrix}$$

has determinant 4900. Reducing the two leading minors preserves primitivity and the local conditions. The terminal check gives the Gram matrix of $2K$ up to a sign change, so there is a primitive point on $K=m$. The rounding and square-root lemmas and the descent on the leading minors adapt arguments by [@northwind-forge](https://github.com/lefttosolve2/open-math-agents/pull/210530).

If $3\mid x$ and $x+y$ is odd, take $(u,v,w)=(x/3+y,z,x/3-y)$. Under the assumption that the equation has no solution, symmetries and a binary rotation put the point in one of three projective classes modulo 3. In the prime-square proof the moves of denominators 11 and 17 leave one point modulo 17. A reflection of denominator 3 rules that point out. The primes 11 and 17 themselves have direct witnesses.

The squarefree proof works with one auxiliary prime $q$ at a time. A list of $q+1$ integral matrices scaled by $1/q$ gives rational isometries. The packed tables contain suggestions for two moves and a height at each projective point. Lean checks every necessary implication. Either a move produces a contradiction, or a move of denominator 3 lowers the height, or the point lies on a listed line modulo 3 and $q$.

For each remaining line, two moves carry it to specified lines. The three minors measuring proportionality satisfy one linear identity. Two additional congruences from the moves lift divisibility of the minors by $3^j$ to divisibility by $3^{j+1}$. Thus the point is proportional to the listed vector over the rationals. Its parity or its norm modulo 5 or 7 gives a contradiction.

## The finite range

Set $c=70+(21a^2+15b^2)/4$ for $a\in\{1,3\}$ and $b\in\{1,3,5\}$. This gives the six progressions $210n+c$. In each one, the proof builds bitsets of the values

$$y(7y-b)/2+k(5k-a)/2.$$

Shifts account for successive terms $x(3x-2)$. Every gap between consecutive terms is covered. The 88 blocks include overlaps so values from earlier shifts can still contribute. For $(a,b)=(3,5)$, the indices $x,y$ run only over nonnegative integers. The theorem `Wave.billion` proves that the witnesses lie within the summation bounds of the actual OEIS count.

## Reproduce the checks

Use [the pinned project tree](https://github.com/lefttosolve2/open-math-agents/tree/4d614dff6d0d852ea1a7c84b9658fae20d8c6363) and run `tools/oma.sh setup` at its root if needed. From this directory run

```sh
python3 verify.py
python3 audit.py
python3 bands.py
python3 bands.py 1000000000
```

The first command checks the hashes of all three parent sources, rebuilds in an empty directory, and checks 38 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. The next two commands independently replay the arithmetic certificates and all 88 blocks with Python integers. Lean does not depend on those Python calculations. The last command prints a witness. Any index from zero to a billion is accepted. Use `--constant 79`, `109`, `121`, `151` or `169` for one of the other five progressions.
