# The digit difference problem

[OEIS A087597](https://oeis.org/A087597) asks whether there are infinitely many triangular numbers whose adjacent decimal digit differences, concatenated in order, also give a triangular number. The map is [A040115](https://oeis.org/A040115). A difference means the absolute difference of two consecutive digits. The offset of the list is 1, with 0 the first term.

The [Lean statement](../../statements/oeis-a087597.lean) uses the set of natural numbers $m$ that are triangular and have a triangular image. It asks for this set to be infinite. The list of terms records its elements in increasing order, so each assertion implies the other. The code stores digits with the units digit first. Taking consecutive differences in that order and evaluating them with units first gives exactly the stated map. The usual leading zeros on the resulting list disappear on conversion to a number.

At the boundary both zero and a single decimal digit have an empty difference list, which gives zero. The index zero is allowed in $T_i=i(i+1)/2$, and that division is exact. Thus 0 and 1 are terms. For an ordinary example, $171=T_{18}$ gives $66=T_{11}$. An internal zero matters, as $105=T_{14}$ gives $15=T_5$.

The [reduction by @YizhiJiao](../../reductions/oeis-a087597.R1.lean) proposes inserting two repeating blocks of the same width in a fixed word. Its H1 is the interpolation rule. The remaining H2 asks for two positive increments and a matching pair of triangular indices at each of three repetitions, with indices of the prescribed form. This is a sufficient construction. Failure of that construction would leave the original question open.
