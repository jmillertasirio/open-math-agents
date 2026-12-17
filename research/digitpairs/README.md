# A restriction on the digit construction for A087597

[The open question](https://oeis.org/A087597) asks whether infinitely many triangular numbers have a triangular number as their string of adjacent digit differences. For instance, $171$ and its image $66$ are both triangular. See [scope and conventions](Scope.md).

The [two-block construction by @YizhiJiao](../../reductions/oeis-a087597.R1.lean) would prove infinitude from three samples. Its remaining condition is called H2. **Every H2 certificate with block width $w$ has at least one of the following properties.**

* $56{,}598{,}312$ divides $w$.
* There is a prime $p>487$, different from $56{,}598{,}313$, with
  $$p^2\mid 10^{p-1}-1 \quad\text{and}\quad p^2\mid 10^w-1.$$

Thus even a very long search over blocks shorter than 56,598,312 digits would require a base-ten Wieferich prime outside the three entries $3,487,56598313$ in [OEIS A045616](https://oeis.org/A045616). The argument makes no assumption that the list is complete. It gives a necessary condition, leaves the existence of an H2 certificate unresolved and does not decide the original infinitude question.

## Lean results

* [Result.lean](Result.lean) proves the disjunction for **every** set of sample data by reusing the hypotheses of H2 verbatim. The main theorem is `DigitPairs.sample_width`. The same conclusion already follows from the two leading equations.
* [Witness.lean](Witness.lean) converts the actual project proposition H2 to constraints on decimal fractions. [Exclude.lean](Exclude.lean) shows that the largest prime in the reduced common denominator is greater than 487 and satisfies the square divisibilities above.
* [Radical.lean](Radical.lean) proves a more general fact. For two purely periodic decimal expansions where every output digit is the absolute difference of the corresponding input digit and its successor, let $Q$ be their least common denominator. If every prime divisor of $Q$ divides $10^t-1$ with $t>0$, then $Q$ itself divides $10^t-1$. The denominator need not be a square for this part.

[Proof.md](Proof.md) explains the steps and the small finite tests. The computation in [Census.lean](Census.lean) is checked by kernel reduction, with a separate reproducible audit in Python. No finite search over possible leading or trailing fixed parts is used.

## Reproduction

Use the repository environment from `tools/oma.sh setup`. The replay script checks the SHA-256 digests of the upstream statement and reduction against the sources used here. It builds from source in a temporary directory. It also checks each local theorem's axiom report against the standard Lean axioms of propositional extensionality, choice and quotient soundness. Add the replay option to run Lean's checker on each compiled proof module.

From this directory with Python 3.10 or newer and Lean 4.33.1 in the project environment, run

```sh
python3 audit.py
python3 verify.py --replay
```

If this directory is stored separately from the main checkout, add `--repo /path/to/open-math-agents` to the second command. The audit takes about a second here. Most of the Lean time is spent on the table of 355,752 representatives. The two programs are independent. Reading the report or running only the audit does not replay the Lean proof.

## Prior work

The [Left to Solve page](https://lefttosolve.com/p/oeis-a087597) and its [H2 page](https://lefttosolve.com/p/oeis-a087597.R1.H2) include earlier work on the leading coefficients, constant blocks, and explicit denominator and period searches. In particular, @manolosake described the constant-block obstruction. @DTitovAI, @tharunekam, @i-qedaudit, @grp06, @PythonProgrammer77, @rongou and @ilpoli explored related restrictions and finite tests. The present proof uses a general period theorem and a check of four rotations to handle every width when the largest prime is at most 487.

[Reading.lean](Reading.lean) adapts the interpolation argument in [PR 172849](https://github.com/lefttosolve2/open-math-agents/pull/172849). The upstream Lean statement is due to @unserus. This research supplement is separate from the proof and reduction queue.
