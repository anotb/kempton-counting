# Counting binary expansions in a real base

In the golden ratio base, the binary words `100` and `011` have the same value. Keep the rest of the digits unchanged and you get two expansions of the same number.

How many different prefixes of length $n$ are possible for one number? Where do their remainders land?

**For every real base $1<\beta<2$, we prove [Kempton’s counting conjecture](https://arxiv.org/pdf/1203.5698#page=11) and the [equidistribution conjecture following Theorem 5.3](https://ems.press/content/serial-article-files/32101?nt=1#page=14).** Both proofs are formalized in Lean 4.

[Four-page paper](paper/counting.pdf) · [Theorem statements](Challenge.lean) · [Lean proof](Solution.lean) · [Axiom check](Audit.lean)

## How many prefixes?

Fix the base and write $I=[0,1/(\beta-1)]$. For a binary word $w$ of length $n$, the remainder at $x$ is

$$
R_w(x)=\beta^n\left(x-\sum_{j=1}^n w_j\beta^{-j}\right).
$$

You can continue $w$ to an expansion of $x$ exactly when $R_w(x)$ lies in $I$. Write $N_n(x,J)$ for the number of words with remainder in $J$. [Words with the same value count separately](https://ems.press/content/serial-article-files/32101?nt=1#page=13).

Let $h$ be the density of the absolutely continuous part of the law of $\sum_{j\ge1}D_j\beta^{-j}$ for independent fair bits $D_j$. For Lebesgue almost every $x$, simultaneously for all bounded closed intervals $J$,

$$
(\beta/2)^n N_n(x,J)\longrightarrow h(x)|J|.
$$

Taking $J=I$ gives Kempton’s prefix count. For a singular law the limit is zero almost everywhere.

## Where do the remainders go?

Suppose the random series has a density. Give every admissible word equal weight. For Lebesgue almost every $x$ in $I$, the fraction of remainders in a subinterval $J$ of $I$ tends to $|J|/|I|$. The error tends to zero uniformly over all closed subintervals.

For example, in base $3/2$ the [density theorem at two thirds](https://github.com/anotb/bernoulli-two-thirds) applies after rescaling. The remainder interval is $[0,2]$, so for a typical point the fraction of remainders in $[0,1/2]$ tends to one quarter.

## The argument

Add back the random tail. The smoothed count becomes a difference of two values of the distribution function, so differentiation gives the limit. Remove the tail one digit at a time. At each step the only possible error is a periodic oscillation.

Averaging over the last few digits bounds each Fourier coefficient of the oscillation by a product of cosines. If a nonconstant mode survived, doubling its frequency would contradict Fourier decay of the absolutely continuous part.

| Part | Source |
| --- | --- |
| Existence, uniqueness and the completion of a prefix | [Existence](Kempton/Existence.lean), [Admissible](Kempton/Admissible.lean) |
| Full word count and local limits | [Words](Kempton/Words.lean), [Counting](Kempton/Counting.lean) |
| Removing one digit of smoothing | [Rigidity](Kempton/Rigidity.lean), [Smoothing](Kempton/Smoothing.lean), [Sandwich](Kempton/Sandwich.lean) |
| Translation averages and Fourier coefficients | [Trail](Kempton/Trail.lean), [Cesaro](Kempton/Cesaro.lean), [Periodic](Kempton/Periodic.lean) |
| The arithmetic and doubling argument | [Arithmetic](Kempton/Arithmetic.lean), [Damping](Kempton/Damping.lean) |
| Distribution function and absolutely continuous component | [Distribution](Kempton/Distribution.lean), [Component](Kempton/Component.lean), [Modulus](Kempton/Modulus.lean) |
| Positivity and uniform discrepancy | [Cylinders](Kempton/Cylinders.lean), [Positive](Kempton/Positive.lean), [Uniform](Kempton/Uniform.lean), [Equidistribution](Kempton/Equidistribution.lean) |

## Verification

[Palomar’s mechanical check](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/48969681920) passed for [the proof commit](https://github.com/anotb/kempton-counting/tree/fe46f4171a59d3968ff45a56080448f3a5b48853). Both con-ron and nanoda accepted all four declarations.

To reproduce the checks, install [elan](https://github.com/leanprover/elan) and run

~~~sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
~~~

Comparator checks the proofs in [Solution.lean](Solution.lean) against the independent statements in [Challenge.lean](Challenge.lean). The [audit](Audit.lean) expands the fixed-point equation and the word count. The main results use only `propext`, `Classical.choice` and `Quot.sound`.

## Prior work and credits

Kempton [credits Silva with the singular case](https://ems.press/content/serial-article-files/32101?nt=1#page=12). His 2016 paper proves counting and equidistribution results for almost every base in $(1,\sqrt{2})$ and mentions progress announced by Bandt.

Rahil Banthia directed the research. OpenAI’s GPT in Codex developed the argument, wrote the Lean proof and drafted the paper. Anthropic’s Claude in Claude Code reviewed the argument and compared the paper with the Lean statements.

[Formalization details](formalization.yaml) · [Apache-2.0](LICENSE)
