# Counting binary expansions in a real base

A single number can have many binary expansions in a noninteger base. Fix a base $1<β<2$ and a point $x$ in the interval $I=[0,1/(β-1)]$. How many length-$n$ words can be continued to an expansion of $x$? Where do their remainders fall?

This repository gives a Lean 4 proof of [Kempton’s Conjecture 1](https://arxiv.org/pdf/1203.5698#page=11) and the [equidistribution conjecture following Theorem 5.3](https://ems.press/content/serial-article-files/32101?nt=1#page=14).

[Four-page proof](paper/counting.pdf) · [Independent statement](Challenge.lean) · [Lean proof](Solution.lean) · [Axiom check](Audit.lean)

## Results

For a binary word $w$ of length $n$, its remainder is

$$
R_w(x)=β^n\left(x-\sum_{j=1}^n w_j β^{-j}\right).
$$

Write $N_n(x,J)$ for the number of words with remainder in $J$. A word is admissible precisely when its remainder lies in $I$. Each word gets one vote. In the golden ratio base, for instance, 100 and 011 have the same value and both count.

Let $h$ be the density of the absolutely continuous part of the distribution of a random expansion with independent fair digits. For **each** base, at Lebesgue almost every $x$, simultaneously for all bounded closed intervals $J$,

$$
(β/2)^n N_n(x,J)\longrightarrow h(x)|J|.
$$

Taking $J=I$ gives the normalized prefix count in Conjecture 1. The limit is zero almost everywhere for a singular law. If the law is absolutely continuous, the empirical distribution of admissible remainders converges to the uniform probability on $I$, with error tending to zero uniformly over the choice of subinterval.

The exceptional set of points can depend on the base. The counting theorem requires no classification of which parameters give absolutely continuous laws.

## The argument

Putting back the random tail turns the count on an interval into a difference of values of the distribution function. Differentiation gives its limit. Removing the first digit of that tail leaves only a possible periodic oscillation.

The last few digits of the prefix act on this periodic function by averaging translations. The function factors through arbitrarily many of these averages. Positivity bounds every Fourier coefficient of the periodic factor by the same mean. A nonconstant mode would then require a nonvanishing product of absolute cosines. Doubling the frequency contradicts Fourier decay of the absolutely continuous component.

| Part | Source |
| --- | --- |
| Existence, uniqueness and the completion of a prefix | [Existence](Kempton/Existence.lean), [Admissible](Kempton/Admissible.lean) |
| Full word count and local limits | [Words](Kempton/Words.lean), [Counting](Kempton/Counting.lean) |
| Removing one digit of smoothing | [Rigidity](Kempton/Rigidity.lean), [Smoothing](Kempton/Smoothing.lean), [Sandwich](Kempton/Sandwich.lean) |
| Translation averages and Fourier coefficients | [Trail](Kempton/Trail.lean), [Cesaro](Kempton/Cesaro.lean), [Periodic](Kempton/Periodic.lean) |
| The arithmetic and doubling argument | [Arithmetic](Kempton/Arithmetic.lean), [Damping](Kempton/Damping.lean) |
| Distribution function and absolutely continuous component | [Distribution](Kempton/Distribution.lean), [Component](Kempton/Component.lean), [Modulus](Kempton/Modulus.lean) |
| Positivity and uniform discrepancy | [Cylinders](Kempton/Cylinders.lean), [Positive](Kempton/Positive.lean), [Uniform](Kempton/Uniform.lean), [Equidistribution](Kempton/Equidistribution.lean) |

## Reproduce the checks

Use [elan](https://github.com/leanprover/elan) with the checked-in toolchain and manifest.

~~~sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
~~~

The four placeholders in [Challenge.lean](Challenge.lean) state the independent targets for Comparator. The solution does not import that file. The audit checks the fixed-point equation and the word count with their definitions written out. It prints the assumptions of the main theorems and selected intermediate results.

## Prior work and credits

Kempton [credits the singular case to Silva](https://ems.press/content/serial-article-files/32101?nt=1#page=12). His 2016 paper proves counting and equidistribution results for almost every base between 1 and the square root of 2 and mentions progress announced by Bandt. Here the base can be any real number strictly between 1 and 2.

Rahil Banthia initiated the investigation and requested formal verification. OpenAI Codex (GPT-6.3 Astra) developed the mathematical argument, wrote the Lean proof and drafted the paper. Separate model runs reviewed the argument and compared the formal statements with the original questions. [formalization.yaml](formalization.yaml) records the details.

The code and paper are distributed under [Apache-2.0](LICENSE).
