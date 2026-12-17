# The convolution upper bound for Klarner’s constant

## Original statement

Prove that $t(n)^{1/n}$ has a limit $\lambda$ satisfying $\lambda\le4.5238$.

## Source or original work

TOPP cites Theorem 2 of Bui. Its proof bounds counts of marked neighborhoods by convolution inequalities.

## Definitions and assumptions

Let $t(n)$ count edge-connected sets of $n\ge1$ unit grid squares up to translation. Allow holes. Rotations and reflections give separate classes unless a translation identifies the shapes.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Counting Polyominoes

https://raw.githubusercontent.com/edemaine/topp/a60f0f12450cbb508a86c6608fe88c4dc8774553/Problems/P.000037

File SHA-256: 2adc145af6f3aa6d52bb409ae407edd5dd87185fa923755bccac5a376225549a

Problem 37, Partial and Related Results, convolution upper bound

On the upper-bound side, Barequet and Barequet~\cite{bb-ubp-15} proved
$\lambda < 4.5685$, Barequet and Shalah~\cite{bs-iubgcpp-22} improved to
$\lambda \le 4.5252$, and Bui~\cite[Theorem~2]{b-cabnp-26} improved to
$\lambda \le 4.5238$ using a concise system of convolution-type recurrences.
