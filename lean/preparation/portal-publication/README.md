# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Alvir’s Conjecture 11 on zero-divisor graph isomorphism

## Original statement

    For any two commutative rings $R_1$ and $R_2$, Alvir conjectured that
    $$
    \Gamma(R_1) \cong \Gamma(R_2)
    \quad\Longleftrightarrow\quad
    \bigl(\Gamma_C(R_1) \cong \Gamma_C(R_2)\bigr)
    \;\land\;
    \bigl(|R_1\setminus Z(R_1)| = |R_2\setminus Z(R_2)|\bigr).
    $$

## Source or original work

    Rachael Alvir, *Zero-Divisor Graphs of Quotient Rings*, arXiv:1508.02432v1 (10 August 2015), §4, p. 7, Conjecture 11. The graph conventions are given in §1, p. 1.

## Definitions and assumptions

    For a commutative ring $R$, let $Z(R)=\{x\in R : \exists y\in R,\ y\ne 0,\ xy=0\}$. The ordinary graph $\Gamma(R)$ has vertex set $Z(R)\setminus\{0\}$, with distinct vertices $x,y$ adjacent exactly when $xy=0$. The compressed graph $\Gamma_C(R)$ has vertices the classes of these nonzero zero-divisors under equality of annihilators, where $\operatorname{ann}(x)=\{r\in R : xr=0\}$. Distinct classes are adjacent exactly when their representatives multiply to zero, a condition independent of representative choice. Both graphs are simple. The cardinalities are those of the complements of the full sets $Z(R_i)$ in $R_i$. The rings have identity, and the quantifier allows infinite rings.
