# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gy’s Conjecture 5.1 on coefficient nonnegativity of the elementary symmetric triple-product difference

## Original statement

    For each integer $m\ge 0$, let $X_m=(x_1,\ldots,x_m)$ be the prefix of length $m$, with $X_0$ empty. The elementary symmetric polynomials are given by
    
    $$e_0(X_m)=1,\qquad e_d(X_m)=\sum_{1\le i_1<\cdots<i_d\le m}\prod_{s=1}^{d}x_{i_s}\quad(d\ge 1).$$
    
    For every sequence and every triple of indices satisfying the assumptions, every coefficient of the following polynomial is nonnegative.
    
    $$\begin{aligned}
    E_x^{n,p,j}(q)={}&e_{n-p}(X_n)e_{p-j}(X_p)e_{n-j}(X_{n-1})\\
    &-e_{n-p}(X_{n-1})e_{p-j}(X_{p-1})e_{n-j}(X_n).
    \end{aligned}$$
    
    Thus $[q^k]E_x^{n,p,j}(q)\ge 0$ for every integer $k\ge 0$.

## Source or original work

    René Gy, On Certain Products of Three Stirling Numbers, Integers 26 (2026), article A108. DOI 10.5281/zenodo.22082106. Section 5, printed page 15, first assertion of Conjecture 5.1, with the coefficientwise order defined in the preceding paragraph. Section 3, printed page 5, defines the elementary symmetric polynomials.

## Definitions and assumptions

    Let $(x_k(q))_{k\ge 0}$ be a sequence in $\mathbb{R}[q]$, and let $n,p,j$ be integers with $1\le j\le p\le n$. For polynomials $f,g\in\mathbb{R}[q]$, write $f\le_q g$ if every coefficient of $g-f$ is nonnegative. Assume the sequence is strongly $q$-log-concave in the sense that
    
    $$x_{i+1}x_r\ge_q x_i x_{r+1}\qquad(0\le i\le r).$$
