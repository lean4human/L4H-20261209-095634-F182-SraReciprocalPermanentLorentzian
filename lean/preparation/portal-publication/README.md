# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Suvrit Sra’s Question 4(d) on Lorentzianity of reciprocal-permanent polynomials of inverse M-matrices

## Original statement

    Let $n\ge 1$ and let $A$ be a real $n\times n$ inverse $M$-matrix. For $S\subseteq[n]=\{1,\ldots,n\}$, let $A_S=A[S,S]$ and write $\operatorname{per}(A_S)$ for its permanent, with $\operatorname{per}(A_\varnothing)=1$. Form the homogeneous polynomial
    $$
    f_A(x_0,x_1,\ldots,x_n)
    =\sum_{S\subseteq[n]}\frac{x_0^{n-|S|}\prod_{i\in S}x_i}{\operatorname{per}(A_S)}.
    $$
    Is $f_A$ Lorentzian for every such $A$ in every positive dimension?

## Source or original work

    Suvrit Sra, A Koteljanskii inequality for permanents, arXiv:2609.39979v1 (2026). DOI 10.48550/arXiv.2609.39979. §4(d), printed and PDF p. 6, displayed formula for f_A and the question “Is f_A Lorentzian for every inverse M-matrix A?” See equation (1.2), p. 1, for the permanent and Definition 1.3, p. 2, for inverse M-matrices.

## Definitions and assumptions

    An inverse $M$-matrix is entrywise nonnegative and invertible, with $(A^{-1})_{ij}\le 0$ for $i\ne j$.
    
    Use Brändén and Huh’s Definition 2.1. A strictly Lorentzian homogeneous polynomial of degree $d$ has positive coefficients for all monomials of degree $d$. In degrees $0$ and $1$ this suffices. In degree $2$ its Hessian must also be nonsingular and have exactly one positive eigenvalue, counted with multiplicity. In degree $d>2$ every first partial derivative must be strictly Lorentzian of degree $d-1$. A degree-$d$ homogeneous polynomial is Lorentzian if it belongs to the closure of the strict class in the Euclidean topology on degree-$d$ coefficients.
