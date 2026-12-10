# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Franklín’s cubic asymptotic question for sum-indecomposable 321- and 1342-avoiders

## Original statement

    For each positive integer $n$, let $S_n^*(321,1342)$ be the set of permutations of length $n$ that are indecomposable under direct sum and avoid both classical patterns $321$ and $1342$. Put $a_n=|S_n^*(321,1342)|$.
    
    Franklín reports that experimental results suggest $a_n\sim n^3/6$. Does the following limit hold as $n$ tends to infinity through the positive integers?
    
    $$\lim_{n\to\infty}\frac{a_n}{n^3/6}=1.$$

## Source or original work

    Atli Fannar Franklín, Pattern avoiding permutations enumerated by inversions, arXiv:2410.07467v4 (23 May 2025). §1 (Introduction), printed p. 3, lines 106–109 of the archived text. The sentence beginning “Experimental results suggest” says that $|S_n^*(321,1342)|$ grows like $n^3/6$.

## Definitions and assumptions

    Write a permutation of $[n]=\{1,\ldots,n\}$ as $\pi_1\cdots\pi_n$. The direct sum $\rho\oplus\tau$ concatenates $\rho$ with the entries of $\tau$ increased by the length of $\rho$. The permutation $\pi$ is sum-indecomposable if it has no such decomposition into two nonempty permutations. Equivalently, for every cut $1\le c<n$, some positions $i\le c<j$ satisfy $\pi_i>\pi_j$.
    
    A classical pattern occurs when a subsequence has the same relative order as the pattern. An occurrence of $321$ consists of positions $i<j<k$ with $\pi_k<\pi_j<\pi_i$. An occurrence of $1342$ consists of positions $i<j<k<\ell$ with $\pi_i<\pi_\ell<\pi_j<\pi_k$. Avoidance means there is no occurrence of either pattern.
