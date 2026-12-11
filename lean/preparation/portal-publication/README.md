# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Spectral disk conjecture for purely dissipative generators with the completely positive scale

## Original statement

    For every finite jump family defined below with $\nu_{q,2}>0$, the spectrum of $\mathcal L/\nu_{q,2}$ lies in the closed unit disk centered at $-1$. Thus, for every $\lambda\in\mathbb C$ and every nonzero matrix $X$ with $\mathcal L(X)=\lambda X$,
    $$\left|1+\frac{\lambda}{\nu_{q,2}}\right|\le 1.$$
    For a canonical family of jumps as defined below, the scales also satisfy $\nu_{q,2}\le \nu_{q,1}$.

## Source or original work

    Dariusz Chruściński, Sergey Denisov, Wojciech Tarnowski and Karol Życzkowski, Spectral Delineation of Markov Generators: Classical vs Quantum, arXiv preprint 2504.07903v1, 2025. Section Four, page sixteen, Conjecture Two and Equation Sixty-Eight. The canonical normalization and first scale are on page fourteen, and the completely positive part is defined on page fifteen.

## Definitions and assumptions

    Let $n\ge 1$ and $m\ge 0$ be integers. Choose $L_1,\ldots,L_m\in M_n(\mathbb C)$ and real rates $\gamma_k\ge 0$. Write $L_k^\dagger$ for conjugate transpose. The Hamiltonian term is zero. On the full complex matrix space $M_n(\mathbb C)$, set
    $$\begin{aligned}
    \Phi(X)&=\sum_{k=1}^m\gamma_k L_k X L_k^\dagger,\\
    A&=\Phi^\ddagger(I_n)=\sum_{k=1}^m\gamma_k L_k^\dagger L_k,\\
    \mathcal L(X)&=\Phi(X)-\tfrac12(AX+XA),
    \end{aligned}$$
    where $\Phi^\ddagger$ is the Hilbert–Schmidt adjoint. The second scale is
    $\nu_{q,2}=\lVert\Phi^\ddagger\rVert_{\infty\to\infty}=\lVert\Phi\rVert_{1\to 1}=\lVert A\rVert_{\mathrm{op}}.$
    The first two norms on the right are induced by the matrix operator norm and trace norm, respectively. The matrix operator norm is induced by the Euclidean norm on $\mathbb C^n$. Since $A$ is positive semidefinite, it has the equivalent expression
    $$\nu_{q,2}=\max_{\lVert x\rVert_2=1} x^\dagger A x.$$
    Here $x^\dagger A x$ is real, and the maximum is attained on the finite-dimensional unit sphere.
    
    The family is in canonical form when $\operatorname{Tr}(L_k)=0$ for every $k$ and $\operatorname{Tr}(L_j^\dagger L_k)=\delta_{jk}$ for all $j,k$. For such a family, the first scale is $\nu_{q,1}=\sum_{k=1}^m\gamma_k$.
