# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mijailovic–Petrache Question 9.1 on strong tameness of Kneser graphs

## Original statement

    For every pair of integers $n,k$ with $2k+1\le n\le 3k-2$, let $K(n,k)$ be the graph of $k$-element subsets of $\{1,\ldots,n\}$, with disjointness as adjacency. Classify exactly which of these parameters make $K(n,k)$ strongly tame in the sense of Definition 5.3 at every pair of distinct vertices, including adjacent pairs.

## Source or original work

    Víctor Mijailovic and Mircea Petrache, Lin–Lu–Yau Curvature by Counting: Closed Formulas at Pairs of Vertices, arXiv:2612.06772v1 (2026). §9, Question 9.1, strong-tameness clause (p. 46), with Definition 5.3 (p. 23).

## Definitions and assumptions

    The graph $G=K(n,k)$ is finite, simple and connected in this range. For distinct vertices $x,y$, let $D=d_G(x,y)$ be their shortest-path distance and let $N(x)$ be the neighborhood of $x$. Define the layers by
    
    $$
    \begin{aligned}
    \Gamma_y^*(x)&=\{u\in N(x)\mid d_G(u,y)=D\},\\
    \Gamma_y^+(x)&=\{u\in N(x)\mid d_G(u,y)=D+1\},\\
    \Gamma_y^{-1}(x)&=\{u\in\Gamma_y^*(x)\mid
        \exists w\in\Gamma_x^*(y),\ d_G(u,w)=D-1\},\\
    \Gamma_y^0(x)&=\{u\in\Gamma_y^+(x)\mid
        \exists w\in\Gamma_x^+(y),\ d_G(u,w)=D\},\\
    \Gamma_y^1(x)&=\{u\in\Gamma_y^+(x)\setminus\Gamma_y^0(x)\mid\\
      &\qquad \exists w\in\Gamma_x^+(y)\setminus\Gamma_x^0(y),\ d_G(u,w)=D+1\}.
    \end{aligned}
    $$
    
    Use the same definitions with $x$ and $y$ exchanged for the other side. For each $i\in\{-1,0,1\}$, the bipartite graph $B^i(x,y)$ has disjoint copies of $\Gamma_y^i(x)$ and $\Gamma_x^i(y)$ as its two sides, with an edge between copies of $u,w$ exactly when $d_G(u,w)=D+i$. By Lemma 5.2, tameness at $(x,y)$ is equivalent to equal degrees at $x,y$ and a perfect matching in each of these three graphs.
    
    Strong tameness requires tameness and a choice of minimum-cardinality vertex covers $C^{-1}$ of $B^{-1}(x,y)$ and $C^1$ of $B^1(x,y)$. A mixed pair consists of one vertex from the star layer on one side and one from the plus layer on the other, at mutual distance $D$. For every such pair $(u,w)$ with $u\notin\Gamma_y^0(x)$ and $w\notin\Gamma_x^0(y)$, at least one endpoint on its own side must belong to $C^{-1}\cup C^1$.
