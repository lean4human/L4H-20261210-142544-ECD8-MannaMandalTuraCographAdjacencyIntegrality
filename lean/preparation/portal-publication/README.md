# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Adjacency-integral cographs (Manna–Mandal–Tura, Open Problem 14.1)

## Original statement

    Let $G$ be a finite nonempty cograph on $n$ vertices. Give a necessary and sufficient characterization of the cographs whose adjacency eigenvalues are all integers. Prove the following criterion in terms of the cotree.
    
    For a cotree $T$ of $G$, compute a pair $(p_T,q_T)\in\mathbb{Z}[x]^2$ from the leaves up. A leaf has pair $(x,1)$. If the children of an internal node have pairs $(p_1,q_1)$ and $(p_2,q_2)$, the pair at that node is
    $$
    \begin{cases}
    (p_1p_2,\ q_1p_2+p_1q_2), & \text{disjoint union},\\
    (p_1p_2-q_1q_2,\ q_1p_2+p_1q_2+2q_1q_2), & \text{join}.
    \end{cases}
    $$
    Writing $(p_T,q_T)$ for the pair at the root, prove that $G$ is adjacency-integral if and only if it has a cotree $T$ satisfying
    $$
    p_T(x)\ \mid\ \left(\prod_{k=-(n-1)}^{n-1}(x-k)\right)^{\!n}
    \quad\text{in }\mathbb{Z}[x].
    $$

## Source or original work

    Pallabi Manna, Santanu Mandal and Fernando C. Tura, The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix, arXiv:2611.06981v1 (4 November 2026). §14, Open Problem 14.1, first sentence, printed p. 22. §1.1 gives the cograph and cotree definitions. §3.5, Definition 3.9 and Theorems 3.10–3.11, identifies adjacency integrality and gives the prior results for particular families. The recursive polynomial criterion is the formulation chosen for this Lean target.

## Definitions and assumptions

    A cograph is a finite simple undirected graph with no induced path $P_4$ on four vertices. Its adjacency matrix $A(G)$ has entry $1$ at an adjacent pair and $0$ elsewhere. Every eigenvalue is real because $A(G)$ is symmetric. The quantifier includes both connected and disconnected cographs. In a disconnected graph, the adjacency matrix is block diagonal over the connected components.
    
    Use a binary presentation of a cotree. Each vertex of $G$ labels exactly one leaf. A disjoint-union node puts no edges between the two child graphs. A join node inserts all edges between the two child graphs. Any node with more than two children can be expressed by repeated applications of its operation. If the empty graph is included, its adjacency spectrum is empty and hence integral.
    
    Theorem 3.10 gives an existing sufficient condition for the balanced-cotree family $T_G(a_1,\ldots,a_{r-1},0\mid 0,\ldots,0,a_r)$. Theorem 3.11 gives a necessary and sufficient criterion within particular families formed using a join of a union of two complete graphs with an edgeless graph.

## Source attribution

Authors: Pallabi Manna, Santanu Mandal, Fernando C. Tura

Location: §14, Open Problem 14.1, first sentence, printed p. 22.

Pallabi Manna, Santanu Mandal and Fernando C. Tura posed the general classification. Allem and Tura established the sufficient balanced-cotree condition cited as Theorem 3.10. Chin, Flórez and Mukherjee gave the family-specific criterion cited as Theorem 3.11.

Previous manuscript commit: `3660d5af408f36a78b76bea404a33c94e7c88c78`

## 中文题面

设 $G$ 是有 $n$ 个顶点的有限非空余图。给出邻接特征值全为整数的余图的充要刻画，并证明以下cotree 判据。

对 $G$ 的一棵 cotree $T$，从叶向根计算多项式对 $(p_T,q_T)\in\mathbb{Z}[x]^2$。叶的多项式对为 $(x,1)$。若某内部节点的两个子节点对应 $(p_1,q_1)$ 和 $(p_2,q_2)$，则该节点对应
$$
\begin{cases}
(p_1p_2,\ q_1p_2+p_1q_2), & \text{无交并},\\
(p_1p_2-q_1q_2,\ q_1p_2+p_1q_2+2q_1q_2), & \text{连接}.
\end{cases}
$$
以 $(p_T,q_T)$ 表示根节点的多项式对。证明 $G$ 邻接整谱当且仅当 $G$ 有一棵 cotree $T$ 满足
$$
p_T(x)\ \mid\ \left(\prod_{k=-(n-1)}^{n-1}(x-k)\right)^{\!n}
\quad\text{在 }\mathbb{Z}[x]\text{ 中}.
$$
