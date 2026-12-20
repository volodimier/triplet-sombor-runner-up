# A direct proof of the sharp triplet Sombor gap

This supplement proves Theorem 2 of [Second place for the triplet Sombor index](Runner-up.pdf) independently of the runner-up classification in Theorem 1. The key is to compare every competitor directly with the balanced graph. We can bound the loss for **each** possible last transfer without deciding which one gives the highest score.

Let $T=T_r(n)$ be the complete $r$-partite graph with part sizes differing by at most one. Let $G$ be any simple graph on $n$ vertices with no clique of size $r+1$, where $2\le r\le n$ and $G\not\cong T$. For every unordered triple $A$ inducing a connected graph, use the full-graph degrees in $w_A=\sqrt{\sum_{v\in A}d_G(v)^2}$. Write $F(G)=\sum_A w_A$. The graph itself may be disconnected.

For $n\ge4$ we prove

$$
\frac{F(T)-F(G)}{n(n-2)}>\frac{2\sqrt3}{9}.
$$

The right side is the infimum over all admissible $n,r,G$. Allowing $n=3$ lowers the infimum to $(2\sqrt3-\sqrt6)/3$, attained exactly when $(n,r)=(3,3)$ and $G$ is a path.

## Two comparisons

Assume $n\ge4$ until we return to order three. Write $N=\binom n3$, let $m$ count connected triples and put $Q=\sum_A w_A^2$. For $d>0$ define $V_d=\sum_A(w_A-\sqrt3 d)^2$. This indexes the deviation by the degree center $d$, so it equals the paper’s $V_{\sqrt3 d}$. Expanding the squares gives

$$
2\sqrt3 d F=Q+3d^2m-V_d.
$$

Write $\Delta X=X(T)-X(G)$. By [the midpoint identity](../RunnerUp/Midpoint.lean), our strict inequality is equivalent to

$$
\Delta Q+3d^2\Delta m-V_d(T)+V_d(G)>L(d),
\qquad L(d)=\tfrac43 d n(n-2).
$$

If all degrees of $T$ are within $1/2$ of $d$, every weight is within $\sqrt3/2$ of $\sqrt3 d$, so $V_d(T)\le3N/4$.

By [Erdős's degree domination lemma](../Turan/Domination.lean), some complete $r$-partite graph $H$ on the same vertices satisfies $d_G(v)\le d_H(v)$ everywhere. Indeed, take the neighborhood of a maximum-degree vertex, apply induction there with $r-1$ parts, and join it completely to the remaining vertices as one independent part. The neighborhood is $K_r$-free. Vertices inside it can only gain degree, and every outside vertex now has the original maximum degree. Empty parts are allowed. The induction starts with an edgeless graph for $r=1$.

A vertex of degree $x$ occurs in at most $f(x)=x(2n-3-x)/2$ connected triples, since the other two vertices must include a neighbor. Thus

$$
3m\le\sum_v f(d_v),\qquad Q\le\sum_v d_v^2 f(d_v).
$$

Both [counts](../Turan/Counts.lean) are exact for complete multipartite graphs because a triple is disconnected precisely when it lies in one part. Both summands increase weakly with integer degree since $f(x)-f(x-1)=n-1-x$. Hence $m(G)\le m(H)$ and $Q(G)\le Q(H)$.

## When the dominating graph is balanced

Here $H\cong T$. Set $a=\min(\delta(H),n-2)$ and $d=a+1/2$. Every degree of $H$ is $a$ or $a+1$, and $a+2\le n\le2a+1$ since a largest part has size at most $\lceil n/2\rceil$. Put

$$
B(x)=(x^2+d^2)f(x),\qquad K=L(d)+3N/4.
$$

The loss in $\sum_v B(d_v)$ is a lower bound for $\Delta Q+3d^2\Delta m$. For $x=a,a+1$ we have $2(B(x)-B(x-1))>K$. To check this, expand 24 times the difference between the two sides. For $n\ge a+3$, use $u=n-a-3$, $v=2a+1-n$. The coefficients in order $u^3,u^2v,u^2,uv^2,uv,u,v^3,v^2,v,1$ are

$$
\begin{pmatrix}
88&236&296&158&640&250&13&228&395&36\\
88&236&536&158&832&1018&13&180&587&552
\end{pmatrix}.
$$

For $n=a+2$, the coefficients in descending powers of $a-2$ are $(13,109,170,68)$ and $(13,61,74,8)$. All variables are nonnegative. See [`two_singles`](../RunnerUp/Unit.lean).

If all degrees agree, $G$ has the Turán edge count, contradicting $G\not\cong T$ by [the equality case](../RunnerUp/Canonical.lean). If two vertices lose degree, the total loss in $\sum_v B(d_v)$ exceeds $K$, since each first unit costs more than $K/2$ and $B$ is nondecreasing.

If only $v$ loses degree, its loss $k$ is even by the degree sum formula. It cannot have minimum degree in $H$. Otherwise choose a nonneighbor $u\ne v$ in $G$ and replace the neighborhood of $v$ by that of $u$. Any new clique through $v$ would already exist with $u$ in its place. Since $d_G(u)=d_H(u)\ge d_H(v)$, the replacement adds at least $k$ edges. This exceeds the Turán maximum since $G$ was only $k/2$ edges short. Thus $v$ starts at $a+1$ and loses at least the two units covered above. This proves the required strict inequality by [vertex replacement](../RunnerUp/Deletion.lean) and [the degree loss estimate](../RunnerUp/BalancedLoss.lean).

## When the dominating graph is unbalanced

Repeatedly move a vertex from a larger part to a smaller one whenever their sizes differ by at least two. Each step decreases the sum of squared sizes, preserves or increases $m$, and raises $Q$ by at least $3N/2$ by [`transfer`](../Turan/Transfer.lean) and [`step_gain`](../RunnerUp/Last.lean). Stop at the [penultimate partition](../RunnerUp/Penultimate.lean), giving a graph $C$ one step from balance. Then $m(G)\le m(C)$ and $Q(G)\le Q(C)$. Either $C=H$ or $Q(C)-Q(G)\ge3N/2$.

Reversing the last move takes two balanced sizes $p\le b$ to $p-1,b+1$. Put $P(x)=x(n-x)^3(n+x-3)/2$. The [exact losses](../RunnerUp/Move.lean) are

$$
\begin{aligned}
M&=Q(T)-Q(C)=P(p)+P(b)-P(p-1)-P(b+1),\\
m_0&=m(T)-m(C)=(b-p+1)(p+b-2)/2.
\end{aligned}
$$

Indeed a part of size $x$ contributes $P(x)$ to $Q$, and $m$ equals $N$ minus the sum of $\binom x3$ over parts. Discarding $V_d(G)\ge0$ and using $C$ to bound both moments of $G$, it suffices for any $d$ within $1/2$ of all degrees of $T$ to show $E=M+3d^2m_0-3N/4-L(d)>0$.

**Unequal sizes.** Here $b=p+1$, $m_0=2p-1$ and $d=n-p-1/2$. This includes every odd bipartite order. The variables $u=p-1$ and $v=n-2p-1$ are nonnegative since the two parts contain $2p+1$ vertices. Then [expansion](../RunnerUp/Mixed.lean) gives

$$
24E=88u^3+572u^2v+416u^2+542uv^2+1224uv+762u+61v^3+310v^2+303v+144>0.
$$

**Equal sizes with at least three parts.** Here $m_0=p-1$. Put $D=n-p$. Use $d=D-1/2$ if $p$ is minimal, and $D+1/2$ otherwise. For $p=1$, $24E$ has coefficients $(13,61,74,8)$ in descending powers of $n-4$. For $p\ge2$, use $D-1/2$ in the positive square and $D+1/2$ in $L$. A third part has at least $p-1$ vertices. In the same monomial order as the matrix above, the resulting lower bound for $24E$ has coefficients $(303,543,732,221,1000,459,13,172,379,30)$ in $u=p-2$, $v=n-3p+1$. See [`equal_margin`](../RunnerUp/Repeated.lean) and [`Sharp.repeated`](../Sharp.lean).

## The even bipartite case

Now $n=2q$, $T=K_{q,q}$ and $C=K_{q-1,q+1}$. Take $d=q$, so $V_q(T)=0$. Write $m'=m(C)=(q^2-1)(q-1)$ and $z=(2q-3)^2/[3(2q+1)^2]\le1/3$. Discarding $V_q(G)$ could lose the sharp constant here. We instead prove the [residual bound](../RunnerUp/EvenResidual.lean)

$$
Q(C)-Q(G)+3q^2(m'-m(G))+V_q(G)\ge m'z.
$$

If $C\ne H$, the gain $3N/2$ suffices since $m'\le N$. If $C=H$ and a degree drops from $x$ to $y<x$, its contribution to the upper bound for $Q$ drops by at least $xf(x)(x-y)\ge m'/3$. Indeed $x\ge q-1$ and $(q-1)f(q-1)-m'/3=(q-1)^2(7q-8)/6$.

If $C=H$ and no degree drops, every degree is $q\pm1$. Then $w_A^2-3q^2$ is $3\pm2q$ or $3\pm6q$. Since $w_A+\sqrt3 q\le\sqrt3(2q+1)$, rationalizing gives $(w_A-\sqrt3 q)^2\ge z$. The count term covers any missing triples since $3q^2\ge z$.

Here $M=2q^3+q-3$ and $m_0=q-1$. Multiplying $M+3q^2m_0+m'z-L(q)$ by $3(2q+1)^2$ gives $8u^4+120u^3+518u^2+834u+428>0$ for $u=q-2$. This completes [`gap_four`](../RunnerUp/Gap.lean).

## Sharpness and scope

In $C$ each connected triple meets both parts, so only $3\pm2q$ occurs above. Rationalizing now gives $V_q(C)\le m'(2q+3)^2/[3(2q-1)^2]$. Substitution gives the [finite upper estimate](../RunnerUp/Limit.lean)

$$
\frac{F(T)-F(C)}{2q(2q-2)}<\frac{2\sqrt3}{9}+\frac{6}{8\sqrt3 q}.
$$

For a direct check, subtract the upper bound for $M+3q^2m_0+V_q(C)$ from $(16q/3+6)q(q-1)$. Multiplication by $3(2q-1)^2$ gives $32u^4+136u^3+196u^2+116u+24>0$. The graphs $K_{q-1,q+1}$ are triangle-free and have one edge fewer than $T$. Their normalized losses approach $2\sqrt3/9$ from above, so the minimum loss at each even order with $r=2$, after the same normalization, does too. Thus [`larger_four_fails`](../RunnerUp/Witness.lean) supplies a counterexample to every larger coefficient.

On [three vertices](../RunnerUp/Three.lean), the triangle scores $2\sqrt3$, the path $\sqrt6$, and all other graphs zero. The gaps for $r=2,3$ are $\sqrt6$ and $2\sqrt3-\sqrt6$. Dividing by three gives the claimed minimum, since $(2-\sqrt2)/3<2/9$.

[`strict_gap` and `uniform_gap`](../Solution.lean) state the bounds for any finite type of vertex labels. The full runner-up classification and uniqueness in Theorem 1 remain to be formalized in Lean. In particular, proving the sharp gap leaves open in Lean which of two possible equal-size moves scores higher when both are available.

**AI disclosure.** Under Volodymyr Osmuk's direction, ChatGPT and Codex developed the direct argument, Lean proofs and this supplement. Claude's review of the earlier Turán project suggested the one-vertex pattern.
