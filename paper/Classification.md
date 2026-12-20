# How Lean proves the runner-up classification

Theorem 1 of [the paper](Runner-up.pdf) determines second place after **all** copies of the balanced Turán graph have been excluded. For four or more vertices there is a single runner-up up to isomorphism. The exceptional tie occurs at three vertices with triangles forbidden. The [direct proof of the sharp gaps](Direct-gap.md) is independent.

## Reading the statements

[Challenge.lean](../Challenge.lean) gives the definitions and statements using only Mathlib. In each witness below, classes describe a complete multipartite graph. Two vertices are adjacent exactly when their class labels differ. An empty class contributes no vertices.

| Range | Result in Lean |
| --- | --- |
| $n=3$, $r=2$ | [three_two and three_two_tie](../RunnerUp/Three.lean) identify all nonwinners as the graphs with at most one edge. Both shapes score zero. |
| $n=r=3$ | [three_three and three_three_attained](../RunnerUp/Three.lean) identify the two-edge path and its exact score $\sqrt6$. |
| $n\ge4$, $r=2$ | [triangle_free_runner_up](../RunnerUp/Bipartite.lean) gives a complete bipartite graph with parts $\lfloor n/2\rfloor-1$ and $\lceil n/2\rceil+1$. The upper bound and equality case quantify over all triangle-free graphs. |
| $n\ge4$, $3\le r\le n$ | [multipartite_runner_up](../RunnerUp/Classification.lean) supplies a balanced partition, the two selected classes, a vertex to transfer and the admissible runner-up. The move loses one edge. The score bound holds for every admissible nonwinner, with equality exactly for copies of that graph. |

The vertices are labelled $0,\ldots,n-1$. There is no assumption of connectivity. The [index](../Turan/Index.lean) counts each unordered connected induced triple once and uses degrees in the full graph. The proofs also work for any labeling of a legal move, as expressed in the two lemmas [triangle_free_bound](../RunnerUp/Bipartite.lean) and [multipartite_bound](../RunnerUp/Classification.lean).

## Reducing to one move

The main reduction is [reduces_to_pair](../RunnerUp/Classification.lean). Given a graph $G$, construct a complete multipartite graph $H$ dominating every degree. The [recursive construction](../RunnerUp/Rigid.lean) proves rigidity when all the degrees agree. Three cases suffice for $r\ge3$.

1. If $H$ is unbalanced, the [last transfers](../RunnerUp/LastPair.lean) reach a graph $C$ obtained by moving a vertex between equally large balanced classes. Unless $G=C$, a transfer or two lost degree units give enough squared-weight loss to prove [strict comparison](../RunnerUp/Far.lean). The [variance bound](../RunnerUp/Variance.lean) centers the weights at $\sqrt{3A}$, where $A$ is the mean squared vertex degree of $C$.
2. If $H$ is balanced and $G$ lacks at least two edges in count, [two_missing](../RunnerUp/TwoMissing.lean) proves a strict loss to some equal-size move. The [clipping proof](../RunnerUp/Clipping.lean) bounds the loss at one vertex by replacing it with a copy of a nonneighbor. When all candidate classes have size at most two, the direct estimate below applies.
3. At a deficit of one edge, [dominate_near](../RunnerUp/Rigid.lean) gives either a subgraph of $H$ or the degree and triple-count bounds needed for the [exceptional cycle case](../RunnerUp/Cycle.lean). For a subgraph the one missing edge either [joins two singleton classes](../RunnerUp/Singleton.lean), giving exactly the corresponding move, or [loses strictly](../RunnerUp/Edge.lean).

For $r=2$ a [separate comparison](../RunnerUp/RigidTwo.lean) handles triangle-free graphs that are not bipartite. The proof uses a [path count](../RunnerUp/BipCounts.lean), the [two possible weights](../RunnerUp/BipDev.lean) of a connected triple in a complete bipartite graph, and [the lost triples at a missing edge](../RunnerUp/BipMissing.lean). The five-vertex exception only needs the maximum degree bound of two.

## Two estimates used in the formal proof

### Candidates with classes of size at most two

[Dense.lean](../RunnerUp/Dense.lean) proves a slightly more general comparison. For $n\ge4$, a complete multipartite graph $C$ of minimum degree at least $n-2$ beats every graph on the same vertices with fewer edges. Put $a=n-3/2$. For the incidence bound $f$ in Section 1,

$$
(d^2+a^2)f(d)=a^3d-\frac{d^2(a-d)^2}{2}.
$$

The sum of the left side bounds $Q+3a^2m$ from above, with equality for $C$. Its deduction from $2a^3e(C)$ is at most $n^3/8$ because $|a-d|=1/2$ on $C$. The squared deviations from $\sqrt3a$ total at most $3\binom n3/4$. The extra edge supplies $2a^3$, strictly more than the sum of those two bounds.

### A deficit of one edge

The proof in Sections 4–5 compares the sum $U_*$ on all triples using convexity. [Spread.lean](../RunnerUp/Spread.lean) instead uses a variance bound. For one triple let $w$ be the root mean square of its degrees, $u$ their mean, and $v$ their variance with divisor three. Then $(w-u)(w+u)=v$. If $G$ and $C$ have the same number of edges, the sums of $u$ cancel. The [moment formulas](../RunnerUp/Moments.lean) give

$$
\sum v=\frac{n-2}{9}\left(n\sum_i d_i^2-(2e)^2\right).
$$

Suppose $0<L\le H$, the degrees of $G$ lie in $[L,L+2]$, the degrees of $C$ are at most $H$, and $\sum d_G^2-\sum d_C^2\le k$. The variance of the degrees of $G$ is at most one. Applying the triple identity to each graph and subtracting gives

$$
\frac{U_*(G)-U_*(C)}{\sqrt3}
\le \frac{n(n-2)}{18}\left(\frac{n(H-L)}{LH}+\frac{k}{H}\right).
$$

For a deleted edge between classes of sizes $a\le b$, compare with a move from sizes $p,p$. Take $L=n-b-1$, $H=n-p+1$ and [the exact difference](../RunnerUp/EdgeDegrees.lean) $k=2(a+b)+2-6p$. The [omitted triples](../RunnerUp/OmittedEdge.lean) cost more than this possible gain in each of the [three configurations with $b\ge2$](../RunnerUp/EdgeMargin.lean). For the cycle case take $L=n-3$, $H=n-1$ and $k=0$. There are at least four more disconnected triples than in the balanced graph. Their [omitted weight](../RunnerUp/OmittedCycle.lean) again gives strict comparison after the move.

## Selecting the better of two moves

Write $n=rq+t$ with $0\le t<r$. A move of a fixed size has a [unique shape](../RunnerUp/MoveIso.lean). Two different sizes are possible exactly when $2\le t\le r-2$. The [offset moments](../RunnerUp/Offsets.lean), [summed expansion](../RunnerUp/Expansion.lean) and [omitted weights](../RunnerUp/Omitted.lean) connect the graph scores to the [integer sign test](../Choice.lean). The resulting [strict comparison](../RunnerUp/Compare.lean) yields exactly the three thresholds of Theorem 1. The [final selection](../RunnerUp/Selected.lean) includes the case when only one size repeats.

No part of this argument assumes the outcome of an enumeration.
