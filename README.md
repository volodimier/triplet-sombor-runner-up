# Second place and sharp gaps for the triplet Sombor index

[Paper](paper/Runner-up.pdf) · [Classification proof](paper/Classification.md) · [Direct proof of the gap](paper/Direct-gap.md) · [Formal statements](Challenge.lean) · [Verification](Verification.md)

Which graph finishes second, and how close can it get to the winner? **Lean 4 proves the full runner-up classification and both sharp uniform gap constants.** Every admissible order and clique limit has a unique runner-up up to isomorphism, except for one tie on three vertices.

## The gap theorem

Let $3\le n$ and $2\le r\le n$. Consider all simple graphs on $n$ vertices with no clique of size $r+1$. The graph can be disconnected. The triplet Sombor index counts each three-element vertex set $A$ once when the graph it induces is connected. The degrees come from the full graph.

$$
F(G)=\sum_{A\colon G[A]\text{ connected},\ |A|=3}\sqrt{\sum_{v\in A}d_G(v)^2}.
$$

The balanced complete $r$-partite graph $T=T_r(n)$ uniquely maximizes this index up to isomorphism by [the previous project](https://github.com/volodimier/triplet-sombor-turan/tree/4e2a401f8184e5b5beb3772da118f5c361df3f7b). For every graph $G$ in the family that is not isomorphic to $T$, put $L=(F(T)-F(G))/(n(n-2))$.

| Orders | Sharp bound | Why it is optimal |
| --- | --- | --- |
| $n\ge3$ | $L\ge(2\sqrt3-\sqrt6)/3$ | Equality holds exactly when $n=r=3$ and $G$ is the three-vertex path. |
| $n\ge4$ | $L>2\sqrt3/9$ | The loss for $K_{q-1,q+1}$ against $K_{q,q}$ approaches this value after normalization. Every larger coefficient fails at a finite order. |

These constants are uniform in $n$ and $r$. They measure the total loss, without dividing by the number of missing edges. The [Lean proof](RunnerUp/Gap.lean) establishes Theorem 2 of the paper directly. It bounds every possible last balancing step, so it never needs to know which graph comes second.

## Which graph comes second?

For six vertices with four-cliques forbidden, the winning group sizes are $(2,2,2)$. Moving one vertex gives $(1,2,3)$. Join all vertices in different groups and none in the same group. The scores are approximately 138.5641 and 123.8436.

Theorem 1 of the [working paper](paper/Runner-up.pdf) gives the rule. Write $n=rq+t$ with $0\le t<r$. The winner has $r-t$ parts of size $q$ and $t$ parts of size $q+1$.

| Scope | Second place |
| --- | --- |
| $n=3$, $r=2$ | [The empty graph and the single-edge graph](RunnerUp/Three.lean) tie at zero. |
| $n=r=3$ | The two-edge path is uniquely second up to isomorphism. |
| $n\ge4$, $r=2$ | [The complete bipartite graph](RunnerUp/Bipartite.lean) with parts $q-1,q+t+1$. |
| $n\ge4$, $3\le r\le n$ | [Replace two equal parts](RunnerUp/Classification.lean) of size $p$ by parts of size $p-1$ and $p+1$. Drop any empty class and put in every edge between different classes. |

If only one size repeats, use that size. If both repeat, use $p=q$ except when $r=4$ and $q\ge2$, $r=5$ and $q\ge3$, or $r=6$ and $q\ge t+4$. In these three cases use $p=q+1$. For $r=n$ the move simply deletes one edge from the complete graph.

The [proof guide](paper/Classification.md) follows the Lean argument. It explains how every competitor is compared with a candidate, why the [choice between two moves](RunnerUp/Compare.lean) is strict, and where the formal proof uses different estimates from the [paper](paper/Runner-up.tex).

## What Comparator checks

The [configuration](comparator.json) selects thirteen declarations in the `RunnerUp` namespace. The independent [specification](Challenge.lean) imports only Mathlib. Its thirteen placeholders are intentional. The [solution](Solution.lean) and its proof dependencies contain no placeholders.

| Result | Lean declarations |
| --- | --- |
| Uniform bounds and equality | [`uniform_gap`, `strict_gap`](Solution.lean) |
| Sharpness for all orders and the extremal example | [`larger_gap_fails`, `three_three_attained`](RunnerUp/Three.lean) |
| Sharpness from order four | [`larger_four_fails`](RunnerUp/Witness.lean) |
| Second place on three vertices | [`three_two`, `three_two_score`, `three_two_tie`, `three_three`](RunnerUp/Three.lean) |
| Triangle-free second place from order four | [`triangle_free_runner_up`](RunnerUp/Bipartite.lean) |
| Second place from three parts and order four | [`multipartite_runner_up`](RunnerUp/Classification.lean) |
| Unrestricted second place | [`unrestricted`, `unrestricted_attained`](RunnerUp/Unrestricted.lean) |

## Reproduce the checks

Use Lean and Lake through elan, Python 3.10+ and g++ with C++17 and 128-bit integer support. The [toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json) pin Lean 4.37.0 and Mathlib v4.37.0. From the repository root, run

```sh
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Combinatorics.SimpleGraph.Acyclic \
  Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.Extremal.Turan \
  Mathlib.Tactic.Bound Mathlib.Tactic.Contrapose \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases \
  Mathlib.Tactic.GCongr Mathlib.Tactic.IntervalCases \
  Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination \
  Mathlib.Tactic.NormNum.RealSqrt Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring
python3 verify.py
```

The cache step saves build time. The [verification script](verify.py) builds the project, audits public theorem dependencies, runs the finite tests and replays project declarations in Lean's kernel. For the separate Comparator check on a supported Linux host with bubblewrap, run this from a fresh checkout.

```sh
lake comparator --config comparator.json --paranoid
```

The [finite checks](checks/) cover every labelled graph on three through seven vertices, all 135 parameter pairs through order 17 using degree bounds, and 1,785 comparisons with both moves available. The formal theorems do not rely on these searches.

## AI disclosure and scope

[Volodymyr Osmuk](https://orcid.org/0009-0000-4026-2249) initiated and directed this project. OpenAI ChatGPT and Codex generated the mathematical arguments, Lean proofs, computational tests and manuscript. Anthropic’s Claude suggested the one-vertex pattern while reviewing the earlier Turán project and later independently reviewed this work. The [verification record](Verification.md#standard-sandbox-review) describes the mechanical checks on all thirteen statements. The paper has not undergone human peer review. Priority remains unconfirmed.

The [Turan modules](Turan/) are reused under the [MIT license](LICENSE) from [Triplet Turán, registered revision](https://github.com/volodimier/triplet-sombor-turan/tree/4e2a401f8184e5b5beb3772da118f5c361df3f7b/Turan). The prior [Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000225&version=1) covers that earlier result. See [formalization metadata](formalization.yaml) for sources and [citation details](CITATION.cff) for this repository.
