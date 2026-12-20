# Sharp uniform gaps for the triplet Sombor index

[Paper](paper/Runner-up.pdf) · [Direct proof of the gap](paper/Direct-gap.md) · [Formal statements](Challenge.lean) · [Verification](Verification.md)

How close can a different graph come to the winner? **Both best possible uniform gap constants are proved in Lean 4.** The paper also proposes a general rule for second place. The formal proof of that rule is complete for graphs on three vertices and for the unrestricted case. The other cases remain in progress.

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

Theorem 1 of the [working paper](paper/Runner-up.pdf) gives a proposed rule for all sizes, including cases with two possible moves. The [LaTeX source](paper/Runner-up.tex) and [direct proof supplement](paper/Direct-gap.md) describe the two arguments separately.

| Scope | Lean status |
| --- | --- |
| $n=3$, $r=2$ | [Every nonwinner scores zero](RunnerUp/Three.lean). The empty and one-edge graphs tie. |
| $n=r=3$ | The path is uniquely second up to isomorphism. |
| $n=r\ge4$ | [The complete graph missing one edge](RunnerUp/Unrestricted.lean) is uniquely second up to isomorphism. |
| $4\le n$, $2\le r<n$ | Written proof and finite tests. General second place and uniqueness still need formalization. |

For the remaining classification, [the selected pair](RunnerUp/Parts.lean) and [its legal move](RunnerUp/Candidate.lean) are checked for $r\ge3$. The [moment changes](RunnerUp/Move.lean), [single-triple estimate](RunnerUp/Scalar.lean) and [polynomial sign tests](Choice.lean) are also checked. The formal argument still has to exclude every other shape and connect the sum of the estimates to the score comparison.

## What Comparator checks

The [configuration](comparator.json) selects ten declarations in the `RunnerUp` namespace. The independent [specification](Challenge.lean) imports only Mathlib. Its ten placeholders are intentional. The [solution](Solution.lean) and its proof dependencies contain no placeholders.

| Result | Lean declarations |
| --- | --- |
| Uniform bounds and equality | [`uniform_gap`, `strict_gap`](Solution.lean) |
| Sharpness for all orders and the extremal example | [`larger_gap_fails`, `three_three_attained`](RunnerUp/Three.lean) |
| Sharpness from order four | [`larger_four_fails`](RunnerUp/Witness.lean) |
| Second place on three vertices | [`three_two_score`, `three_two_tie`, `three_three`](RunnerUp/Three.lean) |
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

## Credits and scope

[Volodymyr Osmuk](https://orcid.org/0009-0000-4026-2249) directed the work. OpenAI ChatGPT and Codex generated the mathematical arguments, Lean proofs, tests and exposition. Claude's review of the earlier project suggested the one-vertex pattern. No human peer review or publication priority is claimed.

The [Turan modules](Turan/) are reused under the [MIT license](LICENSE) from [Triplet Turán, registered revision](https://github.com/volodimier/triplet-sombor-turan/tree/4e2a401f8184e5b5beb3772da118f5c361df3f7b/Turan). The prior [Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000225&version=1) covers that earlier result. See [formalization metadata](formalization.yaml) for sources and [citation details](CITATION.cff) for this repository.
