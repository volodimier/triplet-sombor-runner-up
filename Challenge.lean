module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Sharp uniform gaps for the triplet Sombor index

A finite simple graph on n vertices has no clique of size r+1, with
3 ≤ n and 2 ≤ r ≤ n. Compare its score with that of the balanced complete
r-partite graph, excluding copies of the latter. Disconnected graphs count.

The best constant multiplying n(n−2) in the loss is (2√3−√6)/3. Equality
occurs exactly for the three-vertex path competing with a triangle. From
order four the best constant is 2√3/9, with strict inequality at each order.
Both optimality statements include actual violating graphs for larger constants.

We also classify second place at order three and when r = n. The conjectured
general classification of second place is outside these statements.
The placeholders here specify the questions for Comparator. The solution
imports no part of this file.
-/

@[expose] public section
noncomputable section
namespace TripletTuran
open Finset SimpleGraph
open scoped Classical

/-- Count each connected induced triple once, using full-graph degrees. -/
def index {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ s ∈ (univ.powersetCard 3).filter (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
    Real.sqrt (∑ x ∈ s, (G.degree x : ℝ) ^ 2)

end TripletTuran

namespace RunnerUp
open SimpleGraph TripletTuran

theorem uniform_gap {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) (hn : 3 ≤ Fintype.card V) (hr : 2 ≤ r)
    (hrn : r ≤ Fintype.card V) (hf : G.CliqueFree (r+1))
    (hne : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    let n := Fintype.card V
    let a := (2 * Real.sqrt 3 - Real.sqrt 6) / 3 * n * ((n:ℝ)-2)
    let L := index (turanGraph n r) - index G
    a ≤ L ∧ (a = L ↔ n = 3 ∧ r = 3 ∧ Nonempty (G ≃g turanGraph 3 2)) := by
  sorry

theorem strict_gap {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) (hn : 4 ≤ Fintype.card V) (hr : 2 ≤ r)
    (hrn : r ≤ Fintype.card V) (hf : G.CliqueFree (r+1))
    (hne : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    2 * Real.sqrt 3 / 9 * Fintype.card V * ((Fintype.card V:ℝ)-2) <
      index (turanGraph (Fintype.card V) r) - index G := by
  sorry

theorem larger_gap_fails (c : ℝ) (hc : (2 * Real.sqrt 3 - Real.sqrt 6) / 3 < c) :
    ∃ (n r : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n ∧ 2 ≤ r ∧ r ≤ n ∧ G.CliqueFree (r+1) ∧
      ¬ Nonempty (G ≃g turanGraph n r) ∧
      index (turanGraph n r) - index G < c * (n : ℝ) * ((n : ℝ) - 2) := by
  sorry

theorem three_three_attained :
    (turanGraph 3 2).CliqueFree 4 ∧ ¬ Nonempty (turanGraph 3 2 ≃g turanGraph 3 3) ∧
    index (turanGraph 3 3) - index (turanGraph 3 2) = 2 * Real.sqrt 3 - Real.sqrt 6 := by
  sorry

theorem three_two_score (G : SimpleGraph (Fin 3)) (hf : G.CliqueFree 3)
    (hne : ¬ Nonempty (G ≃g turanGraph 3 2)) :
    index G = 0 ∧ index (turanGraph 3 2) - index G = Real.sqrt 6 := by
  sorry

theorem three_two_tie :
    ∃ G H : SimpleGraph (Fin 3), G.CliqueFree 3 ∧ H.CliqueFree 3 ∧
      ¬ Nonempty (G ≃g turanGraph 3 2) ∧ ¬ Nonempty (H ≃g turanGraph 3 2) ∧
      index G = 0 ∧ index H = 0 ∧ ¬ Nonempty (G ≃g H) := by
  sorry

theorem three_three (G : SimpleGraph (Fin 3)) (hne : ¬ Nonempty (G ≃g turanGraph 3 3)) :
    index G ≤ Real.sqrt 6 ∧ (index G = Real.sqrt 6 ↔ Nonempty (G ≃g turanGraph 3 2)) := by
  sorry

theorem larger_four_fails (C : ℝ) (hC : 2 * Real.sqrt 3 / 9 < C) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n ∧ G.CliqueFree 3 ∧
      ¬ Nonempty (G ≃g turanGraph n 2) ∧
      index (turanGraph n 2) - index G < C * n * ((n : ℝ) - 2) := by
  sorry

theorem unrestricted {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hne : ¬ Nonempty (G ≃g turanGraph n n)) :
    index G ≤ index (turanGraph n (n-1)) ∧
    (index G = index (turanGraph n (n-1)) ↔ Nonempty (G ≃g turanGraph n (n-1))) := by
  sorry

theorem unrestricted_attained {n : ℕ} (hn : 4 ≤ n) :
    (turanGraph n (n-1)).CliqueFree (n+1) ∧
    ¬ Nonempty (turanGraph n (n-1) ≃g turanGraph n n) := by
  sorry

end RunnerUp
