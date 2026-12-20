module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Second place and sharp gaps for the triplet Sombor index

A finite simple graph on n vertices has no clique of size r+1, with
3 ≤ n and 2 ≤ r ≤ n. Compare its score with that of the balanced complete
r-partite graph, excluding copies of the latter. Disconnected graphs count.

The best constant multiplying n(n−2) in the loss is (2√3−√6)/3. Equality
occurs exactly for the three-vertex path competing with a triangle. From
order four the best constant is 2√3/9, with strict inequality at each order.
Both optimality statements include actual violating graphs for larger constants.

For n ≥ 4 the runner-up is unique up to isomorphism. If r = 2 its
part sizes are floor(n/2)−1 and ceil(n/2)+1. For r ≥ 3 we move one
vertex between equal parts of the size specified below and include all
edges between the resulting classes. At n = 3 the path is second to
the triangle for r = 3. For r = 2 the zero- and one-edge graphs tie.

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

namespace TSO
open Finset SimpleGraph

/-- All part sizes differ by at most one. -/
def Balanced {r : ℕ} (a : Fin r → ℕ) : Prop := ∀ i j, a i ≤ a j + 1

variable {V : Type} [Fintype V] {r : ℕ}

/-- The size of class i, allowing a class to be empty. -/
def part (c : V → Fin r) (i : Fin r) : ℕ := (univ.filter (fun v => c v = i)).card

/-- A complete multipartite graph. -/
def multi (c : V → Fin r) : SimpleGraph V where
  Adj v w := c v ≠ c w
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (c : V → Fin r) : DecidableRel (multi c).Adj :=
  fun v w => inferInstanceAs (Decidable (c v ≠ c w))

end TSO

namespace RunnerUp
open SimpleGraph TripletTuran TSO

/-- Move x to class j. -/
def recolor {n r : ℕ} (c : Fin n → Fin r) (x : Fin n) (j : Fin r) : Fin n → Fin r :=
  fun v => if v = x then j else c v

/-- With r ≥ 3 use the larger pair if the smaller size occurs once.
If both repeat, use the larger pair only at the three thresholds. -/
def selected (n r : ℕ) : ℕ :=
  let q := n / r
  let t := n % r
  if r - t = 1 ∨ (2 ≤ t ∧
      ((r = 4 ∧ 2 ≤ q) ∨ (r = 5 ∧ 3 ≤ q) ∨ (r = 6 ∧ t + 4 ≤ q)))
  then q + 1 else q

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

/-- This also excludes any third shape in the exceptional tie. -/
theorem three_two (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (hf : G.CliqueFree 3) :
    (¬ Nonempty (G ≃g turanGraph 3 2)) ↔ G.edgeFinset.card ≤ 1 ∧ index G = 0 := by
  sorry

/-- The second graph is complete bipartite, with the smaller class
one vertex smaller than in the balanced graph. -/
theorem triangle_free_runner_up {n : ℕ} (hn : 4 ≤ n) :
    ∃ (c : Fin n → Fin 2) (i j : Fin 2), i ≠ j ∧
      part c i = n/2-1 ∧ part c j = n-n/2+1 ∧ (multi c).CliqueFree 3 ∧
      ¬ Nonempty (multi c ≃g turanGraph n 2) ∧
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ¬ Nonempty (G ≃g turanGraph n 2) →
        index G ≤ index (multi c) ∧ (index G = index (multi c) ↔ Nonempty (G ≃g multi c)) := by
  sorry

/-- Starting from a balanced partition, the prescribed equal-size move
loses one edge and uniquely maximizes the index among all nonwinners. -/
theorem multipartite_runner_up {n r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n) :
    ∃ (b : Fin n → Fin r) (x : Fin n) (i j : Fin r),
      Balanced (part b) ∧ b x = i ∧ i ≠ j ∧
      part b i = selected n r ∧ part b j = selected n r ∧
      (multi (recolor b x j)).CliqueFree (r+1) ∧
      ¬ Nonempty (multi (recolor b x j) ≃g turanGraph n r) ∧
      (multi (recolor b x j)).edgeFinset.card + 1 = (turanGraph n r).edgeFinset.card ∧
      ∀ G : SimpleGraph (Fin n), G.CliqueFree (r+1) → ¬ Nonempty (G ≃g turanGraph n r) →
        index G ≤ index (multi (recolor b x j)) ∧
        (index G = index (multi (recolor b x j)) ↔ Nonempty (G ≃g multi (recolor b x j))) := by
  sorry

end RunnerUp
