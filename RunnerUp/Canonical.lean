module

public import RunnerUp.Deletion
public import RunnerUp.Feasible
public import Turan.Index

@[expose] public section

/-!
# Balanced majorants and the canonical Turán graph

Use Mathlib's edge equality theorem both to identify the score of any
balanced complete multipartite graph and to exclude equality of all
degrees for a competitor dominated by such a graph.
-/

namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r : ℕ}

private theorem canonical_order {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : Fintype.card V = n) (hm : G.IsTuranMaximal r) :
    Nonempty (G ≃g turanGraph n r) := by
  subst n
  exact hm.nonempty_iso_turanGraph

private theorem turan_of_count (hr : 0 < r) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hf : G.CliqueFree (r+1))
    (he : G.edgeFinset.card = (turanGraph n r).edgeFinset.card) :
    Nonempty (G ≃g turanGraph n r) := by
  apply canonical_order (Fintype.card_fin n)
  exact ⟨hf, fun _ _ ht => ((isTuranMaximal_turanGraph hr).2 ht).trans he.ge⟩

/-- Every balanced coloring gives the canonical score. -/
theorem balanced_index (hr : 0 < r) (b : Fin n → Fin r) (hb : Balanced (part b)) :
    index (multi b) = index (turanGraph n r) := by
  obtain ⟨e⟩ := turan_of_count hr (multi b) (multi_free b) (balanced_edge_count hr b hb)
  exact index_iso (multi b) e

/-- A nonwinner loses at least one degree unit at some vertex relative
to any balanced complete multipartite graph dominating its degrees. -/
theorem exists_loss (hr : 0 < r) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hf : G.CliqueFree (r+1)) (hne : ¬ Nonempty (G ≃g turanGraph n r))
    (c : Fin n → Fin r) (hb : Balanced (part c))
    (hdom : ∀ v, G.degree v ≤ (multi c).degree v) :
    ∃ v, G.degree v < (multi c).degree v := by
  by_contra! h
  have he : ∑ v, G.degree v = ∑ v, (multi c).degree v :=
    sum_congr rfl fun v _ => le_antisymm (hdom v) (h v)
  rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges,
    balanced_edge_count hr c hb] at he
  exact hne (turan_of_count hr G hf (by omega))

end RunnerUp
