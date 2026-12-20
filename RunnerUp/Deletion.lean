module

public import Turan.Balance
public import Turan.Model

@[expose] public section

/-!
# A degree loss cannot be confined to a minimum-degree vertex

If only one vertex loses degree from a balanced complete multipartite graph,
the edge deficit is half the degree deficit there. Replacing the vertex by a
copy of a nonneighbor would recover at least the full deficit and contradict
Turán's theorem. The two graphs need not have nested edge sets.
-/

noncomputable section
namespace RunnerUp
open SimpleGraph Finset TSO

/-- A balanced complete multipartite graph has the Turán edge count, regardless
of the labeling of the vertices and colors. -/
theorem balanced_edge_count {n r : ℕ} (hr : 0 < r) (c : Fin n → Fin r)
    (hb : Balanced (part c)) :
    (multi c).edgeFinset.card = (turanGraph n r).edgeFinset.card := by
  let b := colors n r hr
  have he : Nonempty (multi b ≃g turanGraph n r) := by
    rw [show multi b = turanGraph n r from turan_colors n r hr]
    exact ⟨Iso.refl⟩
  have hh : (∑ w, ((multi c).degree w : ℝ)) = ∑ w, ((multi b).degree w : ℝ) := by
    rw [multi_degree_sum, multi_degree_sum]
    exact balanced_sums _ _ (sum_part c) (sum_part b) hb (colors_balanced n r hr)
      (fun a => (a : ℝ) * ((Fintype.card (Fin n) - a : ℕ) : ℝ))
  have hs : (∑ w, (multi c).degree w) = ∑ w, (multi b).degree w := by
    exact_mod_cast hh
  rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges,
    he.some.card_edgeFinset_eq] at hs
  omega

/-- If a minimum-degree vertex of a balanced majorant loses degree, at least
one other vertex loses degree as well. -/
theorem other_loss {n r : ℕ} (hr : 2 ≤ r) (_hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : G.CliqueFree (r+1))
    (c : Fin n → Fin r) (hb : Balanced (part c))
    (hdom : ∀ w, G.degree w ≤ (multi c).degree w) (v : Fin n)
    (hv : G.degree v < (multi c).degree v)
    (hmin : ∀ w, (multi c).degree v ≤ (multi c).degree w) :
    ∃ w, w ≠ v ∧ G.degree w < (multi c).degree w := by
  -- The replacement argument also works when some classes are empty.
  by_contra! h
  have hsame (w : Fin n) (hw : w ≠ v) : G.degree w = (multi c).degree w :=
    le_antisymm (hdom w) (h w hw)
  have heq : ∑ w ∈ univ.erase v, G.degree w = ∑ w ∈ univ.erase v, (multi c).degree w :=
    sum_congr rfl fun w hw => hsame w (mem_erase.mp hw).1
  have hg := G.sum_degrees_eq_twice_card_edges
  have hm := (multi c).sum_degrees_eq_twice_card_edges
  rw [← add_sum_erase _ _ (mem_univ v), heq] at hg
  rw [← add_sum_erase _ _ (mem_univ v)] at hm
  obtain ⟨u, hu, hu'⟩ := exists_mem_notMem_of_card_lt_card
    (show (G.neighborFinset v).card < ((multi c).neighborFinset v).card from hv)
  have hne := ((mem_neighborFinset _ _ _).mp hu).ne.symm
  have hna : ¬ G.Adj u v := fun ha => hu' ((mem_neighborFinset _ _ _).mpr ha.symm)
  have hp : 0 < r := by omega
  have hle := (isTuranMaximal_turanGraph (n := n) hp).2 (hf.replaceVertex u v)
  rw [G.card_edgeFinset_replaceVertex_of_not_adj hna, hsame u hne,
    ← balanced_edge_count hp c hb] at hle
  have := hmin u
  omega

end RunnerUp
