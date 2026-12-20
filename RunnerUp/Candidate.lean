module

public import RunnerUp.Parts
public import RunnerUp.Move
public import RunnerUp.Feasible
public import RunnerUp.Deletion

@[expose] public section

/-!
# Admissibility of the selected runner-up candidate

Transferring a vertex between equally large parts lowers the edge count
by one. Thus the candidate satisfies the clique restriction and cannot
be a relabeling of the balanced graph.
-/

namespace RunnerUp
open TSO SimpleGraph

/-- For at least three colors the selected pair yields an admissible
nonwinner with exactly one fewer edge than the Turán graph. -/
theorem selected_competes {n r : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n) :
    let c := colors n r (by omega)
    ∃ (x : Fin n) (i j : Fin r), c x = i ∧ i ≠ j ∧
      part c i = selected n r ∧ part c j = selected n r ∧
      (multi (recolor c x j)).CliqueFree (r+1) ∧
      ¬ Nonempty (multi (recolor c x j) ≃g turanGraph n r) ∧
      (multi (recolor c x j)).edgeFinset.card + 1 = (turanGraph n r).edgeFinset.card := by
  intro c
  obtain ⟨x, i, j, hx, hij, hi, hj⟩ := selected_parts hr hrn
  have he := move_edges c x i j hx hij
  rw [hi, hj, sub_self, zero_add, balanced_edge_count (by omega) c (colors_balanced n r _)] at he
  have hcount : (multi (recolor c x j)).edgeFinset.card + 1 = (turanGraph n r).edgeFinset.card := by
    exact_mod_cast (eq_add_of_sub_eq' he).symm
  refine ⟨x, i, j, hx, hij, hi, hj, multi_free _, ?_, hcount⟩
  rintro ⟨e⟩
  have := e.card_edgeFinset_eq
  omega

end RunnerUp
