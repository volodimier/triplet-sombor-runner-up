module

public import RunnerUp.Move

/-!
# Deleting the edge between singleton parts

Recoloring the first endpoint into the second singleton deletes exactly
that edge. This identifies the exceptional equality case on the same
vertex set, without passing to a graph isomorphism.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset

variable {n r : ℕ}

theorem singleton_delete (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hg : G ≤ multi c)
    (he : G.edgeFinset.card + 1 = (multi c).edgeFinset.card)
    (x y : Fin n) (hxy : (multi c).Adj x y) (hn : ¬ G.Adj x y)
    (ha : part c (c x) = 1) (hb : part c (c y) = 1) :
    G = multi (recolor c x (c y)) := by
  have unique_y (w : Fin n) (hw : c w = c y) : w = y := by
    obtain ⟨z,hz⟩ := card_eq_one.mp hb
    have h₁ : w ∈ ({z} : Finset (Fin n)) := hz ▸ mem_filter.mpr ⟨mem_univ _,hw⟩
    have h₂ : y ∈ ({z} : Finset (Fin n)) := hz ▸ mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact (mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm
  have hsub : G ≤ multi (recolor c x (c y)) := by
    intro v w hvw
    change recolor c x (c y) v ≠ recolor c x (c y) w
    by_cases hv : v = x
    · subst v
      rw [recolor, ite_eq_left rfl, recolor, ite_eq_right hvw.ne']
      exact fun heq => hn ((unique_y w heq.symm) ▸ hvw)
    rw [recolor, ite_eq_right hv]
    by_cases hw : w = x
    · subst w
      rw [recolor, ite_eq_left rfl]
      exact fun heq => hn ((unique_y v heq) ▸ hvw.symm)
    rw [recolor, ite_eq_right hw]
    exact hg hvw
  have hm := move_edges c x (c x) (c y) rfl hxy
  rw [ha, hb, sub_self, zero_add, ← he, Nat.cast_add, Nat.cast_one] at hm
  apply edgeFinset_inj.mp
  apply eq_of_subset_of_card_le (edgeFinset_mono hsub)
  exact_mod_cast (show ((multi (recolor c x (c y))).edgeFinset.card:ℝ) ≤
    G.edgeFinset.card by linarith)

end RunnerUp
