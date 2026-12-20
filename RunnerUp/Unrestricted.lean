module

public import RunnerUp.Gap

@[expose] public section

/-!
# The runner-up when the clique restriction is vacuous

Excluding the complete graph on n vertices is precisely forbidding a clique
of size n. The strict gap for clique limit n − 1 then gives both the second
score and its equality case.
-/

noncomputable section
namespace RunnerUp
open SimpleGraph Finset
open TripletTuran (index index_iso)

/-- The balanced (n − 1)-partite graph is admissible and is not complete. -/
theorem unrestricted_attained {n : ℕ} (hn : 4 ≤ n) :
    (turanGraph n (n-1)).CliqueFree (n+1) ∧
    ¬ Nonempty (turanGraph n (n-1) ≃g turanGraph n n) := by
  refine ⟨cliqueFree_of_card_lt (by simp), ?_⟩
  rw [turanGraph_eq_top.mpr (Or.inr le_rfl : n = 0 ∨ n ≤ n)]
  rintro ⟨e⟩
  have ht : turanGraph n (n-1) = ⊤ := by
    apply eq_top_iff_forall_ne_adj.mpr
    intro x y hxy
    apply e.map_rel_iff.mp
    rw [top_adj]
    exact e.injective.ne hxy
  have := turanGraph_eq_top.mp ht
  omega

/-- At clique limit n, equality at the second score characterizes the complete
graph with one edge removed, up to isomorphism. -/
theorem unrestricted {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hne : ¬ Nonempty (G ≃g turanGraph n n)) :
    index G ≤ index (turanGraph n (n-1)) ∧
    (index G = index (turanGraph n (n-1)) ↔ Nonempty (G ≃g turanGraph n (n-1))) := by
  have hf : G.CliqueFree (n-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    intro s hs
    have hall : s = univ := eq_univ_of_card _ (by simpa using hs.card_eq)
    have ht : G = ⊤ := isClique_univ.mp (by simpa [hall] using hs.isClique)
    apply hne
    rw [ht, turanGraph_eq_top.mpr (Or.inr le_rfl)]
    exact ⟨Iso.refl⟩
  by_cases h : Nonempty (G ≃g turanGraph n (n-1))
  · have he := index_iso G h.some
    exact ⟨he.le, iff_of_true he h⟩
  · have hgap := gap_four G hn (by omega : 2 ≤ n-1) (by omega) hf h
    have hn' : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    have hlt : index G < index (turanGraph n (n-1)) :=
      sub_pos.mp (lt_trans (by positivity) hgap)
    exact ⟨hlt.le, iff_of_false hlt.ne h⟩

end RunnerUp
