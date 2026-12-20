module

public import RunnerUp.EvenGap
public import RunnerUp.Feasible

/-!
# Finite witnesses for the optimal coefficient from order four

For every proposed improvement, a complete bipartite graph with parts
`q-1` and `q+1` violates the proposed bound. Its positive gap also proves
that it is a genuinely different graph up to relabelling.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open SimpleGraph TSO TripletTuran

/-- No larger coefficient works uniformly over graphs of order at least four. -/
theorem larger_four_fails (C : ℝ) (hC : 2 * Real.sqrt 3 / 9 < C) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n ∧ G.CliqueFree 3 ∧
      ¬ Nonempty (G ≃g turanGraph n 2) ∧
      index (turanGraph n 2) - index G < C * n * ((n : ℝ) - 2) := by
  obtain ⟨q, hq, hu⟩ := even_upper_exists C hC
  let c := colors (2*q) 2 (by decide)
  let x : Fin (2*q) := ⟨0, by omega⟩
  have hx : c x = 0 := rfl
  obtain ⟨h0, h1⟩ := color_pair q hq
  refine ⟨2*q, multi (recolor c x 1), by omega, multi_free _, ?_, ?_⟩
  · rintro ⟨e⟩
    have hg := even_gap hq c x hx h0 h1
    have ht : multi c = turanGraph (2*q) 2 := turan_colors _ _ _
    rw [ht, index_iso _ e, sub_self] at hg
    have hpos : 0 < (↑(2*q : ℕ) : ℝ) - 2 :=
      sub_pos.mpr (by exact_mod_cast (show 2 < 2*q by omega))
    exact (not_lt_of_ge (by positivity)) hg
  · rw [← turan_colors _ _ (by decide)]
    push_cast
    exact even_below hq c x hx h0 h1 C hu

end RunnerUp
