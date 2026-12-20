module

public import RunnerUp.Midpoint
public import RunnerUp.Move

/-!
# Gap for the proposed runner-up of odd bipartite order

For 2q+1 vertices the transfer from the smaller part to the larger part
changes the sizes from (q,q+1) to (q−1,q+2).
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO TripletTuran SimpleGraph Finset

/-- The gap for the odd bipartite transfer exceeds the uniform threshold. -/
theorem odd_gap {q : ℕ} (hq : 2 ≤ q) (c : Fin (2*q+1) → Fin 2) (x : Fin (2*q+1))
    (i j : Fin 2) (hx : c x = i) (hij : i ≠ j) (hi : part c i = q)
    (hj : part c j = q+1) :
    2 * Real.sqrt 3 / 9 * (↑(2*q+1 : ℕ) : ℝ) * ((↑(2*q+1 : ℕ) : ℝ) - 2) <
      index (multi c) - index (multi (recolor c x j)) := by
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hdeg (v : Fin (2*q+1)) :
      (q : ℝ) + 1/2 - 1/2 ≤ ((multi c).degree v : ℝ) ∧
      ((multi c).degree v : ℝ) ≤ (q : ℝ) + 1/2 + 1/2 := by
    have hc : part c (c v) = q ∨ part c (c v) = q+1 := by
      rcases (show c v = i ∨ c v = j by omega) with e | e
      · exact Or.inl (e.symm ▸ hi)
      · exact Or.inr (e.symm ▸ hj)
    rw [multi_degree, Fintype.card_fin]
    have hlo : (q : ℝ) ≤ ↑(2*q+1-part c (c v) : ℕ) := by
      exact_mod_cast (show q ≤ 2*q+1-part c (c v) by omega)
    have hhi : (↑(2*q+1-part c (c v) : ℕ) : ℝ) ≤ q+1 := by
      exact_mod_cast (show 2*q+1-part c (c v) ≤ q+1 by omega)
    constructor <;> linarith
  have hdev := dev_bound (multi c) ((q:ℝ)+1/2) (by omega) (by linarith) hdeg
  have hnon := dev_nonneg (multi (recolor c x j)) ((q:ℝ)+1/2)
  have hpoly := Sharp.bipartite_odd q hq'
  apply gap_of_margin _ _ ((q:ℝ)+1/2) (by positivity)
  rw [move_Q c x i j hx hij, move_m c x i j hx hij, hi, hj]
  push_cast at hdev ⊢
  linarith only [hdev, hnon, hpoly]

end RunnerUp
