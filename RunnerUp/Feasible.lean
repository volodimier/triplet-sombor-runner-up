module

public import Turan.Model

/-!
# Admissibility and the two balanced part sizes

A clique in a complete multipartite graph uses each colour at most once.
For two colours, the total number of vertices and the balance condition
determine both part sizes up to their order.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO Finset

/-- Each colour occurs at most once in a clique. -/
theorem multi_free {n r : ℕ} (c : Fin n → Fin r) : (multi c).CliqueFree (r+1) := by
  intro s hs
  have h : s.card ≤ (univ : Finset (Fin r)).card := by
    refine card_le_card_of_injOn c (fun _ _ => mem_univ _) ?_
    intro x hx y hy he
    exact by_contra fun hxy => (hs.1 hx hy hxy : c x ≠ c y) he
  rw [card_univ, Fintype.card_fin, hs.2] at h
  omega

/-- The two balanced parts at even order are equal. -/
theorem color_pair (q : ℕ) (_hq : 2 ≤ q) :
    let c := colors (2*q) 2 (by decide)
    part c 0 = q ∧ part c 1 = q := by
  intro c
  have hs := sum_part c
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide,
      sum_pair (by decide : (0 : Fin 2) ≠ 1), Fintype.card_fin] at hs
  have hb : Balanced (part c) := colors_balanced _ _ _
  have h₀ := hb 0 1
  have h₁ := hb 1 0
  omega

/-- At odd order label the smaller part first. -/
theorem odd_color_pair (q : ℕ) (_hq : 2 ≤ q) :
    let c := colors (2*q+1) 2 (by decide)
    ∃ i j : Fin 2, i ≠ j ∧ part c i = q ∧ part c j = q+1 := by
  intro c
  have hs := sum_part c
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide,
      sum_pair (by decide : (0 : Fin 2) ≠ 1), Fintype.card_fin] at hs
  have hb : Balanced (part c) := colors_balanced _ _ _
  have h₀ := hb 0 1
  have h₁ := hb 1 0
  by_cases h : part c 0 ≤ part c 1
  · exact ⟨0, 1, by decide, by omega, by omega⟩
  · exact ⟨1, 0, by decide, by omega, by omega⟩

end RunnerUp
