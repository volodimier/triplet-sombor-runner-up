module

public import Turan.Model

/-!
# Choosing an equal-size pair to compare with a deleted edge

For endpoints in equal parts we can use those parts. For endpoints in
unequal parts, any third part matches exactly one of their sizes.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO Finset

variable {n r : ℕ}

/-- An ordered pair of classes, at least one of size two or larger,
determines an available move and the corresponding size constraints. -/
theorem edge_pair (_hn : 4 ≤ n) (hr : 3 ≤ r) (_hrn : r ≤ n)
    (c : Fin n → Fin r) (hb : Balanced (part c)) (u v : Fin r) (huv : u ≠ v)
    {a b : ℕ} (ha : part c u = a) (hb' : part c v = b) (hle : a ≤ b) (hbig : 2 ≤ b) :
    ∃ (x : Fin n) (i j : Fin r) (p : ℕ), c x = i ∧ i ≠ j ∧ part c i = p ∧ part c j = p ∧
      ((a = p ∧ b = p ∧ 2 ≤ p ∧ 3*p ≤ n+1) ∨ (a+1 = p ∧ b = p ∧ 2 ≤ p ∧ 3*p ≤ n+1) ∨
       (a = p ∧ b = p+1 ∧ 1 ≤ p ∧ 3*p+1 ≤ n)) := by
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u,v} : Finset (Fin r)) < #(univ : Finset (Fin r)) by
      rw [card_pair huv, card_univ, Fintype.card_fin]; omega)
  have hs := sum_le_sum_of_subset (f := part c) (subset_univ (insert k {u, v}))
  rw [sum_insert hk, sum_pair huv, sum_part, Fintype.card_fin, ha, hb'] at hs
  have hku : k ≠ u ∧ k ≠ v := by simpa using hk
  have := hb v u
  have := hb v k
  have := hb k u
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < part c u by omega)
  have hxu : c x = u := (mem_filter.mp hx).2
  rcases hle.eq_or_lt with he | hlt
  · exact ⟨x, u, v, b, hxu, huv, ha.trans he, hb', Or.inl ⟨he, rfl, hbig, by omega⟩⟩
  by_cases h : part c k = b
  · obtain ⟨y, hy⟩ := card_pos.mp (show 0 < part c k by omega)
    exact ⟨y, k, v, b, (mem_filter.mp hy).2, hku.2, h, hb',
      Or.inr (Or.inl ⟨by omega, rfl, hbig, by omega⟩)⟩
  · exact ⟨x, u, k, a, hxu, hku.1.symm, ha, by omega,
      Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩)⟩

end RunnerUp
