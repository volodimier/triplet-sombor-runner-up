module

public import RunnerUp.Move
public import RunnerUp.OmittedEdge

/-!
# Squared degrees at one edge below the maximum

A move from a pair of equal parts has a simple second difference for the
sum of squared degrees. We compare this change to a deficit of two degree
units, keeping track of the exact loss when a single edge is deleted.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset

variable {n r p : ℕ}

/-- One move between two p-parts lowers the sum of squared degrees by 4n−6p. -/
theorem degree_square_move (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) (hi : part c i = p) (hj : part c j = p) :
    (∑ v, ((multi c).degree v : ℝ)^2) -
      (∑ v, ((multi (recolor c x j)).degree v : ℝ)^2) = 4*(n:ℝ)-6*p := by
  have hp : 1 ≤ p := hi ▸ (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩ : 0 < part c i)
  have hn := sum_le_sum_of_subset (f := part c) (subset_univ {i,j})
  rw [sum_pair hij, hi, hj, sum_part, Fintype.card_fin] at hn
  rw [sum_multi c (fun d => (d:ℝ)^2), sum_multi (recolor c x j) (fun d => (d:ℝ)^2),
    Fintype.card_fin, move_sum c x i j hx hij (fun a => (a:ℝ)*((n-a : ℕ) : ℝ)^2), hi, hj]
  push_cast [Nat.cast_sub hp, Nat.cast_sub (show p ≤ n by omega),
    Nat.cast_sub (show p+1 ≤ n by omega), Nat.cast_sub (show p-1 ≤ n by omega)]
  ring

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) (hi : part c i = p) (hj : part c j = p)
    (he : G.edgeFinset.card + 1 = (multi c).edgeFinset.card)

include he in
private theorem edge_units :
    (∑ v, (((multi c).degree v : ℝ) - G.degree v)) = 2 := by
  rw [sum_sub_distrib, sub_eq_iff_eq_add]
  have h : (∑ v, (multi c).degree v) = 2 + ∑ v, G.degree v := by
    rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges, ← he]
    omega
  exact_mod_cast h

include hx hij hi hj he in
/-- Each unit lost at an entry whose final value is at least B reduces
the squared-degree sum by at least 2B+1. -/
theorem degree_square_bound (hd : ∀ v, G.degree v ≤ (multi c).degree v) (B : ℕ)
    (hmin : ∀ v, G.degree v < (multi c).degree v → B ≤ G.degree v) :
    (∑ v, (G.degree v : ℝ)^2) ≤ (∑ v, ((multi (recolor c x j)).degree v : ℝ)^2) +
      (4*((n:ℝ)-p-B)-2-2*p) := by
  have h (v : Fin n) :
      (2*(B:ℝ)+1) * (((multi c).degree v:ℝ) - G.degree v) ≤
        ((multi c).degree v:ℝ)^2 - (G.degree v:ℝ)^2 := by
    rcases (hd v).eq_or_lt with heq | hlt
    · simp [heq]
    have h₁ : 2*(B:ℝ)+1 ≤ (multi c).degree v + (G.degree v:ℝ) := by
      exact_mod_cast (show 2*B+1 ≤ (multi c).degree v + G.degree v by
        have := hmin v hlt
        omega)
    rw [sq_sub_sq]
    exact mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (by exact_mod_cast hd v))
  have hs := sum_le_sum (s := univ) (fun v _ => h v)
  rw [← mul_sum, edge_units G c he, sum_sub_distrib] at hs
  linarith only [hs, degree_square_move c x i j hx hij hi hj]

include hx hij hi hj he in
/-- For an actual edge deletion the endpoint part sizes give the exact difference. -/
theorem degree_square_delete (hsub : G ≤ multi c) (u v : Fin n)
    (huv : (multi c).Adj u v) (hmiss : ¬ G.Adj u v) :
    (∑ w, (G.degree w : ℝ)^2) = (∑ w, ((multi (recolor c x j)).degree w : ℝ)^2) +
      (2*((part c (c u):ℝ) + part c (c v))+2-6*p) := by
  have hd := deleted_degrees G c hsub he u v huv hmiss
  have h₁ : G.degree u + 1 = (multi c).degree u := by simpa [huv.ne] using hd u
  have h₂ : G.degree v + 1 = (multi c).degree v := by simpa [huv.ne'] using hd v
  have hv (w : Fin n) (hw : G.degree w + 1 = (multi c).degree w) :
      ((multi c).degree w:ℝ)^2 - (G.degree w:ℝ)^2 = 2*((n:ℝ)-part c (c w))-1 := by
    have hw' : (G.degree w:ℝ)+1 = (multi c).degree w := by exact_mod_cast hw
    have hpart : part c (c w) ≤ n := by
      simpa only [part, card_univ, Fintype.card_fin] using
        card_le_univ (univ.filter (fun a => c a = c w))
    rw [multi_degree, Fintype.card_fin, Nat.cast_sub hpart] at hw' ⊢
    rw [← hw']
    ring
  have hs : (∑ w, ((multi c).degree w:ℝ)^2) - (∑ w, (G.degree w:ℝ)^2) =
      (2*((n:ℝ)-part c (c u))-1) + (2*((n:ℝ)-part c (c v))-1) := by
    rw [← sum_sub_distrib, ← hv u h₁, ← hv v h₂]
    symm
    rw [← sum_pair (f := fun w => ((multi c).degree w:ℝ)^2 - (G.degree w:ℝ)^2) huv.ne]
    apply sum_subset (subset_univ _)
    intro w _ hw
    simp only [mem_insert, mem_singleton, not_or] at hw
    have hw' : G.degree w = (multi c).degree w := by simpa [hw.1,hw.2] using hd w
    rw [hw', sub_self]
  linarith only [hs, degree_square_move c x i j hx hij hi hj]

end RunnerUp
