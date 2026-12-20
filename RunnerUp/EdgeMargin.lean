module

public import Turan.Basic

/-!
# Scalar comparison for deleting an edge

The two endpoint parts have sizes a ≤ b and the repeated size is p.
After clearing the positive denominators, the differences have positive
coefficients in the two slacks for the selected case.
-/

@[expose] public section
noncomputable section
namespace RunnerUp

set_option maxHeartbeats 2000000 in
/-- The extra omitted weight strictly covers the possible gain from
summing over all triples, in each of the three endpoint configurations. -/
theorem edge_margin (n a b p : ℝ)
    (h : (a = p ∧ b = p ∧ 2 ≤ p ∧ 3*p-1 ≤ n) ∨
      (a = p-1 ∧ b = p ∧ 2 ≤ p ∧ 3*p-1 ≤ n) ∨
      (a = p ∧ b = p+1 ∧ 1 ≤ p ∧ 3*p+1 ≤ n)) :
    let lo := n-b-1
    let hi := n-p+1
    let k := 2*(a+b)+2-6*p
    n*(n-2)/18*(n*(hi-lo)/(lo*hi) + k/hi) <
      (a+b-2)*(n-(a+2*b+2)/3) - ((a-1)*(a-2)+(b-1)*(b-2))/6 -
        (p-1)*(n-2*p+1) := by
  dsimp only
  have hlo : 0 < n-b-1 := by rcases h with h | h | h <;> linarith
  have hhi : 0 < n-p+1 := by rcases h with h | h | h <;> linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 18*(n-b-1)*(n-p+1) by positivity)
  rw [show 18*(n-b-1)*(n-p+1) *
      (n*(n-2)/18*(n*((n-p+1)-(n-b-1))/((n-b-1)*(n-p+1)) + (2*(a+b)+2-6*p)/(n-p+1))) =
      n*(n-2)*(n*((n-p+1)-(n-b-1)) + (2*(a+b)+2-6*p)*(n-b-1)) by field_simp]
  apply sub_pos.mp
  rcases h with ⟨rfl, rfl, hp, hn⟩ | ⟨rfl, rfl, hp, hn⟩ | ⟨rfl, rfl, hp, hn⟩
  · obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hn
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
    ring_nf
    positivity
  · obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hn
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
    ring_nf
    positivity
  · obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hn
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
    ring_nf
    positivity

end RunnerUp
