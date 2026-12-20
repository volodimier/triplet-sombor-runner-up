module

public import Turan.Deficit
public import RunnerUp.Last
public import RunnerUp.Midpoint

/-!
# Reduction to the penultimate partition

If the degree majorant is unbalanced, stop immediately before the final
balancing step. Either it was already this partition or there has been a
full transfer's gain in Q. In both cases the number of triples can only grow.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph TripletTuran

variable {n r : ℕ}

theorem penultimate (hn : 4 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hu : ¬ Balanced (part c)) (hdom : ∀ v, G.degree v ≤ (multi c).degree v) :
    ∃ (b : Fin n → Fin r) (x : Fin n) (i j : Fin r),
      Balanced (part b) ∧ b x = i ∧ i ≠ j ∧ part b i ≤ part b j ∧
      m G ≤ m (multi (recolor b x j)) ∧ Q G ≤ Q (multi (recolor b x j)) ∧
      ((∀ v, G.degree v ≤ (multi (recolor b x j)).degree v) ∨
        Q G + 3*N n/2 ≤ Q (multi (recolor b x j))) := by
  obtain ⟨b, x, i, j, hb, hx, hij, hp, hm, hq⟩ := last_step hn hr hrn c hu
  obtain ⟨h₁, h₂⟩ := counts_le G
  obtain ⟨h₃, h₄⟩ := cap_mono G (multi c) hdom
  obtain ⟨h₅, h₆⟩ := counts_multi c
  have hm' : m G ≤ m (multi c) := by linarith only [h₁, h₃, h₅]
  have hq' := h₂.trans (h₄.trans h₆.ge)
  refine ⟨b, x, i, j, hb, hx, hij, hp, hm'.trans hm, ?_⟩
  rcases hq with rfl | hq
  · exact ⟨hq', Or.inl hdom⟩
  · have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
    have hpos : 0 ≤ N n := by
      have h₇ : 0 ≤ (n:ℝ)-1 := by linarith
      have h₈ : 0 ≤ (n:ℝ)-2 := by linarith
      unfold N
      positivity
    exact ⟨by linarith only [hpos, hq, hq'], Or.inr (by linarith only [hq, hq'])⟩

/-- A positive margin for the penultimate partition works also for graphs
with smaller moments. -/
theorem lift_margin (G B C : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel B.Adj] [DecidableRel C.Adj]
    (hm : m G ≤ m C) (hq : Q G ≤ Q C)
    (h : ∃ d : ℝ, 0 < d ∧ 0 < Q B - Q C + 3*d^2*(m B - m C) -
      dev B d - 4/3*d*n*((n:ℝ)-2)) :
    2 * Real.sqrt 3 / 9 * n * ((n:ℝ)-2) < index B - index G := by
  obtain ⟨d, hd, he⟩ := h
  apply gap_of_margin G B d hd
  linarith only [he, hq, dev_nonneg G d, mul_le_mul_of_nonneg_left hm (sq_nonneg d)]

/-- A whole transfer pays for the smaller deviation term needed in the
even two-colour case. -/
theorem residual_le_transfer (q : ℕ) (hq : 2 ≤ q) :
    ((q:ℝ)^2-1)*(q-1)*(2*(q:ℝ)-3)^2 / (3*(2*(q:ℝ)+1)^2) ≤ 3*N (2*q)/2 := by
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp : 0 ≤ ((q:ℝ)^2-1)*(q-1) := mul_nonneg (by nlinarith) (by linarith)
  calc
    _ ≤ ((q:ℝ)^2-1)*(q-1)/3 := by
      apply (div_le_iff₀ (by positivity : 0 < 3*(2*(q:ℝ)+1)^2)).mpr
      have h : (2*(q:ℝ)-3)^2 ≤ (2*(q:ℝ)+1)^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left h hp]
    _ ≤ _ := by
      unfold N
      push_cast
      have h₁ : 0 ≤ (q:ℝ)-1 := by linarith
      have h₂ : 0 ≤ 5*(q:ℝ)^2 - 3*q + 1 := by nlinarith
      linarith only [mul_nonneg h₁ h₂]

end RunnerUp
