module

public import RunnerUp.Move
public import RunnerUp.Midpoint

/-!
# Moving a vertex from a smaller to a larger part

The two part sizes are p and p+1. Their presence forces all the degrees
of the original balanced graph into the same unit interval. The move
increases the difference of these two part sizes from one to three.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO Finset

/-- Shift the variables by the minimum feasible part size and the combined
sizes of the two parts. The same polynomial covers singleton sources. -/
private theorem mixed_positive (n p : ℝ) (hp : 1 ≤ p) (hsize : 2*p+1 ≤ n) :
    let d := n-p-1/2
    0 < Sharp.M n p (p+1) + 3*d^2*(2*p-1) - 3/4*Sharp.N n - 4/3*d*n*(n-2) := by
  let u := p-1
  let v := n-(2*p+1)
  have hu : 0 ≤ u := sub_nonneg.mpr hp
  have hv : 0 ≤ v := sub_nonneg.mpr hsize
  calc
    0 < (88*u^3 + 572*u^2*v + 416*u^2 + 542*u*v^2 + 1224*u*v + 762*u +
        61*v^3 + 310*v^2 + 303*v + 144) / 24 := by positivity
    _ = _ := by dsimp [Sharp.M, Sharp.P, Sharp.N, u, v]; ring

/-- A mixed-size transfer has a strictly positive margin even before
adding back the candidate's nonnegative sum of squared deviations. -/
theorem mixed_margin {n r p : ℕ} (hn : 4 ≤ n) (_hr : 2 ≤ r) (_hrn : r ≤ n)
    (b : Fin n → Fin r) (hb : Balanced (part b)) (x : Fin n) (i j : Fin r)
    (hx : b x = i) (hij : i ≠ j) (hi : part b i = p) (hj : part b j = p+1) :
    ∃ d : ℝ, 0 < d ∧ 0 < Q (multi b) - Q (multi (recolor b x j)) +
      3*d^2*(m (multi b) - m (multi (recolor b x j))) -
      dev (multi b) d - 4/3*d*n*((n:ℝ)-2) := by
  have hp : 1 ≤ p := by
    rw [← hi]
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have hsize : 2*p+1 ≤ n := by
    have h := sum_le_sum_of_subset (f := part b) (subset_univ {i, j})
    rw [sum_pair hij, sum_part, Fintype.card_fin, hi, hj] at h
    omega
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hsize' : 2*(p:ℝ)+1 ≤ n := by exact_mod_cast hsize
  let d := (n:ℝ)-p-1/2
  have hd : 1/2 ≤ d := by unfold d; linarith
  have hdeg (v : Fin n) :
      d-1/2 ≤ ((multi b).degree v : ℝ) ∧ ((multi b).degree v : ℝ) ≤ d+1/2 := by
    have hlo := hb j (b v)
    have hhi := hb (b v) i
    have hl : (p:ℝ) ≤ part b (b v) := by
      exact_mod_cast (show p ≤ part b (b v) by omega)
    have hu : (part b (b v) : ℝ) ≤ p + 1 := by
      exact_mod_cast (show part b (b v) ≤ p + 1 by omega)
    rw [multi_degree, Fintype.card_fin, Nat.cast_sub (show part b (b v) ≤ n by omega)]
    unfold d
    constructor <;> linarith
  refine ⟨d, by linarith, ?_⟩
  have hdev := dev_bound (multi b) d (by omega) hd hdeg
  have hpos := mixed_positive n p hp' hsize'
  rw [move_m b x i j hx hij, move_Q b x i j hx hij, hi, hj, Nat.cast_add, Nat.cast_one]
  unfold d at hdev ⊢
  dsimp only at hpos
  linarith only [hpos, hdev]

end RunnerUp
