module

public import RunnerUp.Midpoint
public import RunnerUp.Moments

/-!
# Deviation cost of moving one vertex

Use the root mean square degree as the center. For each triple, rationalize
the square root and use the minimum degree to bound the denominator. The
remaining quadratic expression is controlled by sampling without replacement.
No independence assumption on the three vertices is needed.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset

variable {n : ℕ}

private theorem population_bound (z : Fin n → ℝ) (A D : ℝ)
    (hA : ∑ i, z i = n*A)
    (hz : ∀ i, (D-1)^2 ≤ z i ∧ z i ≤ (D+1)^2) :
    ∑ i, (z i - A)^2 ≤ (n:ℝ) * (4*D^2) := by
  let B := D^2+1
  have he : ∑ i, (z i - B)^2 = (∑ i, (z i - A)^2) + (n:ℝ)*(A-B)^2 := by
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
      ← mul_sum, card_univ, Fintype.card_fin, hA]
    ring
  have hu : ∑ i, (z i - B)^2 ≤ (n:ℝ) * (4*D^2) := by
    have hu' (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : (z i - B)^2 ≤ 4*D^2 := by
      unfold B
      linarith only [mul_nonneg (sub_nonneg.mpr (hz i).1) (sub_nonneg.mpr (hz i).2)]
    simpa only [nsmul_eq_mul, card_univ, Fintype.card_fin] using
      sum_le_card_nsmul univ (fun i => (z i - B)^2) (4*D^2) hu'
  linarith only [he, hu, show 0 ≤ (n:ℝ)*(A-B)^2 by positivity]

private theorem root_cost (Y A L : ℝ) (hL : 0 ≤ L)
    (hA : L^2 ≤ A) (hY : 3*L^2 ≤ Y) :
    12*L^2 * (Real.sqrt Y - Real.sqrt 3 * Real.sqrt A)^2 ≤ (Y - 3*A)^2 := by
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hA' := Real.sq_sqrt ((sq_nonneg L).trans hA)
  have hY' := Real.sq_sqrt ((by positivity : 0 ≤ 3*L^2).trans hY)
  have h₁ : Real.sqrt 3 * L ≤ Real.sqrt Y :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow, h3]; exact hY)
  have h₂ : Real.sqrt 3 * L ≤ Real.sqrt 3 * Real.sqrt A :=
    mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hA) (Real.sqrt_nonneg _)
  have h₃ : 2 * (Real.sqrt 3 * L) ≤ Real.sqrt Y + Real.sqrt 3 * Real.sqrt A := by
    rw [two_mul]; exact add_le_add h₁ h₂
  calc
    _ ≤ (Real.sqrt Y + Real.sqrt 3 * Real.sqrt A)^2 *
        (Real.sqrt Y - Real.sqrt 3 * Real.sqrt A)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      convert pow_le_pow_left₀ (by positivity) h₃ 2 using 1
      rw [mul_pow, mul_pow, h3]
      ring
    _ = _ := by
      rw [← mul_pow, ← sq_sub_sq, hY', mul_pow, h3, hA']

private theorem variance_margin (n D : ℝ) (hn : 4 ≤ n) (hD : n ≤ 2*D) :
    (n-2)*(n-3)/2 * (n * (4*D^2)) < 12*(D-1)^2 * (3*(n*(n-1)*(n-2)/6)/2) := by
  let u := n - 4
  let v := 2*D - n
  have hu : 0 ≤ u := sub_nonneg.mpr hn
  have hv : 0 ≤ v := sub_nonneg.mpr hD
  have hn' : 0 < n := by linarith
  have hn'' : 0 < n-2 := by linarith
  apply sub_pos.mp
  calc
    0 < n*(n-2)*(u^3 + 2*u^2*v + 3*u^2 + u*v^2 + 10*u*v + 7*v^2 + 20*v + 4)/4 := by
      positivity
    _ = _ := by unfold u v; ring

/-- If all degrees lie in a two-unit interval centered at least at half
the order, a single transfer's gain in Q more than covers the deviation. -/
theorem variance_bound {D : ℕ} (hn : 4 ≤ n) (hD : n ≤ 2*D)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, D-1 ≤ G.degree v ∧ G.degree v ≤ D+1) :
    ∃ d : ℝ, 0 < d ∧ dev G d < 3*N n/2 := by
  let z (v : Fin n) := (G.degree v : ℝ)^2
  let A := (∑ i, z i) / (n:ℝ)
  let L := (D:ℝ)-1
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hD' : (n:ℝ) ≤ 2*(D:ℝ) := by exact_mod_cast hD
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL : 0 < L := by unfold L; linarith
  have hz (v : Fin n) : L^2 ≤ z v ∧ z v ≤ ((D:ℝ)+1)^2 := by
    have hl : L ≤ (G.degree v : ℝ) := by
      unfold L
      have h : (D:ℝ) ≤ G.degree v + 1 := by exact_mod_cast (show D ≤ G.degree v + 1 from
        by have := (hdeg v).1; omega)
      linarith
    have hu : (G.degree v : ℝ) ≤ (D:ℝ)+1 := by exact_mod_cast (hdeg v).2
    exact ⟨pow_le_pow_left₀ hL.le hl 2, pow_le_pow_left₀ (by positivity) hu 2⟩
  have hA : ∑ i, z i = n*A := (mul_div_cancel₀ _ hn0.ne').symm
  have hA' : L^2 ≤ A := by
    refine le_of_mul_le_mul_left ?_ hn0
    rw [← hA]
    simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using
      (sum_le_sum (s := univ) (fun v _ => (hz v).1))
  refine ⟨Real.sqrt A, Real.sqrt_pos.mpr ((by positivity : 0 < L^2).trans_le hA'), ?_⟩
  have hzero : (∑ i, (z i - A)) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, hA, sub_self]
  have hsub : connectedTriples G ⊆ univ.powersetCard 3 := by
    intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _, ((mem_connectedTriples G).mp hs).1⟩
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ 12*L^2 by positivity)
  calc
    12*L^2 * dev G (Real.sqrt A) ≤
        ∑ t ∈ connectedTriples G, (∑ i ∈ t, (z i - A))^2 := by
      unfold dev
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      have hc := ((mem_connectedTriples G).mp ht).1
      have hy : 3*L^2 ≤ ∑ i ∈ t, z i := by
        simpa only [sum_const, nsmul_eq_mul, hc, Nat.cast_ofNat] using
          (sum_le_sum (s := t) (fun v _ => (hz v).1))
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc, Nat.cast_ofNat]
      exact root_cost _ _ _ hL.le hA' hy
    _ ≤ ∑ t ∈ univ.powersetCard 3, (∑ i ∈ t, (z i - A))^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = ((n:ℝ)-2)*((n:ℝ)-3)/2 * (∑ i, (z i - A)^2) := by
      rw [triple_second (fun i => z i - A), hzero, card_univ, Fintype.card_fin]
      ring
    _ ≤ ((n:ℝ)-2)*((n:ℝ)-3)/2 * (n * (4*(D:ℝ)^2)) := by
      have h₂ : 0 ≤ (n:ℝ)-2 := by linarith
      have h₃ : 0 ≤ (n:ℝ)-3 := by linarith
      exact mul_le_mul_of_nonneg_left (population_bound z A D hA hz) (by positivity)
    _ < _ := variance_margin n D hn' hD'

end RunnerUp
