module

public import RunnerUp.Midpoint
public import Turan.Model
public import Turan.Counts

/-!
# Comparing with a complete bipartite graph

The weights of connected triples in a complete bipartite graph take at
most two values. When the part sizes differ by at most three, the square
of the distance of each weight from their midpoint is at most 3/4.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open Finset TSO

variable {n : ℕ} (c : Fin n → Fin 2) (i j : Fin 2) (hij : i ≠ j)

include hij

private theorem bip_color_pair : (univ : Finset (Fin 2)) = {i,j} := by
  ext k
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  omega

theorem bip_parts : part c i + part c j = n := by
  have h := sum_part c
  rw [bip_color_pair i j hij, sum_pair hij, Fintype.card_fin] at h
  exact h

/-- Choose a cross edge and a third vertex. Each path is counted twice. -/
theorem bip_m : m (multi c) = ((n:ℝ)-2)*part c i*part c j/2 := by
  have h := (counts_multi c).1.trans (multi_caps c).1
  rw [Fintype.card_fin, bip_color_pair i j hij, sum_pair hij] at h
  unfold termM f at h
  have hs := bip_parts c i j hij
  rw [show n - part c i = part c j by omega,
      show n - part c j = part c i by omega] at h
  have hr : (n : ℝ) = part c i + (part c j : ℝ) := by exact_mod_cast hs.symm
  rw [hr] at h ⊢
  linarith only [h]

private theorem bip_weight_sq {s : Finset (Fin n)} (hs : s ∈ connectedTriples (multi c)) :
    tripleWeight (multi c) s ^ 2 = 2*(part c i : ℝ)^2 + (part c j : ℝ)^2 ∨
    tripleWeight (multi c) s ^ 2 = (part c i : ℝ)^2 + 2*(part c j : ℝ)^2 := by
  have h := bip_parts c i j hij
  obtain ⟨hc, v, x, y, hx, hy, rfl⟩ := (mem_connectedTriples _).mp hs
  have hxy : x ≠ y := by
    rintro rfl
    simp [hx.ne] at hc
  rw [tripleWeight, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    sum_insert (by simp [hx.ne, hy.ne]), sum_pair hxy,
    multi_degree, multi_degree, multi_degree, Fintype.card_fin]
  change c v ≠ c x at hx
  change c v ≠ c y at hy
  have hcol : (c v = i ∧ c x = j ∧ c y = j) ∨ (c v = j ∧ c x = i ∧ c y = i) := by
    omega
  rcases hcol with ⟨hv, hx', hy'⟩ | ⟨hv, hx', hy'⟩
  · left
    rw [hv, hx', hy', show n - part c i = part c j by omega,
      show n - part c j = part c i by omega]
    ring
  · right
    rw [hv, hx', hy', show n - part c i = part c j by omega,
      show n - part c j = part c i by omega]
    ring

omit hij in
private theorem bip_spread {a b u v : ℝ} (hab : a ≤ b) (hba : b ≤ a+3)
    (hu : 0 < u) (hv : 0 < v) (hu' : u^2 = 2*a^2+b^2) (hv' : v^2 = a^2+2*b^2) :
    (u-v)^2 ≤ 3 := by
  have hprod : 3*a*b ≤ u*v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow u v, hu', hv']
    linarith only [sq_nonneg (a^2-b^2)]
  have hsum : 3*(a+b)^2 ≤ (u+v)^2 := by linarith only [hu', hv', hprod]
  have hdiff : (a-b)^2 ≤ 9 := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < (u+v)^2 by positivity)
  calc
    (u-v)^2*(u+v)^2 = (a-b)^2*(a+b)^2 := by
      rw [← mul_pow, ← mul_pow, mul_comm (u-v), mul_comm (a-b), ← sq_sub_sq, ← sq_sub_sq,
        hu', hv']
      ring
    _ ≤ 9*(a+b)^2 := mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
    _ ≤ _ := by linarith only [hsum]

/-- The midpoint of the two weights gives a positive center with a small
deviation cost when the part sizes differ by at most three. -/
theorem bip_dev (ha : 1 ≤ part c i) (hab : part c i ≤ part c j)
    (hba : part c j ≤ part c i + 3) :
    ∃ d : ℝ, 0 < d ∧ dev (multi c) d ≤ 3*m (multi c)/4 := by
  let a : ℝ := part c i
  let b : ℝ := part c j
  have ha' : 0 < a := by unfold a; exact_mod_cast (show 0 < part c i from ha)
  have hab' : a ≤ b := by unfold a b; exact_mod_cast hab
  have hba' : b ≤ a + 3 := by unfold a b; exact_mod_cast hba
  let u := Real.sqrt (2*a^2+b^2)
  let v := Real.sqrt (a^2+2*b^2)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hu' : u^2 = 2*a^2+b^2 := Real.sq_sqrt (by positivity)
  have hv' : v^2 = a^2+2*b^2 := Real.sq_sqrt (by positivity)
  have hdist := bip_spread hab' hba' hu hv hu' hv'
  let d := ((u+v)/2) / Real.sqrt 3
  have hd : Real.sqrt 3*d = (u+v)/2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨d, by unfold d; positivity, ?_⟩
  have hw (s) (hs : s ∈ connectedTriples (multi c)) :
      (tripleWeight (multi c) s - Real.sqrt 3*d)^2 ≤ 3/4 := by
    have hpos : 0 ≤ tripleWeight (multi c) s := Real.sqrt_nonneg _
    rw [hd]
    rcases bip_weight_sq c i j hij hs with h | h
    · have he := (sq_eq_sq₀ hpos hu.le).mp (h.trans hu'.symm)
      rw [he]
      linarith only [hdist]
    · have he := (sq_eq_sq₀ hpos hv.le).mp (h.trans hv'.symm)
      rw [he]
      linarith only [hdist]
  rw [mul_comm 3, mul_div_assoc, m, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum hw

end RunnerUp
