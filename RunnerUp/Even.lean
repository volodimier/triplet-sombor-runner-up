module

public import Turan.Index
public import Turan.Model
public import Turan.Counts

@[expose] public section

/-!
# The even bipartite competitor

In a complete bipartite graph with parts of sizes q − 1 and q + 1,
the centre of each connected triple has a degree different from the two
leaves. The two possible squared weights give two-sided bounds for the
sum of squared deviations from the weight in the balanced graph.
-/

noncomputable section
namespace RunnerUp
open Finset TSO

variable {q : ℕ} (c : Fin (2 * q) → Fin 2)

/-- The number of connected triples in the unbalanced bipartite graph. -/
theorem even_count (hq : 2 ≤ q) (h0 : part c 0 = q - 1) (h1 : part c 1 = q + 1) :
    m (multi c) = ((q : ℝ)^2 - 1) * ((q : ℝ) - 1) := by
  have h := (counts_multi c).1.trans (multi_caps c).1
  have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [Fintype.card_fin, hu, sum_pair (by decide : (0 : Fin 2) ≠ 1), h0, h1] at h
  unfold termM f at h
  rw [show 2 * q - (q - 1) = q + 1 by omega, show 2 * q - (q + 1) = q - 1 by omega,
    Nat.cast_sub (by omega : 1 ≤ q)] at h
  push_cast at h
  linarith only [h]

/-- Exactly two formulas suffice for the squared weight. -/
theorem even_weight_sq (hq : 2 ≤ q) (h0 : part c 0 = q - 1) (h1 : part c 1 = q + 1)
    {s : Finset (Fin (2 * q))} (hs : s ∈ connectedTriples (multi c)) :
    tripleWeight (multi c) s ^ 2 = 3 * (q : ℝ)^2 - 2 * q + 3 ∨
    tripleWeight (multi c) s ^ 2 = 3 * (q : ℝ)^2 + 2 * q + 3 := by
  obtain ⟨hc, v, x, y, hx, hy, rfl⟩ := (mem_connectedTriples _).mp hs
  have hxy : x ≠ y := by
    rintro rfl
    simp [hx.ne] at hc
  rw [tripleWeight, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    sum_insert (by simp [hx.ne, hy.ne]), sum_pair hxy,
    multi_degree, multi_degree, multi_degree, Fintype.card_fin]
  change c v ≠ c x at hx
  change c v ≠ c y at hy
  have hcol : (c v = 0 ∧ c x = 1 ∧ c y = 1) ∨ (c v = 1 ∧ c x = 0 ∧ c y = 0) := by
    omega
  rcases hcol with ⟨hv, hx', hy'⟩ | ⟨hv, hx', hy'⟩
  · left
    rw [hv, hx', hy', h0, h1, show 2 * q - (q - 1) = q + 1 by omega,
      show 2 * q - (q + 1) = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    ring
  · right
    rw [hv, hx', hy', h0, h1, show 2 * q - (q - 1) = q + 1 by omega,
      show 2 * q - (q + 1) = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    ring

private theorem deviation_bounds {a w : ℝ} (ha : 2 ≤ a) (hw : 0 ≤ w)
    (hs : w^2 = 3*a^2 - 2*a + 3 ∨ w^2 = 3*a^2 + 2*a + 3) :
    (2*a - 3)^2 / (3*(2*a + 1)^2) ≤ (w - Real.sqrt 3 * a)^2 ∧
    (w - Real.sqrt 3 * a)^2 ≤ (2*a + 3)^2 / (3*(2*a - 1)^2) := by
  have h3 : 0 ≤ (3 : ℝ) := by norm_num
  have ha' : 0 < a := by linarith
  have hw₁ : Real.sqrt 3 * (a - 1) ≤ w := by
    apply le_of_sq_le_sq _ hw
    rw [mul_pow, Real.sq_sqrt h3]
    rcases hs with h | h <;> linarith
  have hw₂ : w ≤ Real.sqrt 3 * (a + 1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt h3]
    rcases hs with h | h <;> linarith
  have hpos : 0 < 2 * a - 1 := by linarith
  have hd₁ : 3*(2*a - 1)^2 ≤ (w + Real.sqrt 3 * a)^2 := by
    have hh : Real.sqrt 3 * (2*a - 1) ≤ w + Real.sqrt 3 * a := by linarith
    have h := (sq_le_sq₀ (by positivity) (by positivity)).mpr hh
    rwa [mul_pow, Real.sq_sqrt h3] at h
  have hd₂ : (w + Real.sqrt 3 * a)^2 ≤ 3*(2*a + 1)^2 := by
    have hh : w + Real.sqrt 3 * a ≤ Real.sqrt 3 * (2*a + 1) := by linarith
    have h := (sq_le_sq₀ (by positivity) (by positivity)).mpr hh
    rwa [mul_pow, Real.sq_sqrt h3] at h
  have hprod : (w - Real.sqrt 3 * a)^2 * (w + Real.sqrt 3 * a)^2 =
      (w^2 - 3*a^2)^2 := by
    rw [← mul_pow, mul_comm (w - _), ← sq_sub_sq, mul_pow, Real.sq_sqrt h3]
  have hnum : (2*a - 3)^2 ≤ (w^2 - 3*a^2)^2 ∧ (w^2 - 3*a^2)^2 ≤ (2*a + 3)^2 := by
    rcases hs with h | h <;> rw [h] <;> constructor <;> linarith
  rw [← hprod] at hnum
  exact ⟨(div_le_iff₀ (by positivity)).mpr
      (hnum.1.trans (mul_le_mul_of_nonneg_left hd₂ (sq_nonneg _))),
    (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left hd₁ (sq_nonneg _)).trans hnum.2)⟩

/-- Two-sided bounds on the sum of squared deviations, with degrees
measured in the entire graph and each connected triple counted once. -/
theorem even_variance (hq : 2 ≤ q) (h0 : part c 0 = q - 1) (h1 : part c 1 = q + 1) :
    m (multi c) * (2*(q : ℝ) - 3)^2 / (3*(2*(q : ℝ) + 1)^2) ≤
      (∑ s ∈ connectedTriples (multi c), (tripleWeight (multi c) s - Real.sqrt 3 * (q : ℝ))^2) ∧
    (∑ s ∈ connectedTriples (multi c), (tripleWeight (multi c) s - Real.sqrt 3 * (q : ℝ))^2) ≤
      m (multi c) * (2*(q : ℝ) + 3)^2 / (3*(2*(q : ℝ) - 1)^2) := by
  have a : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have bounds (s) (hs : s ∈ connectedTriples (multi c)) :=
    deviation_bounds a (Real.sqrt_nonneg _) (even_weight_sq c hq h0 h1 hs)
  constructor
  · rw [mul_div_assoc, m, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun s hs => (bounds s hs).1
  · rw [mul_div_assoc, m, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun s hs => (bounds s hs).2

end RunnerUp
