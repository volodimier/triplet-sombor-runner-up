module

public import RunnerUp.Midpoint
public import RunnerUp.Even
public import Turan.Deficit

/-!
# Residual bound under domination by an even bipartite competitor

If any degree falls short, the loss in the second moment suffices.
Otherwise every degree is q − 1 or q + 1. This gives a uniform lower
bound on the deviation of each triple, regardless of adjacency.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open Finset TSO SimpleGraph

theorem even_count_pair {q : ℕ} (hq : 2 ≤ q) (c : Fin (2*q) → Fin 2)
    (i j : Fin 2) (hij : i ≠ j) (h0 : part c i = q - 1) (h1 : part c j = q + 1) :
    m (multi c) = ((q : ℝ)^2 - 1) * ((q : ℝ) - 1) := by
  have h := (counts_multi c).1.trans (multi_caps c).1
  have hu : (univ : Finset (Fin 2)) = {i, j} := by
    ext x
    simp
    omega
  rw [Fintype.card_fin, hu, sum_pair hij, h0, h1] at h
  unfold termM f at h
  rw [show 2 * q - (q - 1) = q + 1 by omega, show 2 * q - (q + 1) = q - 1 by omega,
    Nat.cast_sub (by omega : 1 ≤ q)] at h
  push_cast at h
  linarith only [h]

private theorem residual_point {a b d e w : ℝ} (ha : 2 ≤ a) (hw : 0 ≤ w)
    (hw2 : w^2 = b^2 + (d^2 + e^2)) (hb : b = a-1 ∨ b = a+1)
    (hd : d = a-1 ∨ d = a+1) (he : e = a-1 ∨ e = a+1) :
    (2*a - 3)^2 / (3*(2*a + 1)^2) ≤ (w - Real.sqrt 3 * a)^2 := by
  have hs : w^2 = 3*a^2 - 6*a + 3 ∨ w^2 = 3*a^2 - 2*a + 3 ∨
      w^2 = 3*a^2 + 2*a + 3 ∨ w^2 = 3*a^2 + 6*a + 3 := by
    rw [hw2]
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
      rcases he with rfl | rfl <;> ring_nf <;> simp
  have h3 : 0 ≤ (3 : ℝ) := by norm_num
  have ha' : 0 < a := by linarith
  have hw₂ : w ≤ Real.sqrt 3 * (a + 1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt h3]
    rcases hs with h | h | h | h <;> linarith
  have hd₂ : (w + Real.sqrt 3 * a)^2 ≤ 3*(2*a + 1)^2 := by
    have hh : w + Real.sqrt 3 * a ≤ Real.sqrt 3 * (2*a + 1) := by linarith
    have h := (sq_le_sq₀ (by positivity) (by positivity)).mpr hh
    rwa [mul_pow, Real.sq_sqrt h3] at h
  have hprod : (w - Real.sqrt 3 * a)^2 * (w + Real.sqrt 3 * a)^2 =
      (w^2 - 3*a^2)^2 := by
    rw [← mul_pow, mul_comm (w - _), ← sq_sub_sq, mul_pow, Real.sq_sqrt h3]
  have hnum : (2*a - 3)^2 ≤ (w^2 - 3*a^2)^2 := by
    rcases hs with h | h | h | h <;> rw [h] <;> linarith [sq_nonneg (a-1)]
  rw [← hprod] at hnum
  exact (div_le_iff₀ (by positivity)).mpr
    (hnum.trans (mul_le_mul_of_nonneg_left hd₂ (sq_nonneg _)))

private theorem residual_dev {q : ℕ} (hq : 2 ≤ q) (G : SimpleGraph (Fin (2*q)))
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = q - 1 ∨ G.degree v = q + 1) :
    m G * ((2*(q : ℝ)-3)^2 / (3*(2*(q : ℝ)+1)^2)) ≤ dev G q := by
  have h (v) : (G.degree v : ℝ) = q-1 ∨ (G.degree v : ℝ) = q+1 := by
    rcases hdeg v with h | h
    · left
      rw [h, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    · right
      rw [h, Nat.cast_add, Nat.cast_one]
  rw [m, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro s hs
  obtain ⟨hc, v, x, y, hx, hy, rfl⟩ := (mem_connectedTriples _).mp hs
  have hxy : x ≠ y := by
    rintro rfl
    simp [hx.ne] at hc
  refine residual_point (by exact_mod_cast hq) (Real.sqrt_nonneg _) ?_ (h v) (h x) (h y)
  rw [tripleWeight, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    sum_insert (by simp [hx.ne, hy.ne]), sum_pair hxy]

private theorem residual_f {n d D : ℕ} (hle : d ≤ D) (hD : D < n) :
    f n d ≤ f n D := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  have ha : (d : ℝ) + 1 ≤ D := by exact_mod_cast hlt
  have hb : (D : ℝ) + 1 ≤ n := by exact_mod_cast hD
  have hc : 0 ≤ (D : ℝ) - d := by linarith
  have he : 0 ≤ 2 * (n : ℝ) - 3 - D - d := by linarith
  unfold f
  linarith only [mul_nonneg hc he]

private theorem residual_loss {q d D : ℕ} (hq : 2 ≤ q) (hle : d ≤ D)
    (hmin : q-1 ≤ D) (hmax : D < 2*q) :
    ((q : ℝ)^2-1)*(q-1)/3 * ((D : ℝ)-d) ≤
      f (2*q) D * (D : ℝ)^2 - f (2*q) d * (d : ℝ)^2 := by
  have hD : 0 ≤ f (2*q) D := by simpa [f] using residual_f (Nat.zero_le D) hmax
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hrate : ((q : ℝ)^2-1)*(q-1)/3 ≤ f (2*q) D * D := by
    calc
      _ ≤ f (2*q) (q-1) * ((q-1 : ℕ) : ℝ) := by
        unfold f
        rw [Nat.cast_sub (by omega : 1 ≤ q)]
        push_cast
        have h : 0 ≤ ((q : ℝ)-1)^2 * (7*(q : ℝ)-8) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        linarith only [h]
      _ ≤ _ := mul_le_mul (residual_f hmin hmax) (by exact_mod_cast hmin) (by positivity) hD
  have h : 0 ≤ (D : ℝ) - d := sub_nonneg.mpr (by exact_mod_cast hle)
  linarith only [mul_le_mul_of_nonneg_right (residual_f hle hmax) (sq_nonneg (d : ℝ)),
    mul_le_mul_of_nonneg_right hrate h,
    mul_nonneg (mul_nonneg hD (Nat.cast_nonneg (α := ℝ) d)) h]

private theorem residual_cap {q : ℕ} (hq : 2 ≤ q) (G H : SimpleGraph (Fin (2*q)))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hdom : ∀ v, G.degree v ≤ H.degree v)
    (hmin : ∀ v, q-1 ≤ H.degree v) (x : Fin (2*q)) (hx : G.degree x < H.degree x) :
    ((q : ℝ)^2-1)*(q-1)/3 ≤ capQ H - capQ G := by
  have ha : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hnn : 0 ≤ ((q : ℝ)^2-1)*(q-1)/3 :=
    div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by norm_num)
  have he : 1 ≤ ∑ v, ((H.degree v : ℝ)-G.degree v) := by
    have hh : (G.degree x : ℝ) + 1 ≤ H.degree x := by exact_mod_cast hx
    refine le_trans (b := (H.degree x : ℝ) - G.degree x) (by linarith) ?_
    exact single_le_sum (f := fun v => (H.degree v : ℝ) - G.degree v)
      (fun v _ => sub_nonneg.mpr (by exact_mod_cast hdom v)) (mem_univ x)
  have h := mul_le_mul_of_nonneg_left he hnn
  rw [mul_one, mul_sum] at h
  unfold capQ
  rw [← sum_sub_distrib, Fintype.card_fin]
  refine h.trans (sum_le_sum fun v _ => residual_loss hq (hdom v) (hmin v) ?_)
  simpa only [Fintype.card_fin] using H.degree_lt_card_verts v

/-- Under pointwise domination by the almost balanced bipartite graph,
the sum of the moment loss, the count loss and the remaining squared
deviations retains the full lower bound needed for the sharp gap. -/
theorem even_residual {q : ℕ} (hq : 2 ≤ q) (c : Fin (2*q) → Fin 2)
    (i j : Fin 2) (hij : i ≠ j) (h0 : part c i = q - 1) (h1 : part c j = q + 1)
    (G : SimpleGraph (Fin (2*q))) [DecidableRel G.Adj]
    (hdom : ∀ v, G.degree v ≤ (multi c).degree v) :
    ((q : ℝ)^2-1)*(q-1)*(2*(q : ℝ)-3)^2 / (3*(2*(q : ℝ)+1)^2) ≤
      Q (multi c) - Q G + 3*(q : ℝ)^2*(m (multi c) - m G) + dev G q := by
  have ha : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hdeg (v) : (multi c).degree v = q - 1 ∨ (multi c).degree v = q + 1 := by
    rw [multi_degree, Fintype.card_fin]
    rcases (show c v = i ∨ c v = j by omega) with hv | hv
    · rw [hv, h0]
      omega
    · rw [hv, h1]
      omega
  have hm : 0 ≤ m (multi c) - m G := by
    linarith only [(counts_le G).1, (counts_multi c).1, (cap_mono G (multi c) hdom).1]
  have hw : (2*(q : ℝ)-3)^2 / (3*(2*(q : ℝ)+1)^2) ≤ 1/3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  rw [mul_div_assoc, ← even_count_pair hq c i j hij h0 h1]
  by_cases he : ∀ v, G.degree v = (multi c).degree v
  · have hmom : Q G ≤ Q (multi c) :=
      (counts_le G).2.trans ((cap_mono G (multi c) hdom).2.trans (counts_multi c).2.ge)
    have hd := residual_dev hq G (fun v => by rw [he]; exact hdeg v)
    have hw' := hw.trans (show 1/3 ≤ 3*(q : ℝ)^2 by nlinarith)
    linarith only [hmom, hd, mul_le_mul_of_nonneg_right hw' hm]
  · obtain ⟨x, hx⟩ := not_forall.mp he
    have hl := residual_cap hq G (multi c) hdom (fun v => by
      rcases hdeg v with h | h <;> omega) x (lt_of_le_of_ne (hdom x) hx)
    rw [← even_count_pair hq c i j hij h0 h1, ← (counts_multi c).2] at hl
    have hpos : 0 ≤ m (multi c) := by unfold m; positivity
    linarith only [hl, (counts_le G).2, mul_le_mul_of_nonneg_left hw hpos,
      mul_nonneg (show 0 ≤ 3*(q : ℝ)^2 by positivity) hm, dev_nonneg G q]

end RunnerUp
