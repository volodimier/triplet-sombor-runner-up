module

public import RunnerUp.Penultimate

/-!
# Strict comparison and lost degree units

The center need only control the deviation on the proposed second graph.
The degree estimate below also applies to an unbalanced bipartition,
whose smaller class can be strictly below half of the order.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r : ℕ}

theorem strict_compare (G C : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel C.Adj] (d : ℝ) (hd : 0 < d) (hm : m G ≤ m C)
    (hq : dev C d < Q C - Q G) : index G < index C := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(Real.sqrt 3*d) by positivity)
  rw [midpoint_identity G, midpoint_identity C]
  linarith only [hq, dev_nonneg G d, mul_le_mul_of_nonneg_left hm (sq_nonneg d)]

theorem dominated_moments (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hd : ∀ v, G.degree v ≤ (multi c).degree v) :
    m G ≤ m (multi c) ∧ Q G ≤ Q (multi c) := by
  obtain ⟨hm,hq⟩ := counts_le G
  obtain ⟨hm',hq'⟩ := cap_mono G (multi c) hd
  obtain ⟨hm'',hq''⟩ := counts_multi c
  exact ⟨by linarith only [hm,hm',hm''], hq.trans (hq'.trans hq''.ge)⟩

theorem rigid_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hd : ∀ v, G.degree v ≤ (multi c).degree v)
    (hrig : (∀ v, G.degree v = (multi c).degree v) → G = multi c)
    (hne : G ≠ multi c) : G.edgeFinset.card < (multi c).edgeFinset.card := by
  obtain ⟨v,hv⟩ := not_forall.mp (mt hrig hne)
  have he := sum_lt_sum (s := univ) (fun w _ => hd w)
    ⟨v, mem_univ _, lt_of_le_of_ne (hd v) hv⟩
  rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges] at he
  omega

private theorem inc_f {a b : ℕ} (h : a ≤ b) (hb : b < n) : f n a ≤ f n b := by
  rcases h.eq_or_lt with rfl | ha
  · exact le_rfl
  have ha' : (a:ℝ)+1 ≤ b := by exact_mod_cast ha
  have hb' : (b:ℝ)+1 ≤ n := by exact_mod_cast hb
  have h₁ : 0 ≤ (b:ℝ)-a := by linarith
  have h₂ : 0 ≤ 2*(n:ℝ)-3-b-a := by linarith
  unfold f
  linarith only [mul_nonneg h₁ h₂]

/-- At least two degree units are lost. Each costs at least a f(a)
if every comparison degree is at least a. -/
theorem degree_units (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hd : ∀ v, G.degree v ≤ (multi c).degree v)
    (he : G.edgeFinset.card < (multi c).edgeFinset.card)
    (a : ℕ) (ha : a < n) (hmin : ∀ v, a ≤ (multi c).degree v) :
    2 * a * f n a ≤ Q (multi c) - Q G := by
  have hh : (∑ v, G.degree v) + 2 ≤ ∑ v, (multi c).degree v := by
    rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges]
    omega
  have hs : 2 ≤ ∑ v, (((multi c).degree v:ℝ) - G.degree v) := by
    rw [sum_sub_distrib, le_sub_iff_add_le, add_comm]
    exact_mod_cast hh
  have hf : 0 ≤ f n a := by simpa [f] using inc_f (Nat.zero_le a) ha
  have hrate (v : Fin n) :
      a * f n a * (((multi c).degree v:ℝ) - G.degree v) ≤
        f n ((multi c).degree v) * ((multi c).degree v:ℝ)^2 -
        f n (G.degree v) * (G.degree v:ℝ)^2 := by
    let D := (multi c).degree v
    have hb : D < n := by simpa [D] using (multi c).degree_lt_card_verts v
    have hp : (a:ℝ) ≤ D := by exact_mod_cast hmin v
    have hm : 0 ≤ (D:ℝ)-G.degree v := sub_nonneg.mpr (by exact_mod_cast hd v)
    have h₁ : (a:ℝ)*f n a ≤ ((D:ℝ)+G.degree v)*f n D :=
      mul_le_mul (hp.trans (le_add_of_nonneg_right (by positivity)))
        (inc_f (hmin v) hb) hf (by positivity)
    dsimp [D] at h₁ hm
    linarith only [mul_le_mul_of_nonneg_right h₁ hm,
      mul_le_mul_of_nonneg_right (inc_f (hd v) hb) (sq_nonneg (G.degree v:ℝ))]
  have hl := sum_le_sum (s := univ) fun v _ => hrate v
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib] at hl
  rw [sum_sub_distrib] at hs
  have hu := (counts_le G).2
  rw [(counts_multi c).2]
  unfold capQ at hu ⊢
  rw [Fintype.card_fin] at hu ⊢
  linarith only [hu, hl, mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg a) hf)]

end RunnerUp
