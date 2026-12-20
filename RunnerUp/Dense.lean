module

public import RunnerUp.Unit
public import RunnerUp.Midpoint
public import Turan.Counts

/-!
# Comparison with a complete multipartite graph of minimum degree n−2

Use the center a = n−3/2. For every integer degree d its charge has the
form d a³ − d²(a−d)²/2. In particular, if d is n−2 or n−1 the deduction is
at most n²/8 per vertex. One edge more than the competitor pays for all
these deductions and the midpoint deviation together.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r : ℕ}

private lemma charge_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) :
    (∑ v, charge n a (G.degree v)) = capQ G + a^2 * capM G := by
  unfold capQ capM
  rw [Fintype.card_fin, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by unfold charge; ring

private lemma dense_margin {n : ℝ} (hn : 4 ≤ n) :
    n * (n^2 / 8) + 3/4 * Sharp.N n < (n-3/2)^3 * 2 := by
  let t := n - 4
  have ht : 0 ≤ t := sub_nonneg.mpr hn
  apply sub_pos.mp
  calc
    0 < (14*t^3 + 99*t^2 + 226*t + 162) / 8 := by positivity
    _ = _ := by unfold Sharp.N t; ring

/-- A missing edge suffices for strict comparison with any complete
multipartite graph all of whose parts have size at most two. -/
theorem dense_compare (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hd : ∀ v, n - 2 ≤ (multi c).degree v)
    (he : G.edgeFinset.card < (multi c).edgeFinset.card) :
    index G < index (multi c) := by
  let a := (n:ℝ) - 3/2
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : 1/2 ≤ a := by unfold a; linarith
  have ha' : 0 < a := by linarith
  have eq (d : ℕ) :
      charge n a d = a^3 * d - (d:ℝ)^2 * (a-d)^2 / 2 := by
    unfold charge f a
    ring
  have hdeg (v : Fin n) : a - 1/2 ≤ ((multi c).degree v : ℝ) ∧
      ((multi c).degree v : ℝ) ≤ a + 1/2 := by
    have hu := (multi c).degree_lt_card_verts v
    rw [Fintype.card_fin] at hu
    have hl : (n:ℝ) ≤ (multi c).degree v + 2 :=
      by exact_mod_cast (show n ≤ (multi c).degree v + 2 by have := hd v; omega)
    have hu' : ((multi c).degree v:ℝ) + 1 ≤ n := by exact_mod_cast hu
    unfold a
    constructor <;> linarith
  have hu (v : Fin n) : charge n a (G.degree v) ≤ a^3 * G.degree v := by
    rw [eq]
    exact sub_le_self _ (by positivity)
  have hl (v : Fin n) :
      a^3 * (multi c).degree v - (n:ℝ)^2/8 ≤ charge n a ((multi c).degree v) := by
    obtain ⟨hl,hu⟩ := hdeg v
    have hs : (a - (multi c).degree v)^2 ≤ 1/4 := by nlinarith
    have ht : ((multi c).degree v:ℝ)^2 ≤ (n:ℝ)^2 := by
      unfold a at hu
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [eq]
    linarith only [mul_le_mul ht hs (sq_nonneg _) (sq_nonneg _)]
  have hlow := sum_le_sum (s := univ) fun v _ => hl v
  have hupp := sum_le_sum (s := univ) fun v _ => hu v
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    charge_sum] at hlow
  rw [charge_sum, ← mul_sum] at hupp
  have he' : (∑ v, (G.degree v:ℝ)) + 2 ≤ ∑ v, ((multi c).degree v:ℝ) := by
    have hh : (∑ v, G.degree v) + 2 ≤ ∑ v, (multi c).degree v := by
      rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges]
      omega
    exact_mod_cast hh
  have hdev := dev_bound (multi c) a (by omega) ha hdeg
  have hmargin : (n:ℝ) * ((n:ℝ)^2/8) + 3/4 * Sharp.N n < a^3 * 2 := dense_margin hn'
  obtain ⟨hm, hq⟩ := counts_le G
  rw [← (counts_multi c).1, ← (counts_multi c).2] at hlow
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(Real.sqrt 3*a) by positivity)
  rw [midpoint_identity G, midpoint_identity (multi c)]
  linarith only [hlow, hupp, hdev, hmargin, dev_nonneg G a, hq,
    mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ a^3),
    mul_le_mul_of_nonneg_left hm (sq_nonneg a)]

end RunnerUp
