module

public import Turan.Index
public import Sharp

/-!
# Midpoint estimates for a graph on n vertices

The center of the comparison can be chosen independently of the graph.
The degree interval below concerns the original graph, even if a triple
induces just a path.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO TripletTuran SimpleGraph Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℝ)

/-- Sum of squared deviations of the connected triple weights about √3 d. -/
def dev : ℝ :=
  ∑ s ∈ connectedTriples G, (tripleWeight G s - Real.sqrt 3 * d)^2

/-- Rewrite the score using the number of triples, their second moment
and a sum of squares. -/
theorem midpoint_identity :
    2 * (Real.sqrt 3 * d) * index G = Q G + 3*d^2*m G - dev G d := by
  rw [index_eq, mul_comm (3 * d^2), show 3*d^2 = (Real.sqrt 3*d)^2 by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
  unfold tso Q m dev
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

theorem dev_nonneg : 0 ≤ dev G d :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem weight_interval {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ v, a ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ b)
    (s : Finset (Fin n)) (hs : s ∈ connectedTriples G) :
    Real.sqrt 3 * a ≤ tripleWeight G s ∧ tripleWeight G s ≤ Real.sqrt 3 * b := by
  have hc := ((mem_connectedTriples G).mp hs).1
  have e (x : ℝ) : (Real.sqrt 3 * x)^2 = ∑ _ ∈ s, x^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sum_const, hc, nsmul_eq_mul]
    norm_num
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [e]
    exact sum_le_sum fun v _ => by gcongr; exact (h v).1
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [e]
    exact sum_le_sum fun v _ => by gcongr; exact (h v).2

private theorem count_bound (hn : 3 ≤ n) : m G ≤ Sharp.N n := by
  have hc : (connectedTriples G).card ≤ n.choose 3 := by
    have hsub : connectedTriples G ⊆ univ.powersetCard 3 := by
      intro s hs
      exact mem_powersetCard.mpr ⟨subset_univ _, ((mem_connectedTriples G).mp hs).1⟩
    exact (card_le_card hsub).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin])
  have he : (n.choose 3 : ℝ) = Sharp.N n := by
    have e := congrArg (fun k : ℕ => (k : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n 3)
    norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at e
    unfold Sharp.N
    linarith
  rw [← he]
  unfold m
  exact_mod_cast hc

/-- For a degree interval of length one, centering at its midpoint costs
at most three quarters per triple. -/
theorem dev_bound (hn : 3 ≤ n) (hd : 1/2 ≤ d)
    (h : ∀ v, d-1/2 ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ d+1/2) :
    dev G d ≤ 3/4 * Sharp.N n := by
  have hw (s : Finset (Fin n)) (hs : s ∈ connectedTriples G) :
      (tripleWeight G s - Real.sqrt 3 * d)^2 ≤ 3/4 := by
    obtain ⟨hlo, hhi⟩ := weight_interval G (sub_nonneg.mpr hd) (by linarith : 0 ≤ d+1/2) h s hs
    have h₁ : 0 ≤ Real.sqrt 3 / 2 - (tripleWeight G s - Real.sqrt 3*d) := by linarith
    have h₂ : 0 ≤ Real.sqrt 3 / 2 + (tripleWeight G s - Real.sqrt 3*d) := by linarith
    nlinarith only [mul_nonneg h₁ h₂, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  calc
    dev G d ≤ m G * (3/4) := by
      simpa only [m, dev, nsmul_eq_mul] using
        sum_le_card_nsmul (connectedTriples G)
          (fun s => (tripleWeight G s - Real.sqrt 3*d)^2) (3/4) hw
    _ ≤ 3/4 * Sharp.N n := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (count_bound G hn) (by norm_num)

/-- A regular graph has no deviation when centered at its degree. -/
theorem dev_regular (hd : 0 ≤ d) (h : ∀ v, (G.degree v : ℝ) = d) : dev G d = 0 := by
  apply sum_eq_zero
  intro s hs
  obtain ⟨hlo, hhi⟩ := weight_interval G hd hd (fun v => ⟨(h v).symm.le, (h v).le⟩) s hs
  rw [le_antisymm hhi hlo, sub_self]
  norm_num

/-- A positive midpoint margin certifies a strict index gap. -/
theorem gap_of_margin {k : ℕ} (H B : SimpleGraph (Fin k))
    [DecidableRel H.Adj] [DecidableRel B.Adj] (s : ℝ) (hs : 0 < s)
    (h : 0 < Q B - Q H + 3*s^2*(m B - m H) - dev B s + dev H s -
      4/3*s*k*((k:ℝ)-2)) :
    2*Real.sqrt 3/9*k*((k:ℝ)-2) < index B - index H := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(Real.sqrt 3*s) by positivity)
  rw [mul_sub (2*(Real.sqrt 3*s)) (index B), midpoint_identity B, midpoint_identity H]
  have e : 2*(Real.sqrt 3*s) * (2*Real.sqrt 3/9*k*((k:ℝ)-2)) =
      4/3*s*k*((k:ℝ)-2) := by
    linear_combination 4/9 * s * (k:ℝ) * ((k:ℝ)-2) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linarith only [e, h]

end RunnerUp
