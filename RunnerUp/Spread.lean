module

public import RunnerUp.AllScore
public import RunnerUp.Moments

/-!
# Comparing graphs with the same number of edges

For each triple, the root mean square of its degrees minus their mean,
times the sum of those two quantities, is the within-triple variance.
The mean terms cancel upon comparing two graphs with equal edge counts.
Bounding the remaining difference only requires their degree ranges and
the difference of the sums of squared degrees.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset

variable {n : ℕ}

/-- The sum, over all triples, of their within-triple degree variances. -/
def spread (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ((n:ℝ)-2) * (n * (∑ v, (G.degree v : ℝ)^2) - (2*(G.edgeFinset.card:ℝ))^2) / 9

private def meanDegree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Finset (Fin n)) : ℝ :=
  (∑ v ∈ s, (G.degree v : ℝ)) / 3

private def excess (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Finset (Fin n)) : ℝ :=
  tripleWeight G s / Real.sqrt 3 - meanDegree G s

private def localVar (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Finset (Fin n)) : ℝ :=
  (∑ v ∈ s, (G.degree v : ℝ)^2) / 3 - (∑ v ∈ s, (G.degree v : ℝ))^2 / 9

private theorem degrees_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card:ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem sum_excess (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ s ∈ univ.powersetCard 3, excess G s =
    allScore G / Real.sqrt 3 - ((n:ℝ)-1)*((n:ℝ)-2)*(G.edgeFinset.card:ℝ)/3 := by
  unfold excess meanDegree allScore
  simp only [div_eq_mul_inv, sum_sub_distrib, ← sum_mul,
    triple_first (fun v => (G.degree v : ℝ)), card_univ, Fintype.card_fin, degrees_sum]
  ring

private theorem sum_localVar (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ s ∈ univ.powersetCard 3, localVar G s = spread G := by
  unfold localVar spread
  simp only [div_eq_mul_inv, sum_sub_distrib, ← sum_mul,
    triple_first (fun v => (G.degree v : ℝ)^2), triple_second (fun v => (G.degree v : ℝ)),
    card_univ, Fintype.card_fin, degrees_sum]
  ring

private theorem local_bounds (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Finset (Fin n)) (hs : s.card = 3) (lo hi : ℝ)
    (hl : ∀ v, lo ≤ (G.degree v : ℝ)) (hu : ∀ v, (G.degree v : ℝ) ≤ hi) :
    2*lo * excess G s ≤ localVar G s ∧ localVar G s ≤ 2*hi * excess G s := by
  let R := tripleWeight G s / Real.sqrt 3
  let A := meanDegree G s
  have hR : R^2 = (∑ v ∈ s, (G.degree v : ℝ)^2) / 3 := by
    unfold R tripleWeight
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  have he : localVar G s = (R + A) * (R - A) := by
    rw [← sq_sub_sq, hR]
    unfold localVar A meanDegree
    ring
  have hlo : lo ≤ A := by
    have h := sum_le_sum (s := s) (fun v _ => hl v)
    rw [sum_const, nsmul_eq_mul, hs, Nat.cast_ofNat] at h
    unfold A meanDegree
    linarith only [h]
  have hA : A ≤ R := by
    apply le_of_sq_le_sq _ (by unfold R tripleWeight; positivity)
    have h : 0 ≤ ∑ v ∈ s, ((G.degree v:ℝ) - A)^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const,
      nsmul_eq_mul, hs, Nat.cast_ofNat] at h
    rw [hR]
    unfold A meanDegree at h ⊢
    linarith only [h]
  have hhi : R ≤ hi := by
    obtain ⟨x, _⟩ := card_pos.mp (show 0 < #s by omega)
    apply le_of_sq_le_sq _ ((Nat.cast_nonneg _).trans (hu x))
    rw [hR]
    have h := sum_le_sum (s := s) (fun v _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hu v) 2)
    rw [sum_const, nsmul_eq_mul, hs, Nat.cast_ofNat] at h
    linarith only [h]
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hlo, hA]) (sub_nonneg.mpr hA),
    mul_le_mul_of_nonneg_right (by linarith only [hA, hhi]) (sub_nonneg.mpr hA)⟩

/-- The arithmetic-mean contribution cancels when the edge counts agree. -/
theorem spread_compare (G C : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (he : G.edgeFinset.card = C.edgeFinset.card) (lo hi : ℝ) (hl : 0 < lo) (hh : 0 < hi)
    (hg : ∀ v, lo ≤ (G.degree v : ℝ)) (hc : ∀ v, (C.degree v : ℝ) ≤ hi) :
    (allScore G - allScore C) / Real.sqrt 3 ≤ spread G / (2*lo) - spread C / (2*hi) := by
  have hn (v : Fin n) : (G.degree v : ℝ) ≤ n := by
    exact_mod_cast (show G.degree v ≤ n by simpa using (G.degree_lt_card_verts v).le)
  have hg' := sum_le_sum (s := (univ : Finset (Fin n)).powersetCard 3)
    (fun s hs => (local_bounds G s (mem_powersetCard.mp hs).2 lo n hg hn).1)
  have hc' := sum_le_sum (s := (univ : Finset (Fin n)).powersetCard 3)
    (fun s hs => (local_bounds C s (mem_powersetCard.mp hs).2 0 hi (fun _ => by positivity) hc).2)
  rw [← mul_sum, sum_excess, sum_localVar, he, mul_comm, ← le_div_iff₀ (by positivity)] at hg'
  rw [← mul_sum, sum_excess, sum_localVar, mul_comm, ← div_le_iff₀ (by positivity)] at hc'
  rw [sub_div]
  linarith only [hg', hc']

private theorem spread_upper (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lo : ℝ) (hg : ∀ v, lo ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ lo + 2) :
    spread G ≤ (n:ℝ)^2 * ((n:ℝ)-2) / 9 := by
  let a := lo + 1
  have hb (v : Fin n) : ((G.degree v:ℝ) - a)^2 ≤ 1 := by
    unfold a
    nlinarith only [(hg v).1, (hg v).2, mul_nonneg (sub_nonneg.mpr (hg v).1)
      (sub_nonneg.mpr (hg v).2)]
  have he := sum_le_sum (s := univ) (fun v _ => hb v)
  simp only [sub_sq, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, degrees_sum, mul_one] at he
  have hu : (n:ℝ) * (∑ v, (G.degree v : ℝ)^2) - (2*(G.edgeFinset.card:ℝ))^2 ≤ (n:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      sq_nonneg (2*(G.edgeFinset.card:ℝ) - n*a)]
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold spread
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)-2 by linarith)]

/-- A two-unit interval bounds the degree variance of G by one. In this
case only a one-sided estimate on the change of squared degrees is needed. -/
theorem spread_bound (hn : 3 ≤ n)
    (G C : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (he : G.edgeFinset.card = C.edgeFinset.card) (lo hi k : ℝ) (hl : 0 < lo) (hh : lo ≤ hi)
    (hg : ∀ v, lo ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ lo + 2)
    (hc : ∀ v, (C.degree v : ℝ) ≤ hi)
    (hk : (∑ v, (G.degree v : ℝ)^2) ≤ (∑ v, (C.degree v : ℝ)^2) + k) :
    (allScore G-allScore C)/Real.sqrt 3 ≤
      (n:ℝ)*((n:ℝ)-2)/18*((n:ℝ)*(hi-lo)/(lo*hi) + k/hi) := by
  have hh' : 0 < hi := hl.trans_le hh
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : spread G - spread C ≤ (n:ℝ)*((n:ℝ)-2)*k/9 := by
    unfold spread
    rw [he]
    have hn'' : 0 ≤ (n:ℝ) * ((n:ℝ)-2) := mul_nonneg (by positivity) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hk hn'']
  calc
    _ ≤ _ := spread_compare G C he lo hi hl hh' (fun v => (hg v).1) hc
    _ = spread G * ((hi-lo)/(2*lo*hi)) + (spread G - spread C)/(2*hi) := by field_simp; ring
    _ ≤ (n:ℝ)^2*((n:ℝ)-2)/9 * ((hi-lo)/(2*lo*hi)) +
        ((n:ℝ)*((n:ℝ)-2)*k/9)/(2*hi) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (spread_upper hn G lo hg)
        (div_nonneg (sub_nonneg.mpr hh) (by positivity))) (div_le_div_of_nonneg_right hd (by positivity))
    _ = _ := by field_simp; ring

end RunnerUp
