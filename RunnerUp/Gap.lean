module

public import RunnerUp.BalancedLoss
public import RunnerUp.Canonical
public import RunnerUp.EvenResidual
public import RunnerUp.Penultimate
public import RunnerUp.Repeated
public import RunnerUp.Mixed
public import Turan.Domination

/-!
# The strict gap from order four

This proof bypasses the proposed runner-up classification. The majorant
may be balanced, one transfer away from balance, or farther away.
Only the even bipartite case needs a lower bound on the competitor's
squared deviations in the midpoint identity.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r : ℕ}

private theorem even_step {q : ℕ} (he : n = 2*q) (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → Fin 2) (x : Fin n) (i j : Fin 2)
    (hx : b x = i) (hij : i ≠ j) (hi : part b i = q) (hj : part b j = q)
    (hm : m G ≤ m (multi (recolor b x j)))
    (hcase : (∀ v, G.degree v ≤ (multi (recolor b x j)).degree v) ∨
      Q G + 3*N n/2 ≤ Q (multi (recolor b x j))) :
    2 * Real.sqrt 3 / 9 * n * ((n:ℝ)-2) < index (multi b) - index G := by
  subst n
  have hq : 2 ≤ q := by omega
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  let c := recolor b x j
  have hd : dev (multi b) q = 0 := by
    apply dev_regular _ _ (by positivity)
    intro v
    have hv : part b (b v) = q := by
      rcases (show b v = i ∨ b v = j by omega) with hv | hv
      · rwa [hv]
      · rwa [hv]
    rw [multi_degree, Fintype.card_fin, hv, show 2*q-q = q by omega]
  have hres :
      ((q:ℝ)^2-1)*(q-1)*(2*(q:ℝ)-3)^2 / (3*(2*(q:ℝ)+1)^2) ≤
        Q (multi c) - Q G + 3*(q:ℝ)^2*(m (multi c) - m G) + dev G q := by
    rcases hcase with hdom | hfar
    · obtain ⟨hl, hu, _⟩ := recolor_parts b x i j hx hij
      rw [hi] at hl
      rw [hj] at hu
      exact even_residual hq c i j hij hl hu G hdom
    · apply (residual_le_transfer q hq).trans
      have hpos := mul_nonneg (sq_nonneg (q:ℝ)) (sub_nonneg.mpr hm)
      unfold c
      linarith only [hfar, hpos, dev_nonneg G q]
  have eQ : Q (multi b) - Q (multi c) = Sharp.M (2*(q:ℝ)) q q := by
    unfold c
    rw [move_Q b x i j hx hij, hi, hj]
    push_cast
    rfl
  have em : m (multi b) - m (multi c) = (q:ℝ)-1 := by
    unfold c
    rw [move_m b x i j hx hij, hi, hj]
    ring
  apply gap_of_margin G (multi b) q (by linarith only [hq'])
  rw [hd]
  push_cast
  linarith only [Sharp.bipartite_even q hq', hres, eQ,
    congrArg (fun z => 3*(q:ℝ)^2*z) em]

/-- Every graph dominated by an unbalanced complete multipartite graph
satisfies the strict bound. This needs no hypothesis on its own cliques. -/
theorem unbalanced_gap (hn : 4 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hu : ¬ Balanced (part c)) (hdom : ∀ v, G.degree v ≤ (multi c).degree v) :
    2 * Real.sqrt 3 / 9 * n * ((n:ℝ)-2) < index (turanGraph n r) - index G := by
  obtain ⟨b, x, i, j, hb, hx, hij, hp, hm, hq, hcase⟩ :=
    penultimate hn hr hrn G c hu hdom
  rw [← balanced_index (by omega) b hb]
  rcases hp.eq_or_lt with he | hlt
  · rcases eq_or_lt_of_le hr with hr | hr
    · subst r
      have ht : (univ : Finset (Fin 2)) = {i,j} := by
        ext k
        simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        omega
      have hs := sum_part b
      rw [ht, sum_pair hij, Fintype.card_fin] at hs
      exact even_step (q := part b i) (by omega) hn G b x i j hx hij rfl he.symm hm hcase
    · exact lift_margin G _ _ hm hq
        (equal_margin hn hr hrn b hb x i j hx hij rfl he.symm)
  · have hj : part b j = part b i + 1 := by have := hb j i; omega
    exact lift_margin G _ _ hm hq (mixed_margin hn hr hrn b hb x i j hx hij rfl hj)

/-- The sharp uniform lower estimate from order four, strict at every
finite order, over all admissible simple graphs including disconnected ones. -/
theorem gap_four (G : SimpleGraph (Fin n)) (hn : 4 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hf : G.CliqueFree (r+1)) (hne : ¬ Nonempty (G ≃g turanGraph n r)) :
    2 * Real.sqrt 3 / 9 * n * ((n:ℝ)-2) < index (turanGraph n r) - index G := by
  classical
  have hp : 0 < r := by omega
  obtain ⟨c, hdom⟩ := dominate G hp hf
  by_cases hb : Balanced (part c)
  · obtain ⟨d,hd,hmargin⟩ := balanced_loss hn hr hrn G hf c hb hdom
      (exists_loss hp G hf hne c hb hdom)
    rw [← balanced_index hp c hb]
    exact gap_of_margin G _ d hd hmargin
  · exact unbalanced_gap hn hr hrn G c hb hdom

end RunnerUp
