module

public import RunnerUp.Clipping
public import RunnerUp.Dense
public import RunnerUp.Strict
public import RunnerUp.Variance
public import RunnerUp.LastPair
public import RunnerUp.Radius

/-!
# Comparing a graph at least two edges below the Turán bound

Use the smallest part size occurring twice. At most one part is smaller,
which limits the number of degree units that can cost less than the usual
rate in the incidence cap. The squared-weight comparison uses four retained
degree units unless the repeated parts are singletons, where the direct
dense comparison applies.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r p : ℕ}

private lemma choose_repeat (hr : 3 ≤ r) (hrn : r ≤ n)
    (c : Fin n → Fin r) (hb : Balanced (part c)) :
    ∃ (x : Fin n) (i j k : Fin r), c x = i ∧ i ≠ j ∧ part c i = part c j ∧
      ∀ l, l ≠ k → part c i ≤ part c l := by
  obtain ⟨k, _, hk⟩ := exists_min_image univ (part c) ⟨⟨0, by omega⟩, mem_univ _⟩
  have pos (i : Fin r) : 0 < part c i := by
    by_contra! h
    have hh : ∑ l, part c l < ∑ _l : Fin r, 1 := by
      exact sum_lt_sum (fun l _ => by have := hb l i; omega) ⟨i, mem_univ _, by omega⟩
    rw [sum_part, Fintype.card_fin] at hh
    simp at hh
    omega
  by_cases h : ∃ j, k ≠ j ∧ part c k = part c j
  · obtain ⟨j, hkj, hp⟩ := h
    obtain ⟨x, hx⟩ := card_pos.mp (pos k)
    exact ⟨x, k, j, k, (mem_filter.mp hx).2, hkj, hp, fun l _ => hk l (mem_univ _)⟩
  have hu (i : Fin r) (hi : i ≠ k) : part c i = part c k + 1 := by
    have hne : part c k ≠ part c i := fun he => h ⟨i, hi.symm, he⟩
    have := hk i (mem_univ _)
    have := hb i k
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show #({k} : Finset (Fin r)) < #(univ : Finset (Fin r)) by
      rw [card_singleton, card_univ, Fintype.card_fin]; omega)
  simp only [mem_singleton] at hi
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,k} : Finset (Fin r)) < #(univ : Finset (Fin r)) by
      rw [card_pair hi, card_univ, Fintype.card_fin]; omega)
  simp only [mem_insert, mem_singleton, not_or] at hj
  obtain ⟨x, hx⟩ := card_pos.mp (pos i)
  refine ⟨x, i, j, k, (mem_filter.mp hx).2, Ne.symm hj.1, (hu i hi).trans (hu j hj.2).symm, ?_⟩
  intro l hl
  rw [hu l hl, hu i hi]

/-- On the unique smaller part only the first unit can cost one less. -/
private lemma exceptional_incidence {d D : ℕ} (hn : D + p = n + 1) :
    ((p:ℝ)-1) * ((D:ℝ) - d) ≤ f n D - f n d + 1 := by
  have he : (D:ℝ) + p = n + 1 := by exact_mod_cast hn
  have hs : 0 ≤ ((D:ℝ)-d-1) * ((D:ℝ)-d-2) := by
    by_cases h₁ : D ≤ d + 1
    · have h₁' : (D:ℝ) ≤ d + 1 := by exact_mod_cast h₁
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h₁' : (d:ℝ) + 2 ≤ D := by exact_mod_cast (show d+2 ≤ D by omega)
      exact mul_nonneg (by linarith) (by linarith)
  unfold f
  rw [show (p:ℝ) = n + 1 - (D:ℝ) by linarith]
  linarith only [hs]

private lemma count_comparison (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hb : Balanced (part c))
    (hdom : ∀ w, G.degree w ≤ (multi c).degree w)
    (he : G.edgeFinset.card + 2 ≤ (multi c).edgeFinset.card)
    (x : Fin n) (i j k : Fin r) (hx : c x = i) (hij : i ≠ j)
    (hi : part c i = p) (hj : part c j = p)
    (hmin : ∀ l, l ≠ k → p ≤ part c l) (hp : 2 ≤ p) :
    m G ≤ m (multi (recolor c x j)) := by
  let e : ℝ := if part c k < p then 1 else 0
  have hsize (l : Fin r) : part c l ≤ n := by
    have hs := single_le_sum (f := part c) (fun _ _ => Nat.zero_le _) (mem_univ l)
    rw [sum_part, Fintype.card_fin] at hs
    exact hs
  have rate (v : Fin n) :
      ((p:ℝ)-1) * (((multi c).degree v:ℝ) - G.degree v) ≤
      f n ((multi c).degree v) - f n (G.degree v) + (if c v = k then e else 0) := by
    have hd : (multi c).degree v + part c (c v) = n := by
      rw [multi_degree, Fintype.card_fin, Nat.sub_add_cancel (hsize _)]
    by_cases h : part c (c v) < p
    · have hv : c v = k := by_contra fun hne => (hmin _ hne).not_gt h
      rw [ite_eq_left hv, show e = 1 by unfold e; exact ite_eq_left (hv ▸ h)]
      exact exceptional_incidence (by have := hb i (c v); omega)
    have h₁ : (p:ℝ) + (multi c).degree v ≤ n :=
      by exact_mod_cast (show p + (multi c).degree v ≤ n by omega)
    have h₂ : (G.degree v:ℝ) ≤ (multi c).degree v := by exact_mod_cast hdom v
    have h₃ : 0 ≤ (if c v = k then e else 0) := by unfold e; split_ifs <;> norm_num
    linarith only [incidence_loss (n := n) (hdom v), h₃,
      mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have htotal : 4 ≤ ∑ v, (((multi c).degree v:ℝ) - G.degree v) := by
    rw [sum_sub_distrib, le_sub_iff_add_le, add_comm]
    have hs : (∑ v, G.degree v) + 4 ≤ ∑ v, (multi c).degree v := by
      rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges]
      omega
    exact_mod_cast hs
  have hexc : ∑ v, (if c v = k then e else 0) ≤ (p:ℝ) - 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (part c k:ℝ) * e ≤ _
    unfold e
    split
    · rename_i h
      have hh : (part c k:ℝ) + 1 ≤ p := by exact_mod_cast h
      linarith
    · linarith
  have hs := sum_le_sum (s := univ) fun v _ => rate v
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_sub_distrib] at hs
  rw [sum_sub_distrib] at htotal
  have hG := (counts_le G).1
  have hC := (counts_multi c).1
  unfold capM at hG hC
  rw [Fintype.card_fin] at hG hC
  have hm := move_m c x i j hx hij
  rw [hi, hj] at hm
  linarith only [hG, hC, hm, hs, hexc, mul_le_mul_of_nonneg_left htotal
    (by linarith : 0 ≤ (p:ℝ)-1)]


private lemma moment_comparison (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : G.CliqueFree (r+1))
    (c : Fin n → Fin r) (hb : Balanced (part c))
    (hdom : ∀ w, G.degree w ≤ (multi c).degree w)
    (he : G.edgeFinset.card + 2 ≤ (multi c).edgeFinset.card)
    (x : Fin n) (i j : Fin r) (hx : c x = i) (hij : i ≠ j)
    (hi : part c i = p) (hj : part c j = p)
    (hp : 2 ≤ p) (hs : 3*p ≤ n+1) :
    3*N n/2 < Q (multi (recolor c x j)) - Q G := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hm := move_Q c x i j hx hij
  rw [hi, hj, show Sharp.M n p p = Deficit.M n p by
    unfold Sharp.M Sharp.P Deficit.M Deficit.P Deficit.f; ring] at hm
  change 3*Deficit.N n/2 < _
  by_cases h : ∃ k, p < part c k
  · obtain ⟨k, hk⟩ := h
    have hsize : 3*p + 1 ≤ n := by
      have hki : k ≠ i := by rintro rfl; omega
      have hkj : k ≠ j := by rintro rfl; omega
      have hh := sum_le_sum_of_subset (f := part c) (subset_univ (insert k {i,j}))
      rw [sum_insert (by simp [hki, hkj]), sum_pair hij, sum_part, Fintype.card_fin] at hh
      omega
    have hd (v : Fin n) : n-p-1 ≤ (multi c).degree v ∧ (multi c).degree v ≤ n-p-1+1 := by
      rw [multi_degree, Fintype.card_fin]
      have := hb (c v) i
      have := hb k (c v)
      omega
    have hl := clipped_loss (by omega) G hf c hb hdom he (by omega) (by omega) hd
    rw [Nat.cast_sub (show 1 ≤ n-p by omega), Nat.cast_sub (show p ≤ n by omega),
      Nat.cast_one] at hl
    have hmargin := Deficit.clip_small_pair (n := n) hp' (by exact_mod_cast hsize)
    linarith only [hm, hl, hmargin]
  · push Not at h
    have hd (v : Fin n) : n-p ≤ (multi c).degree v ∧ (multi c).degree v ≤ n-p+1 := by
      rw [multi_degree, Fintype.card_fin]
      have := hb i (c v)
      have := h (c v)
      omega
    have hl := clipped_loss (by omega) G hf c hb hdom he (by omega) (by omega) hd
    rw [Nat.cast_sub (show p ≤ n by omega)] at hl
    have hs' : 3*(p:ℝ) ≤ n+1 := by exact_mod_cast hs
    have hmargin := Deficit.clip_large_pair (n := n) hp' (by linarith)
    linarith only [hm, hl, hmargin]

/-- At least two edges below a balanced degree majorant, some repeated-size
transfer beats the graph strictly. No hypothesis about the winning size is needed. -/
theorem two_missing (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : G.CliqueFree (r+1))
    (c : Fin n → Fin r) (hb : Balanced (part c))
    (hdom : ∀ w, G.degree w ≤ (multi c).degree w)
    (he : G.edgeFinset.card + 2 ≤ (multi c).edgeFinset.card) :
    ∃ (x : Fin n) (i j : Fin r), c x = i ∧ i ≠ j ∧ part c i = part c j ∧
      index G < index (multi (recolor c x j)) := by
  obtain ⟨x, i, j, k, hx, hij, hp, hmin⟩ := choose_repeat hr hrn c hb
  refine ⟨x, i, j, hx, hij, hp, ?_⟩
  obtain ⟨hpos, hs, _⟩ := center c i j hij hn hr hrn hb rfl hp.symm
  obtain ⟨hnp, hdeg⟩ := pair_degrees hr hrn c x i j hb hx hij hp
  rcases hpos.eq_or_lt with h | h
  · apply dense_compare hn G
    · intro v
      have := (hdeg v).1
      omega
    · have hmove := move_edges c x i j hx hij
      rw [← hp, sub_self, zero_add] at hmove
      have heq : (multi c).edgeFinset.card = (multi (recolor c x j)).edgeFinset.card + 1 := by
        exact_mod_cast (show ((multi c).edgeFinset.card:ℝ) =
          (multi (recolor c x j)).edgeFinset.card + 1 by linarith)
      omega
  · have hm := count_comparison G c hb hdom he x i j k hx hij rfl hp.symm hmin h
    have hq := moment_comparison hr G hf c hb hdom he x i j hx hij rfl hp.symm h hs
    obtain ⟨d,hd,hdev⟩ := variance_bound hn (by omega) _ hdeg
    exact strict_compare G _ d hd hm (hdev.trans hq)

end RunnerUp
