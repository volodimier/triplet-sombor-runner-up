module

public import RunnerUp.Last

/-!
# Reduction to a pair of equal-sized parts

When there are three or more colours, a move from a smaller to a larger
part can be undone in two balancing steps, using any third part. The
intermediate partition comes from a pair of equal-sized parts.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO Finset

variable {n r : ℕ}

private theorem third_color (hr : 3 ≤ r) (i j : Fin r) (hij : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset (Fin r)) < #(univ : Finset (Fin r)) by
      rw [card_pair hij, card_univ, Fintype.card_fin]; omega)
  exact ⟨k, by simpa using hk⟩

/-- After an equal-size move the degrees lie within one unit of the
starting degree on the two affected parts. -/
theorem pair_degrees (hr : 3 ≤ r) (hrn : r ≤ n) (b : Fin n → Fin r) (x : Fin n)
    (i j : Fin r) (hb : Balanced (part b)) (hx : b x = i) (hij : i ≠ j)
    (hp : part b i = part b j) :
    2 * part b i + 1 ≤ n ∧ ∀ v, n - part b i - 1 ≤ (multi (recolor b x j)).degree v ∧
      (multi (recolor b x j)).degree v ≤ n - part b i + 1 := by
  constructor
  · obtain ⟨k, hki, hkj⟩ := third_color hr i j hij
    have hs := sum_le_sum_of_subset (f := part b) (subset_univ (insert k {i,j}))
    rw [sum_insert (by simp [hki, hkj]), sum_pair hij, sum_part, Fintype.card_fin] at hs
    have := hb i k
    omega
  · intro v
    rw [multi_degree, Fintype.card_fin]
    generalize recolor b x j v = k
    obtain ⟨hi, hj, hk⟩ := recolor_parts b x i j hx hij
    by_cases hki : k = i
    · subst k; omega
    by_cases hkj : k = j
    · subst k; omega
    rw [hk k hki hkj]
    have := hb i k
    have := hb k i
    omega

private theorem mixed_step (hn : 4 ≤ n) (hr : 3 ≤ r)
    (b : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hb : Balanced (part b)) (hx : b x = i) (hij : i ≠ j) (hp : part b i < part b j) :
    ∃ (d : Fin n → Fin r) (y : Fin n) (u v : Fin r),
      Balanced (part d) ∧ d y = u ∧ u ≠ v ∧ part d u = part d v ∧
      m (multi (recolor b x j)) ≤ m (multi (recolor d y v)) ∧
      Q (multi (recolor b x j)) + 3*N n/2 ≤ Q (multi (recolor d y v)) := by
  obtain ⟨k, hki, hkj⟩ := third_color hr i j hij
  obtain ⟨hi, hj, hk⟩ := recolor_parts b x i j hx hij
  have he := hk k hki hkj
  by_cases hsmall : part b i = part b k
  · -- Move the vertex from the enlarged part to the other small part.
    refine ⟨b, x, i, k, hb, hx, hki.symm, hsmall, ?_⟩
    have hg := step_gain (by omega) (recolor b x j) x j k
      (by simp [recolor]) hkj.symm (by omega)
    have h : recolor (recolor b x j) x k = recolor b x k := by
      funext v
      by_cases hv : v = x <;> simp [hv, recolor]
    rw [h] at hg
    exact hg
  · -- Fill the depleted part from the other large part. The two moves
    -- affect distinct vertices, so we can reverse their order.
    have hk' : part b k = part b i + 1 := by have := hb k i; have := hb j k; omega
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < part b k by omega)
    have hyk : b y = k := (mem_filter.mp hy).2
    have hyx : y ≠ x := fun hyx => hki (hyk.symm.trans (hyx ▸ hx))
    have hpos : 0 < part b i := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have hg := step_gain (by omega) (recolor b x j) y k i
      (by simp [recolor, hyx, hyk]) hki (by omega)
    have commute : recolor (recolor b x j) y i = recolor (recolor b y i) x j := by
      funext v
      by_cases hv : v = x
      · subst v; simp [recolor, hyx.symm]
      · simp [hv, recolor]
    rw [commute] at hg
    obtain ⟨hk₁, hi₁, hu⟩ := recolor_parts b y k i hyk hki
    refine ⟨recolor b y i, x, i, j, ?_, by simp [recolor, hyx.symm, hx], hij, ?_, hg⟩
    · have hsize (a : Fin r) :
          part b i ≤ part (recolor b y i) a ∧ part (recolor b y i) a ≤ part b i + 1 := by
        by_cases hak : a = k
        · subst a; omega
        by_cases hai : a = i
        · subst a; omega
        rw [hu a hak hai]
        have := hb a i
        have := hb j a
        omega
      intro a a'
      have := hsize a
      have := hsize a'
      omega
    · rw [hu j hkj.symm hij.symm]
      have := hb j i
      omega

/-- Stop at a move between equal parts. Unless the starting partition
already has this form, the second moment has risen by at least 3N/2. -/
theorem last_pair (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (c : Fin n → Fin r) (hu : ¬ Balanced (part c)) :
    ∃ (b : Fin n → Fin r) (x : Fin n) (i j : Fin r),
      Balanced (part b) ∧ b x = i ∧ i ≠ j ∧ part b i = part b j ∧
      m (multi c) ≤ m (multi (recolor b x j)) ∧
      (c = recolor b x j ∨ Q (multi c) + 3*N n/2 ≤ Q (multi (recolor b x j))) := by
  obtain ⟨b, x, i, j, hb, hx, hij, hp, hm, hq⟩ := last_step hn (by omega) hrn c hu
  rcases hp.eq_or_lt with he | hlt
  · exact ⟨b, x, i, j, hb, hx, hij, he, hm, hq⟩
  obtain ⟨d, y, u, v, hd, hy, huv, hp', hm', hq'⟩ := mixed_step hn hr b x i j hb hx hij hlt
  refine ⟨d, y, u, v, hd, hy, huv, hp', hm.trans hm', Or.inr ?_⟩
  rcases hq with rfl | hq
  · exact hq'
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 0 ≤ (n:ℝ)-1 := by linarith
  have h₂ : 0 ≤ (n:ℝ)-2 := by linarith
  have hN : 0 ≤ N n := by unfold N; positivity
  linarith only [hq, hq', hN]

end RunnerUp
