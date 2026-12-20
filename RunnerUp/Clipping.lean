module

public import RunnerUp.Deletion
public import RunnerUp.Unit
public import Turan.Counts
public import Deficit

/-!
# Four degree units from an edge deficit of at least two

If a vertex falls more than the edge deficit below the comparison minimum,
every comparison neighbor missing at the vertex must itself have lost degree.
Otherwise copying that neighbor would exceed the Turán edge bound. Counting
these losses rules out such a vertex. Truncating all losses at the degree
two below the comparison minimum therefore preserves at least four units.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open SimpleGraph Finset TSO

variable {n r δ : ℕ}

private lemma total_loss (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hdom : ∀ w, G.degree w ≤ H.degree w) :
    (∑ w, (H.degree w - G.degree w)) = 2 * (H.edgeFinset.card - G.edgeFinset.card) := by
  have he : ∑ w, (H.degree w - G.degree w) + ∑ w, G.degree w = ∑ w, H.degree w := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w _ => Nat.sub_add_cancel (hdom w)
  rw [G.sum_degrees_eq_twice_card_edges, H.sum_degrees_eq_twice_card_edges] at he
  omega

/-- A lower bound on each degree in terms of the edge deficit alone. -/
theorem degree_concentration (hr : 0 < r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : G.CliqueFree (r+1))
    (c : Fin n → Fin r) (hb : Balanced (part c))
    (hdom : ∀ w, G.degree w ≤ (multi c).degree w)
    (hmin : ∀ w, δ ≤ (multi c).degree w) (v : Fin n) :
    δ ≤ G.degree v + ((multi c).edgeFinset.card - G.edgeFinset.card) := by
  let s := (multi c).neighborFinset v \ G.neighborFinset v
  let k := fun w => (multi c).degree w - G.degree w
  let h := (multi c).edgeFinset.card - G.edgeFinset.card
  by_contra! hbad
  have hv : h < k v := by
    dsimp [h, k]
    have := hmin v
    omega
  have hcard : k v ≤ s.card := by
    dsimp [s, k]
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact le_card_sdiff _ _
  have near (u : Fin n) (hu : u ∈ s) : 1 ≤ k u := by
    have hna : ¬ G.Adj u v := fun ha => (mem_sdiff.mp hu).2
      ((mem_neighborFinset _ _ _).mpr ha.symm)
    have hle := (isTuranMaximal_turanGraph (n := n) hr).2 (hf.replaceVertex u v)
    rw [G.card_edgeFinset_replaceVertex_of_not_adj hna, ← balanced_edge_count hr c hb] at hle
    have := hmin u
    dsimp [k]
    omega
  have ha : s.card ≤ ∑ u ∈ s, k u := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      sum_le_sum (f := fun _ => 1) (g := k) near
  have hsub : s ⊆ univ.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp (mem_sdiff.mp hw).1).ne', mem_univ w⟩
  have hle : ∑ u ∈ s, k u ≤ ∑ u ∈ univ.erase v, k u :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hs : ∑ w, k w = 2*h := total_loss G (multi c) hdom
  rw [← add_sum_erase _ _ (mem_univ v)] at hs
  omega

/-- Keep only degree losses down to the common threshold δ−2. -/
private lemma four_units {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hdom : ∀ w, G.degree w ≤ H.degree w)
    (he : G.edgeFinset.card + 2 ≤ H.edgeFinset.card)
    (hmin : ∀ v, δ ≤ H.degree v)
    (hcon : ∀ v, δ ≤ G.degree v + (H.edgeFinset.card - G.edgeFinset.card)) :
    4 ≤ ∑ v, (H.degree v - max (G.degree v) (δ - 2)) := by
  let h := H.edgeFinset.card - G.edgeFinset.card
  have hh : 2 ≤ h := by dsimp [h]; omega
  have local_bound (v : Fin n) :
      2 * (H.degree v - G.degree v) ≤ h * (H.degree v - max (G.degree v) (δ - 2)) := by
    rcases le_total (δ - 2) (G.degree v) with hle | hle
    · rw [max_eq_left hle]
      exact Nat.mul_le_mul_right _ hh
    · rw [max_eq_right hle]
      have hδv : δ ≤ G.degree v + h := hcon v
      have hd := hmin v
      by_cases h₂ : 2 ≤ δ
      · rw [show H.degree v - (δ - 2) = H.degree v - δ + 2 by omega, Nat.mul_add]
        have := Nat.mul_le_mul_right (H.degree v - δ) hh
        omega
      · rw [show δ - 2 = 0 by omega, Nat.sub_zero]
        exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ hh)
  have ih := sum_le_sum (s := univ) fun v _ => local_bound v
  rw [← mul_sum, ← mul_sum, total_loss G H hdom] at ih
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < h by omega)
  exact le_trans (show h * 4 ≤ 2 * (2 * h) by omega) ih


/-- Each unit of degree lost from D costs at least n−1−D in the incidence cap. -/
theorem incidence_loss {d D : ℕ} (h : d ≤ D) :
    ((D : ℝ) - d) * ((n : ℝ) - D - 1) ≤ f n D - f n d := by
  rcases h.eq_or_lt with rfl | hlt
  · simp
  have ha : (d : ℝ) + 1 ≤ D := by exact_mod_cast hlt
  unfold f
  nlinarith only [ha]

private lemma rate_nonneg (hδ : 2 ≤ δ) (hδn : δ + 2 ≤ n) :
    0 ≤ (2*(δ:ℝ) - 2) * f n δ + ((δ:ℝ)-2)^2 * ((n:ℝ)-δ-2) := by
  have ha : 2 ≤ (δ:ℝ) := by exact_mod_cast hδ
  have hn : (δ:ℝ) + 2 ≤ n := by exact_mod_cast hδn
  have h₁ : 0 ≤ 2*(δ:ℝ) - 2 := by linarith
  have h₂ : 0 ≤ (n:ℝ)-δ-2 := by linarith
  have h₃ : 0 ≤ 2*(n:ℝ)-3-δ := by linarith
  unfold f
  positivity

private lemma unit_rate {d D : ℕ} (hδ : 2 ≤ δ) (hδn : δ + 2 ≤ n)
    (hd : δ ≤ D) (hD : D ≤ δ + 1) (h : d ≤ D) (hy : δ - 2 ≤ d) :
    ((2*(δ:ℝ) - 2) * f n δ + ((δ:ℝ)-2)^2 * ((n:ℝ)-δ-2)) * ((D:ℝ)-d)
      ≤ f n D * (D:ℝ)^2 - f n d * (d:ℝ)^2 := by
  have h₁ : 2 ≤ (δ:ℝ) := by exact_mod_cast hδ
  have h₂ : (δ:ℝ) + 2 ≤ n := by exact_mod_cast hδn
  have h₃ : (δ:ℝ) ≤ D := by exact_mod_cast hd
  have h₄ : (D:ℝ) ≤ δ + 1 := by exact_mod_cast hD
  have h₅ : (d:ℝ) ≤ D := by exact_mod_cast h
  have h₆ : (δ:ℝ) ≤ d + 2 := by exact_mod_cast (show δ ≤ d + 2 by omega)
  have hk : 0 ≤ (D:ℝ)-d := by linarith
  have hf : 0 ≤ f n δ := by
    have hn : 0 ≤ 2*(n:ℝ)-3-δ := by linarith
    unfold f
    positivity
  have hm : f n δ ≤ f n D := by
    have ha : 0 ≤ (D:ℝ) - δ := by linarith
    have hb : 0 ≤ (n:ℝ) - D - 1 := by linarith
    linarith only [incidence_loss (n := n) hd, mul_nonneg ha hb]
  have h₇ : (2*(δ:ℝ)-2) * f n δ ≤ ((D:ℝ)+d) * f n D :=
    mul_le_mul (by linarith) hm hf (by positivity)
  have h₈ : ((D:ℝ)-d) * ((n:ℝ)-δ-2) ≤ f n D - f n d :=
    (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)-δ-2 ≤ (n:ℝ)-D-1) hk).trans
      (incidence_loss h)
  have h₉ : ((δ:ℝ)-2)^2 ≤ (d:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hh : 0 ≤ ((D:ℝ)-d) * ((n:ℝ)-δ-2) := mul_nonneg hk (by linarith)
  linarith only [mul_le_mul_of_nonneg_right h₇ hk,
    mul_le_mul h₉ h₈ hh (sq_nonneg (d:ℝ))]

/-- At least two missing edges force the four-unit squared-weight loss. -/
theorem clipped_loss (hr : 0 < r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : G.CliqueFree (r+1))
    (c : Fin n → Fin r) (hb : Balanced (part c))
    (hdom : ∀ w, G.degree w ≤ (multi c).degree w)
    (he : G.edgeFinset.card + 2 ≤ (multi c).edgeFinset.card)
    (hδ : 2 ≤ δ) (hδn : δ + 2 ≤ n)
    (hd : ∀ v, δ ≤ (multi c).degree v ∧ (multi c).degree v ≤ δ + 1) :
    Deficit.L n δ ≤ Q (multi c) - Q G := by
  let R := (2*(δ:ℝ) - 2) * f n δ + ((δ:ℝ)-2)^2 * ((n:ℝ)-δ-2)
  let y := fun v => max (G.degree v) (δ - 2)
  have hmin := fun v => (hd v).1
  have hcon := degree_concentration hr G hf c hb hdom hmin
  have hfour : 4 ≤ ∑ v, (((multi c).degree v - y v : ℕ) : ℝ) := by
    exact_mod_cast four_units hdom he hmin hcon
  have hrate (v : Fin n) : R * (((multi c).degree v - y v : ℕ) : ℝ) ≤
      f n ((multi c).degree v) * ((multi c).degree v:ℝ)^2 -
        f n (G.degree v) * (G.degree v:ℝ)^2 := by
    have hy : y v ≤ (multi c).degree v := max_le (hdom v) ((Nat.sub_le _ _).trans (hmin v))
    rw [Nat.cast_sub hy]
    refine le_trans (unit_rate hδ hδn (hd v).1 (hd v).2 hy (le_max_right _ _)) ?_
    have hlt : y v < n := by have := (hd v).2; omega
    have hcharge := charge_mono (x := G.degree v) (y := y v) 0 (le_max_left _ _) hlt
    simp only [charge, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hcharge
    linarith only [hcharge]
  calc
    Deficit.L n δ = R * 4 := mul_comm _ _
    _ ≤ R * ∑ v, (((multi c).degree v - y v : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hfour (rate_nonneg hδ hδn)
    _ ≤ capQ (multi c) - capQ G := by
      rw [mul_sum, capQ, capQ, Fintype.card_fin, ← sum_sub_distrib]
      exact sum_le_sum fun v _ => hrate v
    _ ≤ _ := sub_le_sub (counts_multi c).2.ge (counts_le G).2

end RunnerUp
