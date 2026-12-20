module

public import RunnerUp.Omitted

/-!
# Omitted weight for the exceptional cycle

With all parts of size two or three, the omitted triples of the comparison
graph have a common weight. A degree lower bound gives that same weight as a
lower bound for every omitted triple of the competing graph.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r : ℕ}

private def discarded (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  (univ : Finset (Fin n)).powersetCard 3 \ connectedTriples G

private lemma discarded_card (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((discarded G).card : ℝ) = (n.choose 3 : ℝ) - m G := by
  have hs : connectedTriples G ⊆ (univ : Finset (Fin n)).powersetCard 3 :=
    fun s hs => mem_powersetCard.mpr ⟨subset_univ _, ((mem_connectedTriples _).mp hs).1⟩
  rw [discarded, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs),
    card_powersetCard, card_univ, Fintype.card_fin, m]

private lemma discarded_score (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (allScore G - index G)/Real.sqrt 3 =
      ∑ s ∈ discarded G, tripleWeight G s / Real.sqrt 3 := by
  have hs : connectedTriples G ⊆ (univ : Finset (Fin n)).powersetCard 3 :=
    fun s hs => mem_powersetCard.mpr ⟨subset_univ _, ((mem_connectedTriples _).mp hs).1⟩
  rw [index_eq, allScore, tso, ← sum_sdiff_eq_sub hs, div_eq_mul_inv, sum_mul]
  simp only [discarded, div_eq_mul_inv]

private lemma discarded_lower (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, n-3 ≤ G.degree v) :
    ((n.choose 3 : ℝ) - m G) * ((n:ℝ)-3) ≤ (allScore G - index G)/Real.sqrt 3 := by
  rw [discarded_score, ← discarded_card, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun s hs => ?_
  have hc := (mem_powersetCard.mp (mem_sdiff.mp hs).1).2
  rw [le_div_iff₀ (by positivity), mul_comm]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have he : 3*((n:ℝ)-3)^2 = ∑ _v ∈ s, ((n:ℝ)-3)^2 := by
    rw [sum_const, nsmul_eq_mul, hc, Nat.cast_ofNat]
  rw [he]
  refine sum_le_sum fun v _ => ?_
  have hn : 3 ≤ n := by
    have hh := card_le_univ s
    rw [Fintype.card_fin, hc] at hh
    exact hh
  rw [← Nat.cast_ofNat (R := ℝ) (n := 3), ← Nat.cast_sub hn]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hd v)) 2

private lemma discarded_upper (hn : 4 ≤ n) (c : Fin n → Fin r)
    (hs : ∀ i, part c i = 2 ∨ part c i = 3) :
    (allScore (multi c) - index (multi c))/Real.sqrt 3 =
      ((n.choose 3 : ℝ) - m (multi c)) * ((n:ℝ)-3) := by
  rw [discarded_score, ← discarded_card, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s ht => ?_
  obtain ⟨hu, hne⟩ := mem_sdiff.mp ht
  have hc := (mem_powersetCard.mp hu).2
  have hv (v) (hv : v ∈ s) : (multi c).degree v = n-3 := by
    have hsub : s ⊆ univ.filter (fun x => c x = c v) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra h
      have hxy : x ≠ v := fun he => h (congrArg c he)
      have hcard : ((s.erase x).erase v).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hv⟩), card_erase_of_mem hx, hc]
      obtain ⟨y,hy⟩ := card_eq_one.mp hcard
      have he : s = {x,v,y} := by
        rw [← hy, insert_erase (mem_erase.mpr ⟨hxy.symm,hv⟩), insert_erase hx]
      apply hne
      refine (mem_connectedTriples _).mpr ⟨hc, ?_⟩
      by_cases h' : c x = c y
      · exact ⟨v,x,y, Ne.symm h, fun h₁ => h (h'.trans h₁.symm), he.trans (insert_comm _ _ _)⟩
      · exact ⟨x,v,y,h,h',he⟩
    have hh : 3 ≤ part c (c v) := hc ▸ card_le_card hsub
    rw [multi_degree, Fintype.card_fin, show part c (c v) = 3 by have := hs (c v); omega]
  have hw (v) (hx : v ∈ s) : ((multi c).degree v : ℝ)^2 = ((n:ℝ)-3)^2 := by
    rw [hv v hx, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]
  have hp : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  rw [tripleWeight, sum_congr rfl hw, sum_const, nsmul_eq_mul, hc, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_sq (sub_nonneg.mpr hp),
    mul_div_cancel_left₀ _ (by positivity)]

/-- A lower bound for the increase in omitted weight from a decrease in
the number of connected triples. -/
theorem omitted_cycle_bound (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hs : ∀ i, part c i = 2 ∨ part c i = 3)
    (hd : ∀ v, n-3 ≤ G.degree v) (a : ℝ) (hm : m G + a ≤ m (multi c)) :
    a*((n:ℝ)-3) ≤ (allScore G - index G)/Real.sqrt 3 -
      (allScore (multi c) - index (multi c))/Real.sqrt 3 := by
  have hp : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  rw [discarded_upper hn c hs]
  linarith only [discarded_lower G hd, mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hp)]

/-- The exceptional five-cycle has four extra disconnected triples. -/
theorem omitted_cycle (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hs : ∀ i, part c i = 2 ∨ part c i = 3)
    (hd : ∀ v, n-3 ≤ G.degree v) (hm : m G + 4 ≤ m (multi c)) :
    4*((n:ℝ)-3) ≤ (allScore G - index G)/Real.sqrt 3 -
      (allScore (multi c) - index (multi c))/Real.sqrt 3 :=
  omitted_cycle_bound hn G c hs hd 4 hm

end RunnerUp
