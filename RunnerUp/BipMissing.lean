module

public import RunnerUp.BipCounts
public import Deficit

/-!
# Removing a bipartite edge

For a proper subgraph of a complete bipartite graph, mark a missing
edge. All triples containing that edge cease to be connected. We also
count the decrease in squared weight at the two endpoints, including
the triples about to be removed.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset

variable {n : ℕ}

private lemma missing_edge (G : SimpleGraph (Fin n)) (b : Fin n → Fin 2) (h : G < multi b) :
    ∃ x y, (multi b).Adj x y ∧ ¬ G.Adj x y ∧ part b (b x) ≤ part b (b y) := by
  have hn := not_le_of_gt h
  rw [le_iff_adj] at hn
  push Not at hn
  obtain ⟨x, y, hxy, hn⟩ := hn
  rcases le_total (part b (b x)) (part b (b y)) with hp | hp
  · exact ⟨x,y,hxy,hn,hp⟩
  · exact ⟨y,x,hxy.symm,fun h => hn h.symm,hp⟩

private def others (x y : Fin n) : Finset (Fin n) := univ \ {x,y}

private lemma others_card {x y : Fin n} (h : x ≠ y) : ((others x y).card : ℝ) = n - 2 := by
  have h2 := card_le_card (subset_univ ({x,y} : Finset (Fin n)))
  rw [card_pair h, card_univ, Fintype.card_fin] at h2
  rw [others, card_sdiff_of_subset (subset_univ _), card_pair h, card_univ, Fintype.card_fin,
    Nat.cast_sub h2, Nat.cast_ofNat]

private lemma others_inj (x y : Fin n) :
    Set.InjOn (fun z => ({z,x,y} : Finset (Fin n))) ↑(others x y) :=
  fun _ hz _ _ he => (Finset.insert_inj (mem_sdiff.mp hz).2).mp he

private lemma others_family (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (b : Fin n → Fin 2) (hg : G ≤ multi b)
    {x y : Fin n} (hxy : (multi b).Adj x y) (hn : ¬ G.Adj x y) :
    let lost := (others x y).image (fun z => ({z,x,y} : Finset (Fin n)))
    Disjoint (connectedTriples G) lost ∧
      connectedTriples G ∪ lost ⊆ connectedTriples (multi b) := by
  have hne : b x ≠ b y := hxy
  constructor
  · apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨z, _, rfl⟩ := mem_image.mp ht
    obtain ⟨_, v, u, w, hu, hw, he⟩ := (mem_connectedTriples _).mp hs
    have hu' : b v ≠ b u := hg hu
    have hw' : b v ≠ b w := hg hw
    have hx : x ∈ ({v,u,w} : Finset (Fin n)) := by rw [← he]; simp
    have hy : y ∈ ({v,u,w} : Finset (Fin n)) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact hn hu | exact hn hw | exact hn hu.symm | exact hn hw.symm | omega
  · apply union_subset
    · intro s hs
      obtain ⟨hc, v, u, w, hu, hw, he⟩ := (mem_connectedTriples G).mp hs
      exact (mem_connectedTriples _).mpr ⟨hc, v, u, w, hg hu, hg hw, he⟩
    · intro s hs
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hs
      refine (mem_connectedTriples _).mpr ⟨?_, ?_⟩
      · rw [card_insert_of_notMem (mem_sdiff.mp hz).2, card_pair hxy.ne]
      by_cases h : b x = b z
      · refine ⟨y,z,x,show b y ≠ b z by omega,hxy.symm,?_⟩
        ext a
        simp only [mem_insert, mem_singleton]
        tauto
      · exact ⟨x,z,y,h,hxy,insert_comm _ _ _⟩

/-- All n−2 triples through a missing cross edge disappear. -/
theorem bip_m_missing (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → Fin 2) (h : G < multi b) :
    m G ≤ m (multi b) - ((n : ℝ)-2) := by
  obtain ⟨x,y,hxy,hn,_⟩ := missing_edge G b h
  obtain ⟨hd,hc⟩ := others_family G b h.le hxy hn
  have hcard := card_le_card hc
  rw [card_union_of_disjoint hd, card_image_of_injOn (others_inj _ _)] at hcard
  rw [le_sub_iff_add_le, ← others_card hxy.ne, m, m, ← Nat.cast_add]
  exact Nat.cast_le.mpr hcard

private lemma incident_lower {r : ℕ} (b : Fin n → Fin r) (v : Fin n) :
    Deficit.f n ((multi b).degree v) ≤
      (((connectedTriples (multi b)).filter (v ∈ ·)).card : ℝ) := by
  let U := univ.erase v
  let B := U \ (multi b).neighborFinset v
  let pairs := U.powersetCard 2 \ B.powersetCard 2
  have hn : (multi b).neighborFinset v ⊆ U := by
    intro w hw
    exact mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hw).ne',mem_univ w⟩
  have hp : B.powersetCard 2 ⊆ U.powersetCard 2 := powersetCard_mono sdiff_subset
  have hd : (multi b).degree v < n := by
    simpa using degree_lt_card_verts (G := multi b) v
  have hcard : (pairs.card : ℝ) = Deficit.f n ((multi b).degree v) := by
    unfold pairs
    rw [card_sdiff_of_subset hp, Nat.cast_sub (card_le_card hp),
      card_powersetCard, card_powersetCard, bip_choose_two, bip_choose_two,
      show B = U \ (multi b).neighborFinset v by rfl, card_sdiff_of_subset hn,
      card_neighborFinset_eq_degree, show U = univ.erase v by rfl,
      card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin,
      Nat.cast_sub (show (multi b).degree v ≤ n - 1 by omega),
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Deficit.f]
    ring
  have hnot (s : Finset (Fin n)) (hs : s ∈ pairs) : v ∉ s :=
    fun hv => notMem_erase v univ ((mem_powersetCard.mp (mem_sdiff.mp hs).1).1 hv)
  rw [← hcard, Nat.cast_le]
  apply card_le_card_of_injOn (insert v)
  · intro s hs
    have hv := hnot s hs
    obtain ⟨hu,hb⟩ := mem_sdiff.mp hs
    obtain ⟨hsu,hc⟩ := mem_powersetCard.mp hu
    obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp
      (show ¬ s ⊆ B from fun h => hb (mem_powersetCard.mpr ⟨h,hc⟩))
    have ha : (multi b).Adj v x := (mem_neighborFinset _ _ _).mp
      (of_not_not fun h => hx' (mem_sdiff.mpr ⟨hsu hx,h⟩))
    refine mem_filter.mpr ⟨(mem_connectedTriples _).mpr ⟨?_,?_⟩,mem_insert_self _ _⟩
    · rw [card_insert_of_notMem hv, hc]
    obtain ⟨y,hy⟩ := card_eq_one.mp
      (show (s.erase x).card = 1 by rw [card_erase_of_mem hx,hc])
    rw [show s = {x,y} by rw [← hy,insert_erase hx]]
    by_cases h : b v = b y
    · exact ⟨x,v,y,ha.symm,fun he => ha (h.trans he.symm),insert_comm _ _ _⟩
    · exact ⟨v,x,y,ha,h,rfl⟩
  · intro s hs t ht he
    simpa only [erase_insert (hnot s hs), erase_insert (hnot t ht)] using
      congrArg (fun u : Finset (Fin n) => u.erase v) he

private def dec (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (x : Fin n)
    (s : Finset (Fin n)) : ℝ :=
  if x ∈ s then 2*(H.degree x : ℝ)-1 else 0

private lemma dec_lower {r : ℕ} (b : Fin n → Fin r) (x : Fin n) (hx : 0 < (multi b).degree x) :
    Deficit.f n ((multi b).degree x) * (2*((multi b).degree x : ℝ)-1) ≤
      ∑ s ∈ connectedTriples (multi b), dec (multi b) x s := by
  have h : 1 ≤ ((multi b).degree x : ℝ) := by exact_mod_cast hx
  unfold dec
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (incident_lower b x) (by linarith)

private lemma strict_degree (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hg : G ≤ H) {x y : Fin n} (hxy : H.Adj x y) (hn : ¬ G.Adj x y) :
    G.degree x < H.degree x := by
  apply card_lt_card
  constructor
  · intro z hz
    exact (mem_neighborFinset _ _ _).mpr (hg ((mem_neighborFinset _ _ _).mp hz))
  · intro h
    exact hn ((mem_neighborFinset _ _ _).mp (h ((mem_neighborFinset _ _ _).mpr hxy)))

private def reduced (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (x y : Fin n)
    (s : Finset (Fin n)) : ℝ :=
  (tripleWeight H s)^2 - dec H x s - dec H y s

private lemma reduced_ge (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hg : G ≤ H) {x y : Fin n} (hxy : H.Adj x y) (hn : ¬ G.Adj x y)
    (s : Finset (Fin n)) : (tripleWeight G s)^2 ≤ reduced H x y s := by
  have bound (z : Fin n) (hz : G.degree z < H.degree z) :
      (G.degree z : ℝ)^2 ≤ (H.degree z : ℝ)^2 - (2*(H.degree z : ℝ)-1) := by
    have h : (G.degree z : ℝ) + 1 ≤ (H.degree z : ℝ) := by exact_mod_cast hz
    have h' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (G.degree z))
      (show (G.degree z : ℝ) ≤ (H.degree z : ℝ)-1 by linarith) 2
    linarith
  have eq (z : Fin n) :
      dec H z s = ∑ w ∈ s, if z = w then 2*(H.degree z : ℝ)-1 else 0 := by
    rw [sum_ite_eq, dec]
  rw [reduced, tripleWeight, tripleWeight, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), eq, eq, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases hx : x = z
  · subst z
    rw [ite_eq_left rfl, ite_eq_right hxy.ne', sub_zero]
    exact bound x (strict_degree G H hg hxy hn)
  rw [ite_eq_right hx, sub_zero]
  by_cases hy : y = z
  · subst z
    rw [ite_eq_left rfl]
    exact bound y (strict_degree G H hg hxy.symm (fun h => hn h.symm))
  rw [ite_eq_right hy, sub_zero]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (degree_le_of_le hg)) _

private lemma reduced_lost (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {x y : Fin n}
    (hxy : x ≠ y) :
    (∑ s ∈ (others x y).image (fun z => ({z,x,y} : Finset (Fin n))), reduced H x y s) =
      ((n : ℝ)-2)*(((H.degree x : ℝ)-1)^2+((H.degree y : ℝ)-1)^2) +
      ((∑ z, (H.degree z : ℝ)^2) - (H.degree x : ℝ)^2 - (H.degree y : ℝ)^2) := by
  rw [sum_image (others_inj _ _)]
  have he (z : Fin n) (hz : z ∈ others x y) :
      reduced H x y {z,x,y} =
        ((H.degree x : ℝ)-1)^2+((H.degree y : ℝ)-1)^2 + (H.degree z : ℝ)^2 := by
    rw [reduced, tripleWeight, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      sum_insert (mem_sdiff.mp hz).2, sum_pair hxy, dec, dec,
      ite_eq_left (by simp), ite_eq_left (by simp)]
    ring
  rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul, others_card hxy,
    others, sum_sdiff_eq_sub (subset_univ _), sum_pair hxy]
  ring

private lemma bip_loss (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → Fin 2) (hg : G ≤ multi b) {x y : Fin n} (hxy : (multi b).Adj x y)
    (hn : ¬ G.Adj x y) :
    let H := multi b
    let a : ℝ := H.degree x
    let c : ℝ := H.degree y
    Deficit.f n a * (2*a-1) + Deficit.f n c * (2*c-1) +
      ((n : ℝ)-2)*((a-1)^2+(c-1)^2) + ((∑ z, (H.degree z : ℝ)^2)-a^2-c^2) ≤ Q H - Q G := by
  let H := multi b
  let lost := (others x y).image (fun z => ({z,x,y} : Finset (Fin n)))
  obtain ⟨hd,hc⟩ := others_family G b hg hxy hn
  have he : Q G + (∑ s ∈ lost, reduced H x y s) ≤ ∑ s ∈ connectedTriples H, reduced H x y s := by
    calc
      _ ≤ (∑ s ∈ connectedTriples G, reduced H x y s) + (∑ s ∈ lost, reduced H x y s) :=
        add_le_add_left (sum_le_sum fun s _ => reduced_ge G H hg hxy hn s) _
      _ ≤ _ := by
        rw [← sum_union hd]
        exact sum_le_sum_of_subset_of_nonneg hc
          fun s _ _ => (sq_nonneg _).trans (reduced_ge G H hg hxy hn s)
  have hx := dec_lower b x ((degree_pos_iff_exists_adj _ _).mpr ⟨y,hxy⟩)
  have hy := dec_lower b y ((degree_pos_iff_exists_adj _ _).mpr ⟨x,hxy.symm⟩)
  unfold lost at he
  rw [reduced_lost H hxy.ne] at he
  unfold H reduced at he
  rw [sum_sub_distrib, sum_sub_distrib] at he
  dsimp only
  unfold Q
  unfold Q at he
  linarith only [hx,hy,he]

/-- Every proper subgraph of a balanced complete bipartite graph loses
at least the full squared-weight contribution of one edge deletion. -/
theorem bip_Q_missing (_hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → Fin 2) (hb : Balanced (part b)) (h : G < multi b) :
    Deficit.R n ((n / 2 : ℕ) : ℝ) ≤ Q (multi b) - Q G := by
  obtain ⟨x,y,hxy,hg,hp⟩ := missing_edge G b h
  have hd : b x ≠ b y := hxy
  have hu : (univ : Finset (Fin 2)) = {b x,b y} :=
    (eq_univ_of_card _ (by rw [card_pair hd, Fintype.card_fin])).symm
  have hs := sum_part b
  rw [hu, sum_pair hd, Fintype.card_fin] at hs
  have hsum : (∑ z, ((multi b).degree z : ℝ)^2) =
      (part b (b x) : ℝ) * ((n - part b (b x) : ℕ) : ℝ)^2 +
      (part b (b y) : ℝ) * ((n - part b (b y) : ℕ) : ℝ)^2 := by
    rw [sum_multi b (fun d => (d : ℝ)^2),hu,sum_pair hd,Fintype.card_fin]
  have hbal := hb (b y) (b x)
  have hx : part b (b x) = n / 2 := by omega
  have hy : part b (b y) = n - n / 2 := by omega
  apply le_trans _ (bip_loss G b h.le hxy hg)
  rw [hsum, multi_degree, multi_degree, Fintype.card_fin, hx, hy,
    Nat.sub_sub_self (show n / 2 ≤ n by omega), Nat.cast_sub (show n / 2 ≤ n by omega)]
  unfold Deficit.R
  apply le_of_eq
  ring

end RunnerUp
