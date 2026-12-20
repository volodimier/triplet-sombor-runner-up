module

public import RunnerUp.AllScore
public import RunnerUp.BipCounts
public import Turan.Model

/-!
# Disconnected triples after removing one edge

An edge between two different parts gives a new disconnected triple
for every other vertex in either part. On the old disconnected triples
the normalized weight can decrease by at most one third per endpoint.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r : ℕ}

/-- Only the endpoints lose degree in a one-edge deletion. -/
theorem deleted_degrees (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hg : G ≤ multi c)
    (he : G.edgeFinset.card + 1 = (multi c).edgeFinset.card)
    (x y : Fin n) (hxy : (multi c).Adj x y) (hn : ¬ G.Adj x y) (v : Fin n) :
    G.degree v + (if v=x then 1 else 0) + (if v=y then 1 else 0) = (multi c).degree v := by
  have loss (u w : Fin n) (h : (multi c).Adj u w) (h' : ¬ G.Adj u w) :
      G.degree u < (multi c).degree u := by
    apply card_lt_card
    constructor
    · intro z hz
      exact (mem_neighborFinset _ _ _).mpr (hg ((mem_neighborFinset _ _ _).mp hz))
    · intro hi
      exact h' ((mem_neighborFinset _ _ _).mp (hi ((mem_neighborFinset _ _ _).mpr h)))
  have bound (u : Fin n) (_ : u ∈ univ) :
      G.degree u + (if u=x then 1 else 0) + (if u=y then 1 else 0) ≤ (multi c).degree u := by
    by_cases h : u = x
    · subst u
      rw [ite_eq_left rfl, ite_eq_right hxy.ne, add_zero]
      exact loss x y hxy hn
    rw [ite_eq_right h, add_zero]
    by_cases hu : u = y
    · subst u
      rw [ite_eq_left rfl]
      exact loss y x hxy.symm (fun ha => hn ha.symm)
    rw [ite_eq_right hu, add_zero]
    exact degree_le_of_le hg
  refine (sum_eq_sum_iff_of_le bound).mp ?_ v (mem_univ _)
  rw [sum_add_distrib, sum_add_distrib, sum_degrees_eq_twice_card_edges,
    sum_degrees_eq_twice_card_edges, ← he]
  simp
  omega

private def omitted (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  (univ : Finset (Fin n)).powersetCard 3 \ connectedTriples G

private lemma omitted_score (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (allScore G - index G)/Real.sqrt 3 =
      ∑ s ∈ omitted G, tripleWeight G s / Real.sqrt 3 := by
  have hs : connectedTriples G ⊆ (univ : Finset (Fin n)).powersetCard 3 :=
    fun s hs => mem_powersetCard.mpr ⟨subset_univ _, ((mem_connectedTriples _).mp hs).1⟩
  rw [index_eq, allScore, tso, ← sum_sdiff_eq_sub hs, div_eq_mul_inv, sum_mul]
  simp only [omitted, div_eq_mul_inv]

/-- Every triple norm divided by √3 dominates the arithmetic mean. -/
theorem triple_mean_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Finset (Fin n)) (hc : s.card = 3) :
    (∑ z ∈ s, (G.degree z : ℝ))/3 ≤ tripleWeight G s / Real.sqrt 3 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := card_eq_three.mp hc
  rw [sum_insert (by simp [huv,huw]), sum_pair hvw, sum_insert (by simp [huv,huw]), sum_pair hvw]
  linarith only [sq_nonneg ((G.degree u : ℝ)-G.degree v),
    sq_nonneg ((G.degree v : ℝ)-G.degree w),sq_nonneg ((G.degree w : ℝ)-G.degree u)]

private lemma mono_old (c : Fin n → Fin r) (s : Finset (Fin n))
    (hs : s ∈ omitted (multi c)) (v w : Fin n) (hv : v ∈ s) (hw : w ∈ s) :
    c v = c w := by
  obtain ⟨hs,h⟩ := mem_sdiff.mp hs
  have hc := (mem_powersetCard.mp hs).2
  by_contra hvw
  have hne : v ≠ w := fun he => hvw (congrArg c he)
  have hw' := mem_erase.mpr ⟨hne.symm,hw⟩
  have hx : #((s.erase v).erase w) = 1 := by rw [card_erase_of_mem hw', card_erase_of_mem hv,hc]
  obtain ⟨x,hx'⟩ := card_eq_one.mp hx
  have he : s = {v,w,x} := by rw [← hx',insert_erase hw',insert_erase hv]
  apply h
  refine (mem_connectedTriples _).mpr ⟨hc,?_⟩
  by_cases hvx : c v = c x
  · exact ⟨w,v,x,Ne.symm hvw,show c w ≠ c x by rw [← hvx]; exact Ne.symm hvw,
      he.trans (insert_comm _ _ _)⟩
  · exact ⟨v,w,x,hvw,hvx,he⟩

private lemma old_same (c : Fin n → Fin r) (s : Finset (Fin n))
    (hs : s ∈ omitted (multi c)) :
    tripleWeight (multi c) s / Real.sqrt 3 = (∑ z ∈ s, ((multi c).degree z : ℝ))/3 := by
  have hc := (mem_powersetCard.mp (mem_sdiff.mp hs).1).2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #s by omega)
  have hd (z) (hz : z ∈ s) : ((multi c).degree z : ℝ) = (multi c).degree v := by
    rw [multi_degree, multi_degree, mono_old c s hs z v hz hv]
  rw [tripleWeight, sum_congr rfl (fun z hz => congrArg (· ^ 2) (hd z hz)),
    sum_congr rfl hd, sum_const, sum_const, hc, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (by positivity)]
  field_simp

private def companions (c : Fin n → Fin r) (x : Fin n) :=
  (univ.filter (fun z => c z = c x)).erase x

private lemma companions_card (c : Fin n → Fin r) (x : Fin n) :
    ((companions c x).card : ℝ) = (part c (c x) : ℝ)-1 := by
  have hx : x ∈ univ.filter (fun z => c z = c x) := by simp
  rw [companions, card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),
    Nat.cast_one, part]

private lemma old_incidence (c : Fin n → Fin r) (x : Fin n) :
    (∑ s ∈ omitted (multi c), if x ∈ s then (1:ℝ) else 0) ≤
      ((part c (c x) : ℝ)-1)*((part c (c x) : ℝ)-2)/2 := by
  rw [sum_boole]
  have h : #((omitted (multi c)).filter (x ∈ ·)) ≤ #((companions c x).powersetCard 2) := by
    apply card_le_card_of_injOn (fun s => s.erase x)
    · intro s hs
      obtain ⟨hs,hx⟩ := mem_filter.mp hs
      have hc := (mem_powersetCard.mp (mem_sdiff.mp hs).1).2
      refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hx,hc]⟩
      intro z hz
      obtain ⟨hz',hz⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨hz',mem_filter.mpr ⟨mem_univ _,mono_old c s hs z x hz hx⟩⟩
    · intro s hs t ht he
      exact (insert_erase (mem_filter.mp hs).2).symm.trans
        ((congrArg (insert x) he).trans (insert_erase (mem_filter.mp ht).2))
  apply (Nat.cast_le.mpr h).trans
  rw [card_powersetCard, bip_choose_two, companions_card]
  exact le_of_eq (by ring)

private lemma loss_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hg : G ≤ multi c)
    (he : G.edgeFinset.card + 1 = (multi c).edgeFinset.card)
    (x y : Fin n) (hxy : (multi c).Adj x y) (hn : ¬ G.Adj x y) (s : Finset (Fin n)) :
    (∑ z ∈ s, (G.degree z : ℝ)) + (if x ∈ s then 1 else 0) + (if y ∈ s then 1 else 0) =
      ∑ z ∈ s, ((multi c).degree z : ℝ) := by
  have h (z : Fin n) (_ : z ∈ s) :
      (G.degree z : ℝ) + (if z=x then 1 else 0) + (if z=y then 1 else 0) =
        ((multi c).degree z : ℝ) := by
    exact_mod_cast deleted_degrees G c hg he x y hxy hn z
  have ht := sum_congr rfl h
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at ht
  exact ht

private lemma old_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hg : G ≤ multi c)
    (he : G.edgeFinset.card + 1 = (multi c).edgeFinset.card)
    (x y : Fin n) (hxy : (multi c).Adj x y) (hn : ¬ G.Adj x y) :
    (∑ s ∈ omitted (multi c), tripleWeight (multi c) s / Real.sqrt 3) -
      (((part c (c x):ℝ)-1)*((part c (c x):ℝ)-2)+((part c (c y):ℝ)-1)*((part c (c y):ℝ)-2))/6 ≤
      ∑ s ∈ omitted (multi c), tripleWeight G s / Real.sqrt 3 := by
  have h (s : Finset (Fin n)) (hs : s ∈ omitted (multi c)) :
      3 * (tripleWeight (multi c) s / Real.sqrt 3 - tripleWeight G s / Real.sqrt 3) ≤
        (if x ∈ s then 1 else 0) + (if y ∈ s then 1 else 0) := by
    rw [old_same c s hs]
    have hc := (mem_powersetCard.mp (mem_sdiff.mp hs).1).2
    linarith only [triple_mean_le G s hc,loss_sum G c hg he x y hxy hn s]
  have hsum := sum_le_sum h
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib] at hsum
  linarith only [hsum, old_incidence c x, old_incidence c y]

private def nearby (c : Fin n → Fin r) (x y : Fin n) :=
  companions c x ∪ companions c y

private lemma nearby_card (c : Fin n → Fin r) (x y : Fin n) (hxy : (multi c).Adj x y) :
    ((nearby c x y).card : ℝ) = (part c (c x) : ℝ) + part c (c y) - 2 := by
  have hd : Disjoint (companions c x) (companions c y) := by
    apply Finset.disjoint_left.mpr
    intro z hx hy
    exact hxy (((mem_filter.mp (mem_erase.mp hx).2).2).symm.trans
      (mem_filter.mp (mem_erase.mp hy).2).2)
  rw [nearby,card_union_of_disjoint hd,Nat.cast_add,companions_card,companions_card]
  ring

private lemma nearby_info (c : Fin n → Fin r) (x y : Fin n) (hxy : (multi c).Adj x y)
    (z : Fin n) (hz : z ∈ nearby c x y) :
    z ∉ ({x,y} : Finset (Fin n)) ∧ (c z = c x ∨ c z = c y) := by
  simp only [nearby, companions, mem_union, mem_erase, mem_filter, mem_univ, true_and,
    mem_insert, mem_singleton] at hz ⊢
  have h : c x ≠ c y := hxy
  grind

private lemma connected_touches (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Finset (Fin n)) (hs : s ∈ connectedTriples G) (v : Fin n) (hv : v ∈ s) :
    ∃ z ∈ s, G.Adj v z := by
  obtain ⟨_,u,x,y,hx,hy,rfl⟩ := (mem_connectedTriples G).mp hs
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨x,by simp,hx⟩
  · exact ⟨u,by simp,hx.symm⟩
  · exact ⟨u,by simp,hy.symm⟩

private lemma new_omitted (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hg : G ≤ multi c)
    (x y : Fin n) (hxy : (multi c).Adj x y) (hn : ¬ G.Adj x y) :
    let lost := (nearby c x y).image (fun z => ({z,x,y} : Finset (Fin n)))
    Disjoint (omitted (multi c)) lost ∧ omitted (multi c) ∪ lost ⊆ omitted G := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    exact hxy (mono_old c _ hs x y (by simp) (by simp))
  · apply union_subset
    · intro s hs
      obtain ⟨hs,h⟩ := mem_sdiff.mp hs
      refine mem_sdiff.mpr ⟨hs,?_⟩
      intro ht
      obtain ⟨hc,v,u,w,hu,hw,he⟩ := (mem_connectedTriples G).mp ht
      exact h ((mem_connectedTriples _).mpr ⟨hc,v,u,w,hg hu,hg hw,he⟩)
    · intro s hs
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
      obtain ⟨hzn,hzc⟩ := nearby_info c x y hxy z hz
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
      · rw [card_insert_of_notMem hzn,card_pair hxy.ne]
      intro ht
      rcases hzc with hx | hy
      · obtain ⟨w,hw,ha⟩ := connected_touches G _ ht x (by simp)
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hg ha hx.symm
        · exact ha.ne rfl
        · exact hn ha
      · obtain ⟨w,hw,ha⟩ := connected_touches G _ ht y (by simp)
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hg ha hy.symm
        · exact hn ha.symm
        · exact ha.ne rfl

private lemma degree_real (c : Fin n → Fin r) (v : Fin n) :
    ((multi c).degree v : ℝ) = (n:ℝ) - part c (c v) := by
  have hp : part c (c v) ≤ n := by
    simpa [part] using card_le_univ (univ.filter (fun z => c z = c v))
  rw [multi_degree, Fintype.card_fin, Nat.cast_sub hp]

private lemma new_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hg : G ≤ multi c)
    (he : G.edgeFinset.card + 1 = (multi c).edgeFinset.card)
    (x y : Fin n) (hxy : (multi c).Adj x y) (hn : ¬ G.Adj x y)
    (hs : part c (c x) ≤ part c (c y)) :
    ((part c (c x):ℝ)+part c (c y)-2)*((n:ℝ)-(part c (c x)+2*(part c (c y):ℝ)+2)/3) ≤
      ∑ s ∈ (nearby c x y).image (fun z => ({z,x,y} : Finset (Fin n))),
        tripleWeight G s / Real.sqrt 3 := by
  have hinj : Set.InjOn (fun z => ({z,x,y} : Finset (Fin n))) ↑(nearby c x y) :=
    fun z hz _ _ h => (Finset.insert_inj (nearby_info c x y hxy z hz).1).mp h
  rw [sum_image hinj, ← nearby_card c x y hxy, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hzn,hzc⟩ := nearby_info c x y hxy z hz
  have hc : #({z,x,y} : Finset (Fin n)) = 3 := by
    rw [card_insert_of_notMem hzn,card_pair hxy.ne]
  apply le_trans _ (triple_mean_le G _ hc)
  have he' := loss_sum G c hg he x y hxy hn {z,x,y}
  rw [ite_eq_left (by simp), ite_eq_left (by simp), sum_insert hzn (f := fun z =>
    ((multi c).degree z : ℝ)), sum_pair hxy.ne (f := fun z => ((multi c).degree z : ℝ)),
    degree_real, degree_real, degree_real] at he'
  have hs' : (part c (c x) : ℝ) ≤ part c (c y) := by exact_mod_cast hs
  rcases hzc with hx | hy
  · rw [hx] at he'
    linarith only [hs', he']
  · rw [hy] at he'
    linarith only [he']

/-- Lower bound on the increase in normalized omitted weight. -/
theorem omitted_edge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hg : G ≤ multi c)
    (he : G.edgeFinset.card + 1 = (multi c).edgeFinset.card)
    (x y : Fin n) (hxy : (multi c).Adj x y) (hn : ¬ G.Adj x y)
    {a b : ℕ} (ha : part c (c x) = a) (hb : part c (c y) = b) (hab : a ≤ b) :
    ((a:ℝ)+b-2)*((n:ℝ)-(a+2*(b:ℝ)+2)/3) -
      (((a:ℝ)-1)*((a:ℝ)-2)+((b:ℝ)-1)*((b:ℝ)-2))/6 ≤
      (allScore G - index G)/Real.sqrt 3 - (allScore (multi c) - index (multi c))/Real.sqrt 3 := by
  subst a b
  rw [omitted_score, omitted_score]
  obtain ⟨hd,hc⟩ := new_omitted G c hg x y hxy hn
  have hi := sum_le_sum_of_subset_of_nonneg (f := fun s => tripleWeight G s / Real.sqrt 3) hc
    (fun s _ _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sum_union hd] at hi
  linarith only [old_bound G c hg he x y hxy hn, new_bound G c hg he x y hxy hn hab, hi]

end RunnerUp
