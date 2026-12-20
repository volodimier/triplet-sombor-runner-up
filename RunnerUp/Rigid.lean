module

public import Turan.Domination
public import Turan.Model

@[expose] public section

/-!
# Degree domination with the exceptional five-cycle

The recursive comparison records a certificate for every edge whose two ends
land in the same color. At total degree loss two, each such edge forces a class
of size three and another of size two. The certificate identifies four triples
lost in this block.
-/

noncomputable section
namespace RunnerUp
open Finset SimpleGraph TSO

variable {V : Type} {r : ℕ}

private def sizeOn (s : Finset V) (c : V → Fin r) (i : Fin r) :=
  #(s.filter (fun v => c v = i))

private def lossOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (c : V → Fin r) (v : V) :=
  #(s.filter (fun w => c v ≠ c w)) - #(s.filter (G.Adj v))

private def ExceptionalAt (G : SimpleGraph V) (s : Finset V) (c : V → Fin r) (y z : V) : Prop :=
  ∃ x u v, x ∈ s ∧ u ∈ s ∧ v ∈ s ∧ x ≠ y ∧ x ≠ z ∧ u ≠ v ∧
    c x = c y ∧ c u = c v ∧ c x ≠ c u ∧ sizeOn s c (c x) = 3 ∧ sizeOn s c (c u) = 2 ∧
    ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y u ∧ ¬ G.Adj z v ∧ ¬ G.Adj u v

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private theorem blocked_class {s U : Finset V} (hs : G.CliqueFreeOn s (r+1+1))
    (hU : U ⊆ s) (c : V → Fin r)
    (ht : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b ↔ c a ≠ c b)
    {y z : V} (hy : y ∈ s) (hz : z ∈ s) (hyz : G.Adj y z) :
    ∃ i, ∀ a ∈ U, c a = i → G.Adj y a → ¬ G.Adj z a := by
  classical
  by_contra! h
  choose p hp hc hpy hpz using h
  let t := univ.image p
  have ht' : G.IsNClique r t := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact (ht _ (hp i) _ (hp j)).mpr (by rw [hc, hc]; exact mt (congrArg p) hab)
    · rw [show t = univ.image p from rfl, card_image_of_injective _ (Function.LeftInverse.injective hc),
        card_univ, Fintype.card_fin]
  have hadj {a : V} (ha : a ∈ t) : G.Adj y a ∧ G.Adj z a := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact ⟨hpy i, hpz i⟩
  have hbad : G.IsNClique (r+1+1) (insert y (insert z t)) := by
    refine (ht'.insert (a := z) (fun _ ha => (hadj ha).2)).insert ?_
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hyz
    · exact (hadj ha).1
  apply hs _ hbad
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact hy
  rcases mem_insert.mp ha with rfl | ha
  · exact hz
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  exact hU (hp i)

private theorem missing_symmetric (U A : Finset V) :
    ∑ u ∈ U, (#A - #(A.filter (G.Adj u))) =
      ∑ a ∈ A, #(U.filter (fun u => ¬ G.Adj a u)) := by
  have h (u) : #A - #(A.filter (G.Adj u)) = #(A.filter (fun a => ¬ G.Adj u a)) := by
    have := card_filter_add_card_filter_not (s := A) (G.Adj u)
    omega
  simp_rw [h, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun u _ => by simp only [G.adj_comm u a]

private theorem cut_exception {s U A : Finset V} (hs : G.CliqueFreeOn s (r+1+1))
    (hU : U ⊆ s) (hA : A ⊆ s) (c : V → Fin r)
    (hdom : ∀ a ∈ U, #(U.filter (G.Adj a)) ≤ #(U.filter (fun b => c a ≠ c b)))
    (hrig : (∀ a ∈ U, #(U.filter (G.Adj a)) = #(U.filter (fun b => c a ≠ c b))) →
      ∀ a ∈ U, ∀ b ∈ U, G.Adj a b ↔ c a ≠ c b)
    (hloss : (∑ u ∈ U, lossOn G U c u) + (∑ u ∈ U, (#A - #(A.filter (G.Adj u)))) ≤ 2)
    (hbal : ∀ i, #A ≤ sizeOn U c i + 1) (h3 : 3 ≤ #A)
    {y z : V} (hy : y ∈ A) (hz : z ∈ A) (hyz : G.Adj y z)
    (hm : ∀ a ∈ A, #(U.filter (G.Adj a)) + #(A.filter (G.Adj a)) ≤ #U) :
    #A = 3 ∧ ∃ u v, u ∈ U ∧ v ∈ U ∧ u ≠ v ∧ c u = c v ∧ sizeOn U c (c u) = 2 ∧
      ¬ G.Adj y u ∧ ¬ G.Adj z v ∧ ¬ G.Adj u v := by
  classical
  rw [missing_symmetric] at hloss
  let miss := fun a => U.filter (fun u => ¬ G.Adj a u)
  have hpos {a b} (ha : a ∈ A) (hb : b ∈ A) (hab : G.Adj a b) : 1 ≤ #(miss a) := by
    have h1 := hm a ha
    have h2 : 0 < #(A.filter (G.Adj a)) := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hab⟩⟩
    have h3' := card_filter_add_card_filter_not (s := U) (G.Adj a)
    unfold miss
    omega
  have hy' := hpos hy hz hyz
  have hz' := hpos hz hy hyz.symm
  have hsub : ({y,z} : Finset V) ⊆ A := by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  have hsum := sum_le_sum_of_subset (f := fun a => #(miss a)) hsub
  rw [sum_pair hyz.ne] at hsum
  change _ + ∑ a ∈ A, #(miss a) ≤ 2 at hloss
  have hr0 : ∑ u ∈ U, lossOn G U c u = 0 := by omega
  have ht := hrig (fun a ha => by
    have := sum_eq_zero_iff.mp hr0 a ha
    have := hdom a ha
    unfold lossOn at *
    omega)
  obtain ⟨i, hi⟩ := blocked_class G hs hU c ht (hA hy) (hA hz) hyz
  obtain ⟨u, hu⟩ := card_eq_one.mp (show #(miss y) = 1 by omega)
  obtain ⟨v, hv⟩ := card_eq_one.mp (show #(miss z) = 1 by omega)
  have hu' := mem_filter.mp (show u ∈ miss y by rw [hu]; simp)
  have hv' := mem_filter.mp (show v ∈ miss z by rw [hv]; simp)
  let B := U.filter (fun w => c w = i)
  have hB : B ⊆ {u,v} := by
    intro w hw
    obtain ⟨hw', hw''⟩ := mem_filter.mp hw
    by_cases h : G.Adj y w
    · have h' : w ∈ miss z := mem_filter.mpr ⟨hw', hi w hw' hw'' h⟩
      exact mem_insert_of_mem (hv ▸ h')
    · have h' : w ∈ miss y := mem_filter.mpr ⟨hw', h⟩
      rw [hu, mem_singleton] at h'
      exact mem_insert.mpr (Or.inl h')
  have hB' : #A ≤ #B + 1 := hbal i
  have hcard := card_le_card hB
  have huv : u ≠ v := by
    intro he
    rw [he] at hcard
    simp at hcard
    omega
  rw [card_pair huv] at hcard
  have hset : B = {u,v} := eq_of_subset_of_card_le hB (by rw [card_pair huv]; omega)
  have hui : c u = i := (mem_filter.mp (show u ∈ B by rw [hset]; simp)).2
  have hvi : c v = i := (mem_filter.mp (show v ∈ B by rw [hset]; simp)).2
  have he := hui.trans hvi.symm
  exact ⟨by omega, u, v, hu'.1, hv'.1, huv, he, by rw [hui]; change #B = 2; omega,
    hu'.2, hv'.2, fun hadj => (ht u hu'.1 v hv'.1).mp hadj he⟩

private theorem rigid_on (k : ℕ) (s : Finset V) (hs : G.CliqueFreeOn s (k + 1 + 1)) :
    ∃ c : V → Fin (k + 1),
      (∀ v ∈ s, #(s.filter (G.Adj v)) ≤ #(s.filter (fun w => c v ≠ c w))) ∧
      ((∀ v ∈ s, #(s.filter (G.Adj v)) = #(s.filter (fun w => c v ≠ c w))) →
        ∀ v ∈ s, ∀ w ∈ s, G.Adj v w ↔ c v ≠ c w) ∧
      (∀ y ∈ s, ∀ z ∈ s, G.Adj y z → c y = c z →
        3 ≤ sizeOn s c (c y) ∧
        (Balanced (sizeOn s c) → (∑ v ∈ s, lossOn G s c v) ≤ 2 → ExceptionalAt G s c y z)) := by
  classical
  induction k generalizing s with
  | zero =>
    have hn (v) (hv : v ∈ s) (w) (hw : w ∈ s) : ¬ G.Adj v w :=
      fun ha => (G.cliqueFreeOn_two.mp hs) hv hw ha.ne ha
    refine ⟨fun _ => 0, fun v hv => card_le_card ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨hw, hvw⟩ := mem_filter.mp hw
      exact (hn v hv w hw hvw).elim
    · intro _ v hv w hw
      exact iff_of_false (hn v hv w hw) (not_not.mpr rfl)
    · exact fun y hy z hz hyz => (hn y hy z hz hyz).elim
  | succ k ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun v => #(s.filter (G.Adj v))) h
      let U := s.filter (G.Adj x)
      let A := s.filter (fun w => ¬ G.Adj x w)
      have hu : G.CliqueFreeOn U (k + 1 + 1) :=
        (hs.of_succ G hx).subset G (fun _ hw => mem_filter.mp hw)
      obtain ⟨c, hc, heq, hbad⟩ := ih U hu
      let d : V → Fin (k + 1 + 1) := fun v => if G.Adj x v then (c v).succ else 0
      have splitG (v) : #(s.filter (G.Adj v)) =
          #(U.filter (G.Adj v)) + #(A.filter (G.Adj v)) := by
        unfold U A
        rw [filter_comm (G.Adj x), filter_comm (fun w => ¬ G.Adj x w),
          card_filter_add_card_filter_not]
      have splitD (v) (hxv : G.Adj x v) :
          #(s.filter (fun w => d v ≠ d w)) = #(U.filter (fun w => c v ≠ c w)) + #A := by
        rw [← card_filter_add_card_filter_not
          (s := s.filter (fun w => d v ≠ d w)) (G.Adj x)]
        congr 2
        · ext w
          by_cases hxw : G.Adj x w <;> simp [U, d, hxv, hxw, and_comm]
        · ext w
          by_cases hxw : G.Adj x w <;> simp [A, d, hxv, hxw]
      have outD (v) (hxv : ¬ G.Adj x v) : s.filter (fun w => d v ≠ d w) = U := by
        ext w
        by_cases hxw : G.Adj x w <;> simp [U, d, hxv, hxw, Ne.symm (Fin.succ_ne_zero (c w))]
      refine ⟨d, ?_, ?_, ?_⟩
      · intro v hv
        by_cases hxv : G.Adj x v
        · rw [splitG, splitD v hxv]
          exact Nat.add_le_add (hc v (mem_filter.mpr ⟨hv, hxv⟩)) (card_filter_le _ _)
        · rw [outD v hxv]
          exact hmax v hv
      · intro hall
        have tight (v) (hv : v ∈ U) :
            #(U.filter (G.Adj v)) = #(U.filter (fun w => c v ≠ c w)) ∧
            A.filter (G.Adj v) = A := by
          obtain ⟨hvs, hxv⟩ := mem_filter.mp hv
          have h1 := hall v hvs
          rw [splitG, splitD v hxv] at h1
          have h2 := hc v hv
          have h3 := card_filter_le A (G.Adj v)
          exact ⟨by omega, eq_of_subset_of_card_le (filter_subset _ _) (by omega)⟩
        have hU := heq (fun v hv => (tight v hv).1)
        have hA (v) (hv : v ∈ A) : s.filter (G.Adj v) = U := by
          refine (eq_of_subset_of_card_le ?_ (hmax v (mem_filter.mp hv).1)).symm
          intro w hw
          have hv' : v ∈ A.filter (G.Adj w) := (tight w hw).2.symm ▸ hv
          exact mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hv').2.symm⟩
        intro v hv w hw
        by_cases hxv : G.Adj x v
        · have hv' : v ∈ U := mem_filter.mpr ⟨hv, hxv⟩
          by_cases hxw : G.Adj x w
          · simpa [d, hxv, hxw] using hU v hv' w (mem_filter.mpr ⟨hw, hxw⟩)
          · have hw' : w ∈ A.filter (G.Adj v) := by
              rw [(tight v hv').2]
              exact mem_filter.mpr ⟨hw, hxw⟩
            exact iff_of_true (mem_filter.mp hw').2 (by simp [d, hxv, hxw])
        · have hset := (hA v (mem_filter.mpr ⟨hv, hxv⟩)).trans (outD v hxv).symm
          simpa [hw] using (Finset.ext_iff.mp hset w)
      · intro y hy z hz hyz he
        have hUsub : U ⊆ s := filter_subset _ _
        have hAsub : A ⊆ s := filter_subset _ _
        have succsize (i) : sizeOn s d (Fin.succ i) = sizeOn U c i := by
          unfold sizeOn
          congr 1
          ext v
          by_cases h : G.Adj x v <;> simp [U, d, h, Ne.symm (Fin.succ_ne_zero i)]
        have zeroSize : sizeOn s d 0 = #A := by
          unfold sizeOn
          congr 1
          ext v
          by_cases h : G.Adj x v <;> simp [A, d, h]
        have cutLoss (h : ∑ v ∈ s, lossOn G s d v ≤ 2) :
            (∑ u ∈ U, lossOn G U c u) + (∑ u ∈ U, (#A - #(A.filter (G.Adj u)))) ≤ 2 := by
          rw [← sum_add_distrib]
          refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset hUsub).trans h)
          intro v hv
          unfold lossOn
          rw [splitD _ (mem_filter.mp hv).2, splitG]
          have := hc v hv
          have := card_filter_le A (G.Adj v)
          omega
        by_cases hxy : G.Adj x y
        · have hxz : G.Adj x z := by
            by_contra hn
            simp [d, hxy, hn] at he
          have hy' : y ∈ U := mem_filter.mpr ⟨hy, hxy⟩
          have hz' : z ∈ U := mem_filter.mpr ⟨hz, hxz⟩
          obtain ⟨h3, hex⟩ := hbad y hy' z hz' hyz (by simpa [d, hxy, hxz] using he)
          refine ⟨by rw [show d y = (c y).succ by simp [d, hxy], succsize]; exact h3, ?_⟩
          intro hbal hloss
          have hbal' : Balanced (sizeOn U c) := by
            intro i j
            rw [← succsize, ← succsize]
            exact hbal _ _
          obtain ⟨a,u,v,ha,hu,hv,hay,haz,huv,hca,hcuv,hcau,h3',h2,h1,h2',h3'',h4,h5⟩ :=
            hex hbal' (by have := cutLoss hloss; omega)
          have liftD {w} (hw : w ∈ U) : d w = (c w).succ := by
            simp [d, (mem_filter.mp hw).2]
          refine ⟨a, u, v, hUsub ha, hUsub hu, hUsub hv, hay, haz, huv, ?_, ?_, ?_, ?_, ?_,
            h1, h2', h3'', h4, h5⟩
          · rw [liftD ha, liftD hy', hca]
          · rw [liftD hu, liftD hv, hcuv]
          · simpa [liftD ha, liftD hu] using hcau
          · rw [liftD ha, succsize, h3']
          · rw [liftD hu, succsize, h2]
        · have hxz : ¬ G.Adj x z := by
            intro h
            simp [d, hxy, h, Ne.symm (Fin.succ_ne_zero (c z))] at he
          have hy' : y ∈ A := mem_filter.mpr ⟨hy, hxy⟩
          have hz' : z ∈ A := mem_filter.mpr ⟨hz, hxz⟩
          have hxy' : x ≠ y := by rintro rfl; exact hxz hyz
          have hxz' : x ≠ z := by rintro rfl; exact hxy hyz.symm
          have h3 : 3 ≤ #A := by
            have hsub : ({x,y,z} : Finset V) ⊆ A := by
              intro w hw
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨hx, G.loopless.irrefl _⟩
              · exact hy'
              · exact hz'
            have hcard := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hxy',hxz']), card_pair hyz.ne] at hcard
            exact hcard
          have hd : d x = 0 := by simp [d]
          have hy0 : d y = 0 := by simp [d, hxy]
          refine ⟨by rw [hy0,zeroSize]; exact h3, ?_⟩
          intro hbal hloss
          have hbal' (i) : #A ≤ sizeOn U c i + 1 := by
            rw [← zeroSize, ← succsize]
            exact hbal _ _
          have hm (a) (ha : a ∈ A) :
              #(U.filter (G.Adj a)) + #(A.filter (G.Adj a)) ≤ #U := by
            rw [← splitG]
            exact hmax a (hAsub ha)
          obtain ⟨hsA, u,v,hu,hv,huv,hcuv,h2,hyu,hzv,hnuv⟩ :=
            cut_exception G hs hUsub hAsub c hc heq (cutLoss hloss) hbal' h3 hy' hz' hyz hm
          have hdu : d u = (c u).succ := by simp [d, (mem_filter.mp hu).2]
          have hdv : d v = (c v).succ := by simp [d, (mem_filter.mp hv).2]
          exact ⟨x, u, v, hx, hUsub hu, hUsub hv, hxy', hxz', huv, hd.trans hy0.symm,
            by rw [hdu, hdv, hcuv], by rw [hd,hdu]; exact Ne.symm (Fin.succ_ne_zero _),
            by rw [hd,zeroSize,hsA], by rw [hdu,succsize,h2], hxy, hxz, hyu, hzv, hnuv⟩
    · exact ⟨fun _ => 0, fun v hv => (h ⟨v, hv⟩).elim, fun _ v hv => (h ⟨v, hv⟩).elim,
        fun v hv => (h ⟨v, hv⟩).elim⟩

/-- The selected multipartite graph dominates pointwise, with equality in all
degrees only if the graphs on the given vertex set already coincide. -/
theorem dominate_rigid [Fintype V] {r : ℕ} (hr : 0 < r) (hG : G.CliqueFree (r+1)) :
    ∃ c : V → Fin r, (∀ v, G.degree v ≤ (multi c).degree v) ∧
      ((∀ v, G.degree v = (multi c).degree v) → G = multi c) := by
  cases r with
  | zero => omega
  | succ k =>
    obtain ⟨c, hc, heq, _⟩ := rigid_on G k univ hG.cliqueFreeOn
    refine ⟨c, fun v => ?_, fun h => ?_⟩
    · rw [degree, degree, G.neighborFinset_eq_filter, (multi c).neighborFinset_eq_filter]
      exact hc v (mem_univ v)
    · apply SimpleGraph.ext
      funext v w
      refine propext (heq ?_ v (mem_univ _) w (mem_univ _))
      intro u _
      have hu := h u
      rw [degree, degree, G.neighborFinset_eq_filter, (multi c).neighborFinset_eq_filter] at hu
      exact hu

private theorem multi_triple {c : V → Fin r} [Fintype V] [DecidableEq V]
    {a b d : V} (h : c a ≠ c b) (hs : #({a,b,d} : Finset V) = 3) :
    {a,b,d} ∈ connectedTriples (multi c) := by
  refine (mem_connectedTriples _).mpr ⟨hs, ?_⟩
  by_cases he : c a = c d
  · exact ⟨b, a, d, Ne.symm h, fun h' => h (he.trans h'.symm), insert_comm _ _ _⟩
  · exact ⟨a, b, d, h, he, rfl⟩

private theorem isolated_triple [Fintype V] [DecidableEq V] {a b d : V}
    (h : ¬ G.Adj a b) (h' : ¬ G.Adj a d) :
    ({a,b,d} : Finset V) ∉ connectedTriples G := by
  intro ht
  obtain ⟨_, x,y,z,hxy,hxz,he⟩ := (mem_connectedTriples _).mp ht
  have ha : a ∈ ({x,y,z} : Finset V) := he ▸ mem_insert_self _ _
  have bad (w) (hw : w ∈ ({x,y,z} : Finset V)) : ¬ G.Adj a w := by
    rw [← he] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact G.loopless.irrefl _
    · exact h
    · exact h'
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact bad y (by simp) hxy
  · exact bad x (by simp) hxy.symm
  · exact bad x (by simp) hxz.symm

private theorem contained_triples [Fintype V] [DecidableEq V] (c : V → Fin r)
    (hbad : ∀ a b, G.Adj a b → c a = c b → ExceptionalAt G univ c a b) :
    connectedTriples G ⊆ connectedTriples (multi c) := by
  intro t ht
  obtain ⟨hs, a,b,d,hab,had,rfl⟩ := (mem_connectedTriples _).mp ht
  by_cases h : c a = c b
  · by_cases h' : c a = c d
    · obtain ⟨x, _, _, _, _, _, hx, hx', _, hc, _, _, h3, _, hxa, _⟩ := hbad a b hab h
      have hxd : x ≠ d := by rintro rfl; exact hxa had.symm
      have hsub : ({a,b,d} : Finset V) ⊆ univ.filter (fun v => c v = c x) := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hw with hw | hw | hw
        · rw [hw, hc]
        · rw [hw, hc, h]
        · rw [hw, hc, h']
      have hxmem : x ∈ ({a,b,d} : Finset V) := by
        rw [eq_of_subset_of_card_le hsub (by rw [hs]; exact h3.le)]
        simp
      simp [hx, hx', hxd] at hxmem
    · rw [pair_comm b d] at hs ⊢
      exact multi_triple h' hs
  · exact multi_triple h hs

private theorem lost_four [Fintype V] [DecidableEq V] (c : V → Fin r)
    (hbad : ∀ a b, G.Adj a b → c a = c b → ExceptionalAt G univ c a b)
    {y z : V} (hyz : G.Adj y z) (he : c y = c z) : m G + 4 ≤ m (multi c) := by
  obtain ⟨x,u,v,_,_,_,hxy,hxz,huv,hcx,hcu,hne,_,_,h1,h2,h3,h4,h5⟩ := hbad y z hyz he
  have hxu : x ≠ u := mt (congrArg c) hne
  have hxv' : c x ≠ c v := by rw [← hcu]; exact hne
  have hxv : x ≠ v := mt (congrArg c) hxv'
  have hyu' : c y ≠ c u := by rw [← hcx]; exact hne
  have hyu : y ≠ u := mt (congrArg c) hyu'
  have hyv : y ≠ v := mt (congrArg c) (by rw [← hcx]; exact hxv')
  have hzu : z ≠ u := mt (congrArg c) (by rw [← he]; exact hyu')
  have hzv' : c z ≠ c v := by rw [← he, ← hcx]; exact hxv'
  have hzv : z ≠ v := mt (congrArg c) hzv'
  let a : Finset V := {x,u,y}
  let b : Finset V := {x,v,z}
  let d : Finset V := {y,u,v}
  let e : Finset V := {z,v,u}
  let D := connectedTriples (multi c) \ connectedTriples G
  have ha : a ∈ D := by
    refine mem_sdiff.mpr ⟨multi_triple hne (card_eq_three.mpr
      ⟨_,_,_,hxu,hxy,hyu.symm,rfl⟩), ?_⟩
    rw [show a = {y,x,u} by unfold a; rw [pair_comm u y, insert_comm x y]]
    exact isolated_triple G (fun h => h1 h.symm) h3
  have hb : b ∈ D := by
    refine mem_sdiff.mpr ⟨multi_triple hxv' (card_eq_three.mpr
      ⟨_,_,_,hxv,hxz,hzv.symm,rfl⟩), ?_⟩
    rw [show b = {z,x,v} by unfold b; rw [pair_comm v z, insert_comm x z]]
    exact isolated_triple G (fun h => h2 h.symm) h4
  have hd : d ∈ D := by
    refine mem_sdiff.mpr ⟨multi_triple hyu' (card_eq_three.mpr
      ⟨_,_,_,hyu,hyv,huv,rfl⟩), ?_⟩
    rw [show d = {u,y,v} by unfold d; rw [insert_comm y u]]
    exact isolated_triple G (fun h => h3 h.symm) h5
  have he' : e ∈ D := by
    refine mem_sdiff.mpr ⟨multi_triple hzv' (card_eq_three.mpr
      ⟨_,_,_,hzv,hzu,huv.symm,rfl⟩), ?_⟩
    rw [show e = {v,z,u} by unfold e; rw [insert_comm z v]]
    exact isolated_triple G (fun h => h4 h.symm) (fun h => h5 h.symm)
  have hab : a ≠ b := fun h => (show y ∉ b by simp [b, hxy.symm, hyv, hyz.ne])
    (h ▸ (show y ∈ a by simp [a]))
  have had : a ≠ d := fun h => (show x ∉ d by simp [d, hxy, hxu, hxv])
    (h ▸ (show x ∈ a by simp [a]))
  have hae : a ≠ e := fun h => (show x ∉ e by simp [e, hxz, hxu, hxv])
    (h ▸ (show x ∈ a by simp [a]))
  have hbd : b ≠ d := fun h => (show x ∉ d by simp [d, hxy, hxu, hxv])
    (h ▸ (show x ∈ b by simp [b]))
  have hbe : b ≠ e := fun h => (show x ∉ e by simp [e, hxz, hxu, hxv])
    (h ▸ (show x ∈ b by simp [b]))
  have hde : d ≠ e := fun h => (show y ∉ e by simp [e, hyz.ne, hyv, hyu])
    (h ▸ (show y ∈ d by simp [d]))
  have hsub : ({a,b,d,e} : Finset (Finset V)) ⊆ D := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hcard := card_le_card hsub
  unfold D at hcard
  rw [card_insert_of_notMem (by simp [hab,had,hae]), card_insert_of_notMem (by simp [hbd,hbe]),
    card_pair hde, card_sdiff_of_subset (contained_triples G c hbad)] at hcard
  unfold m
  exact_mod_cast (show #(connectedTriples G) + 4 ≤ #(connectedTriples (multi c)) by omega)

private theorem drop_one [Fintype V] (c : V → Fin r)
    (hin : ∀ a b, G.Adj a b → c a = c b → 3 ≤ part c (c a))
    {u y : V} (hs : part c (c u) = 2) (hy : c y ≠ c u) (hn : ¬ G.Adj y u) :
    G.degree u < (multi c).degree u := by
  apply card_lt_card
  constructor
  · intro w hw
    have ha := (G.mem_neighborFinset u w).mp hw
    apply ((multi c).mem_neighborFinset _ _).mpr
    exact fun h => by have := hin u w ha h; omega
  · intro h
    exact hn ((G.mem_neighborFinset _ _).mp (h (((multi c).mem_neighborFinset u y).mpr hy.symm))).symm

private theorem floor_degree [Fintype V] (c : V → Fin r)
    (hs : ∀ i, part c i = 2 ∨ part c i = 3)
    (hdom : ∀ a, G.degree a ≤ (multi c).degree a)
    (hloss : ∑ a, ((multi c).degree a - G.degree a) ≤ 2)
    {u v : V} (huv : u ≠ v) (hu : G.degree u < (multi c).degree u)
    (hv : G.degree v < (multi c).degree v) (hu' : part c (c u) = 2)
    (hv' : part c (c v) = 2) (w : V) :
    Fintype.card V - 3 ≤ G.degree w := by
  classical
  let L := fun a => (multi c).degree a - G.degree a
  have hsum (t : Finset V) : ∑ a ∈ t, L a ≤ 2 := (sum_le_sum_of_subset (subset_univ _)).trans hloss
  have h2 := hsum {u,v}
  rw [sum_pair huv] at h2
  have h3 (a : V) : (multi c).degree a = Fintype.card V - part c (c a) := multi_degree _ _
  have heu := h3 u
  have hev := h3 v
  have hew := h3 w
  unfold L at h2
  by_cases h : w = u
  · subst w; omega
  by_cases h' : w = v
  · subst w; omega
  have h4 := hsum {w,u,v}
  rw [sum_insert (by simp [h,h']), sum_pair huv] at h4
  unfold L at h4
  have := hs (c w)
  have := hdom w
  omega

variable {n : ℕ}

/-- A balanced majorant at edge deficit one either contains the input graph
or has both a two-part and a three-part. In the exceptional case the five
vertices force four extra disconnected triples and no degree below n−3.
A majorant with all parts of size at most two always contains the input. -/
theorem dominate_near (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {k : ℕ}
    (hr : 0 < k) (hG : H.CliqueFree (k+1)) :
    ∃ c : Fin n → Fin k, (∀ v, H.degree v ≤ (multi c).degree v) ∧
      ((∀ v, H.degree v = (multi c).degree v) → H = multi c) ∧
      ((∀ i, part c i ≤ 2) → H ≤ multi c) ∧
      (Balanced (part c) → H.edgeFinset.card + 1 = (multi c).edgeFinset.card →
        H ≤ multi c ∨ ((∀ i, part c i = 2 ∨ part c i = 3) ∧
        (∃ i, part c i = 3) ∧ (∃ i, part c i = 2) ∧
        (∀ v, n - 3 ≤ H.degree v) ∧ m H + 4 ≤ m (multi c))) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨c, hc, heq, hbad⟩ := rigid_on H k univ hG.cliqueFreeOn
    have hdom (v) : H.degree v ≤ (multi c).degree v := by
      rw [degree, degree, H.neighborFinset_eq_filter, (multi c).neighborFinset_eq_filter]
      exact hc v (mem_univ v)
    have hin (a b) (ha : H.Adj a b) (he : c a = c b) : 3 ≤ part c (c a) :=
      (hbad a (mem_univ _) b (mem_univ _) ha he).1
    refine ⟨c, hdom, ?_, ?_, ?_⟩
    · intro h
      apply SimpleGraph.ext
      funext v w
      refine propext (heq ?_ v (mem_univ _) w (mem_univ _))
      intro u _
      have hu := h u
      rw [degree, degree, H.neighborFinset_eq_filter, (multi c).neighborFinset_eq_filter] at hu
      exact hu
    · intro hs a b ha he
      have := hin a b ha he
      have := hs (c a)
      omega
    intro hb hdef
    by_cases h : H ≤ multi c
    · exact Or.inl h
    right
    rw [le_iff_adj] at h
    push Not at h
    obtain ⟨y,z,hyz,he⟩ := h
    have he' : c y = c z := not_not.mp he
    have hsum : ∑ a, ((multi c).degree a - H.degree a) ≤ 2 := by
      rw [sum_tsub_distrib _ (fun v _ => hdom v), sum_degrees_eq_twice_card_edges,
        sum_degrees_eq_twice_card_edges]
      omega
    have hloss : ∑ v ∈ univ, lossOn H univ c v ≤ 2 := by
      apply le_trans _ hsum
      apply sum_le_sum
      intro v _
      rw [degree, degree, H.neighborFinset_eq_filter, (multi c).neighborFinset_eq_filter]
      exact le_rfl
    have hE (a b) (ha : H.Adj a b) (he : c a = c b) : ExceptionalAt H univ c a b :=
      (hbad a (mem_univ _) b (mem_univ _) ha he).2 hb hloss
    obtain ⟨x,u,v,_,_,_,_,_,huv,hcx,hcu,hne,h3,h2,_,_,hyu,hzv,_⟩ := hE y z hyz he'
    change part c (c x) = 3 at h3
    change part c (c u) = 2 at h2
    have hs (i) : part c i = 2 ∨ part c i = 3 := by
      have := hb (c x) i
      have := hb i (c u)
      omega
    have h2' : part c (c v) = 2 := by rw [← hcu, h2]
    have hu := drop_one H c hin h2 (by rw [← hcx]; exact hne) hyu
    have hv := drop_one H c hin h2' (by rw [← he', ← hcx, ← hcu]; exact hne) hzv
    refine ⟨hs, ⟨c x, h3⟩, ⟨c u, h2⟩, ?_, lost_four H c hE hyz he'⟩
    intro w
    simpa only [Fintype.card_fin] using floor_degree H c hs hdom hsum huv hu hv h2 h2' w

end RunnerUp
