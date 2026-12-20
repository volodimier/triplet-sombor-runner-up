module

public import RunnerUp.EdgePair
public import RunnerUp.EdgeDegrees
public import RunnerUp.EdgeMargin
public import RunnerUp.LastPair
public import RunnerUp.Omitted
public import RunnerUp.Singleton
public import RunnerUp.Spread

/-!
# Comparing one missing edge with one move

The all-triple estimate uses the difference of the degree second moments.
The strictly greater omitted weight compensates for any possible gain.
Deleting the edge between singleton classes is itself a move.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r a b p : ℕ}

private theorem cast_cases
    (hs : (a=p ∧ b=p ∧ 2≤p ∧ 3*p≤n+1) ∨ (a+1=p ∧ b=p ∧ 2≤p ∧ 3*p≤n+1) ∨
      (a=p ∧ b=p+1 ∧ 1≤p ∧ 3*p+1≤n)) :
    ((a:ℝ)=p ∧ (b:ℝ)=p ∧ 2≤(p:ℝ) ∧ 3*(p:ℝ)-1≤n) ∨
    ((a:ℝ)=p-1 ∧ (b:ℝ)=p ∧ 2≤(p:ℝ) ∧ 3*(p:ℝ)-1≤n) ∨
    ((a:ℝ)=p ∧ (b:ℝ)=p+1 ∧ 1≤(p:ℝ) ∧ 3*(p:ℝ)+1≤n) := by
  rw [sub_le_iff_le_add, eq_sub_iff_add_eq]
  exact_mod_cast hs

private theorem edge_strict (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hb : Balanced (part c)) (hg : G ≤ multi c)
    (he : G.edgeFinset.card + 1 = (multi c).edgeFinset.card)
    (u v : Fin n) (huv : (multi c).Adj u v) (hmiss : ¬ G.Adj u v)
    (ha : part c (c u) = a) (hb' : part c (c v) = b) (hab : a ≤ b)
    (x : Fin n) (i j : Fin r) (hx : c x=i) (hij : i≠j)
    (hi : part c i=p) (hj : part c j=p)
    (hs : (a=p ∧ b=p ∧ 2≤p ∧ 3*p≤n+1) ∨ (a+1=p ∧ b=p ∧ 2≤p ∧ 3*p≤n+1) ∨
      (a=p ∧ b=p+1 ∧ 1≤p ∧ 3*p+1≤n)) :
    index G < index (multi (recolor c x j)) := by
  let C := multi (recolor c x j)
  have heq : G.edgeFinset.card = C.edgeFinset.card := by
    have hh := move_edges c x i j hx hij
    rw [hi, hj, sub_self, zero_add, ← he, Nat.cast_add, Nat.cast_one] at hh
    change _ = (multi (recolor c x j)).edgeFinset.card
    exact_mod_cast (show (G.edgeFinset.card:ℝ) = (multi (recolor c x j)).edgeFinset.card by
      linarith only [hh])
  have hg' (w : Fin n) :
      (n:ℝ)-b-1 ≤ G.degree w ∧ (G.degree w:ℝ) ≤ ((n:ℝ)-b-1)+2 := by
    have hd := deleted_degrees G c hg he u v huv hmiss w
    rw [multi_degree, Fintype.card_fin] at hd
    have h₁ := hb (c w) (c v)
    have h₂ := hb (c v) (c w)
    have hl : n ≤ G.degree w + b + 1 := by
      by_cases hw : w = u
      · subst w; simp [huv.ne] at hd; omega
      by_cases hw' : w = v
      · subst w; simp [hw] at hd; omega
      simp [hw,hw'] at hd
      omega
    have hu : G.degree w + b ≤ n+1 := by omega
    have hl' : (n:ℝ) ≤ (G.degree w:ℝ)+b+1 := by exact_mod_cast hl
    have hu' : (G.degree w:ℝ)+b ≤ n+1 := by exact_mod_cast hu
    constructor <;> linarith only [hl', hu']
  have hc' (w : Fin n) : (C.degree w:ℝ) ≤ (n:ℝ)-p+1 := by
    have hd := (pair_degrees hr hrn c x i j hb hx hij (hi.trans hj.symm)).2 w
    have hh : C.degree w + p ≤ n+1 := by unfold C; omega
    have hh' : (C.degree w:ℝ)+p ≤ n+1 := by exact_mod_cast hh
    linarith only [hh']
  have cases' := cast_cases hs
  have hpos : 0 < (n:ℝ)-b-1 := by rcases cases' with h|h|h <;> linarith
  have hle : (n:ℝ)-b-1 ≤ (n:ℝ)-p+1 := by rcases cases' with h|h|h <;> linarith
  have hsq := degree_square_delete G c x i j hx hij hi hj he hg u v huv hmiss
  rw [ha,hb'] at hsq
  have hsum := spread_bound (by omega) G C heq _ _ _ hpos hle hg' hc' hsq.le
  have hgap := hsum.trans_lt (edge_margin n a b p cases')
  have ho := omitted_edge G c hg he u v huv hmiss ha hb' hab
  have hc := omitted_move c x i j hx hij hi hj
  unfold C at hgap
  apply (div_lt_div_iff_of_pos_right (show (0:ℝ) < Real.sqrt 3 by positivity)).mp
  simp only [sub_div] at hgap ho hc
  linarith only [hgap, ho, hc]

theorem edge_alternative (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hb : Balanced (part c)) (hg : G ≤ multi c)
    (he : G.edgeFinset.card + 1 = (multi c).edgeFinset.card) :
    ∃ (x : Fin n) (i j : Fin r), c x=i ∧ i≠j ∧ part c i=part c j ∧
      (G = multi (recolor c x j) ∨ index G < index (multi (recolor c x j))) := by
  have h₀ : ¬ multi c ≤ G := by
    intro h
    have hh := card_le_card (edgeFinset_mono h)
    omega
  rw [le_iff_adj] at h₀
  push Not at h₀
  obtain ⟨u,v,huv,hmiss,hab⟩ :
      ∃ u v, (multi c).Adj u v ∧ ¬ G.Adj u v ∧ part c (c u) ≤ part c (c v) := by
    obtain ⟨u,v,h,h'⟩ := h₀
    rcases le_total (part c (c u)) (part c (c v)) with hle | hle
    · exact ⟨u,v,h,h',hle⟩
    · exact ⟨v,u,h.symm,fun h => h' h.symm,hle⟩
  by_cases hbig : 2 ≤ part c (c v)
  · obtain ⟨x,i,j,p,hx,hij,hi,hj,hs⟩ :=
      edge_pair hn hr hrn c hb (c u) (c v) huv rfl rfl hab hbig
    exact ⟨x,i,j,hx,hij,hi.trans hj.symm,Or.inr
      (edge_strict hn hr hrn G c hb hg he u v huv hmiss rfl rfl hab x i j hx hij hi hj hs)⟩
  · have hpos : 0 < part c (c u) := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact ⟨u,c u,c v,rfl,huv,by omega,Or.inl
      (singleton_delete G c hg he u v huv hmiss (by omega) (by omega))⟩

end RunnerUp
