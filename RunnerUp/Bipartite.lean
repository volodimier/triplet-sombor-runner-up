module

public import RunnerUp.BipStrict
public import RunnerUp.BipMissing
public import RunnerUp.RigidTwo
public import RunnerUp.Canonical

/-!
# The runner-up among all triangle-free graphs

For every n ≥ 4, move one vertex from the smaller balanced class
to the other class. The result is the unique second graph up to
isomorphism. The competitors include nonbipartite and disconnected graphs.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n : ℕ}

theorem bip_proper (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b c : Fin n → Fin 2) (hb : Balanced (part b)) (h : G < multi b)
    (i j : Fin 2) (hij : i ≠ j) (hi : part c i = n/2-1) (hj : part c j = n-n/2+1) :
    index G < index (multi c) := by
  obtain ⟨k,l,hkl,hk,hl⟩ := bip_ordered b hb
  obtain ⟨d,hpos,hdev⟩ := bip_dev c i j hij (by omega) (by omega) (by omega)
  have hm := bip_second_count hn c i j hij hi hj
  rw [hm] at hdev
  refine strict_compare G (multi c) d hpos ?_ ?_
  · apply (bip_m_missing G b h).trans
    rw [bip_m b k l hkl, hk, hl, Nat.cast_sub (show n/2 ≤ n by omega), hm, Deficit.mSecond]
    have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
    have hg : 0 ≤ 2*((n/2:ℕ):ℝ)+1-n :=
      sub_nonneg.mpr (by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega))
    linarith only [mul_nonneg hg (show 0 ≤ (n:ℝ)-2 by linarith)]
  · linarith only [hdev, bip_Q_missing hn G b hb h, bip_delete_margin hn,
      bip_Q_diff hn b c hb i j hij hi hj]

/-- Expressing the strict alternative as a bound with its equality case. -/
theorem characterize (G C : SimpleGraph (Fin n))
    (h : Nonempty (G ≃g C) ∨ index G < index C) :
    index G ≤ index C ∧ (index G = index C ↔ Nonempty (G ≃g C)) := by
  rcases h with he | hlt
  · have hs := index_iso G he.some
    exact ⟨hs.le, iff_of_true hs he⟩
  · exact ⟨hlt.le, ⟨fun h => (hlt.ne h).elim, fun e => index_iso G e.some⟩⟩

/-- This conclusion applies to every labeling of the proposed move. -/
theorem triangle_free_bound (hn : 4 ≤ n)
    (b : Fin n → Fin 2) (x : Fin n) (i j : Fin 2) (hb : Balanced (part b))
    (hx : b x = i) (hij : i ≠ j) (hi : part b i = n/2) (hj : part b j = n-n/2)
    (G : SimpleGraph (Fin n)) (hf : G.CliqueFree 3)
    (hne : ¬ Nonempty (G ≃g turanGraph n 2)) :
    let C := multi (recolor b x j)
    index G ≤ index C ∧ (index G = index C ↔ Nonempty (G ≃g C)) := by
  classical
  apply characterize
  obtain ⟨c,hd,hrig,hnear⟩ := dominate_two_rigid hn G hf
  by_cases hc : Balanced (part c)
  · right
    have hg : G ≠ multi c := by
      obtain ⟨v,hv⟩ := exists_loss (by decide : 0 < 2) G hf hne c hc hd
      exact fun he => hv.not_ge (degree_le_of_le he.ge)
    have he := rigid_edges G c hd hrig hg
    obtain ⟨hi',hj',_⟩ := recolor_parts b x i j hx hij
    rw [hi] at hi'
    rw [hj] at hj'
    by_cases h : n ≤ 5 ∨ G.edgeFinset.card + 1 = (multi c).edgeFinset.card
    · rcases hnear hc h with hsub | ⟨rfl,hsmall⟩
      · exact bip_proper hn G c _ hc (lt_of_le_of_ne hsub hg) i j hij hi' hj'
      · exact bip_five G hsmall _ i j hij hi' hj'
    · exact bip_many (by omega) G hf c _ hc hd (by omega) i j hij hi' hj'
  · obtain ⟨a,y,k,l,ha,hy,hkl,hk,hl,hor⟩ := bip_far hn G c hc hd hrig
    have e := move_iso a b y x k l i j ha hb hy hx hkl hij (hk.trans hi.symm) (hl.trans hj.symm)
    rcases hor with rfl | hlt
    · exact Or.inl e
    · exact Or.inr (hlt.trans_eq (index_iso _ e.some))

/-- Existence, admissibility and uniqueness of the runner-up for r = 2.
The two final part sizes are explicit in the conclusion. -/
theorem triangle_free_runner_up (hn : 4 ≤ n) :
    ∃ (c : Fin n → Fin 2) (i j : Fin 2), i ≠ j ∧
      part c i = n/2-1 ∧ part c j = n-n/2+1 ∧ (multi c).CliqueFree 3 ∧
      ¬ Nonempty (multi c ≃g turanGraph n 2) ∧
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ¬ Nonempty (G ≃g turanGraph n 2) →
        index G ≤ index (multi c) ∧ (index G = index (multi c) ↔ Nonempty (G ≃g multi c)) := by
  let b := colors n 2 (by decide)
  have hb : Balanced (part b) := colors_balanced n 2 _
  obtain ⟨i,j,hij,hi,hj⟩ := bip_ordered b hb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < part b i by omega)
  have hx' : b x = i := (mem_filter.mp hx).2
  obtain ⟨hi',hj',_⟩ := recolor_parts b x i j hx' hij
  refine ⟨recolor b x j,i,j,hij,by omega,by omega,multi_free _,?_,
    triangle_free_bound hn b x i j hb hx' hij hi hj⟩
  rintro ⟨e⟩
  have he := move_edges b x i j hx' hij
  rw [balanced_edge_count (by decide) b hb, e.card_edgeFinset_eq, sub_self] at he
  have hp : (part b i:ℝ) ≤ part b j := by exact_mod_cast (show part b i ≤ part b j by omega)
  linarith

end RunnerUp
