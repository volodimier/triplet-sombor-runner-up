module

public import RunnerUp.BipMargins
public import RunnerUp.BipCounts
public import RunnerUp.Clipping

/-!
# Strict comparisons for two colors
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n : ℕ}

private theorem half_bound (hn : 4 ≤ n) : 3*Deficit.mSecond n (n/2:ℕ)/4 < 3*N n/2 := by
  let a := ((n/2:ℕ):ℝ)
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : (a-1)*((n:ℝ)-a+1) ≤ (n:ℝ)^2/4 := by nlinarith [sq_nonneg (2*(a-1)-n)]
  have h : 0 < (n:ℝ)-2 := by linarith
  have hg : 0 < (n:ℝ)*(5*n-8) := mul_pos (by linarith) (by linarith)
  unfold Deficit.mSecond N
  unfold a at hh
  linarith only [mul_le_mul_of_nonneg_right hh h.le, mul_pos hg h]

theorem bip_far (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin 2) (hu : ¬ Balanced (part c)) (hd : ∀ v, G.degree v ≤ (multi c).degree v)
    (hrig : (∀ v, G.degree v = (multi c).degree v) → G = multi c) :
    ∃ (b : Fin n → Fin 2) (x : Fin n) (i j : Fin 2), Balanced (part b) ∧ b x = i ∧
      i ≠ j ∧ part b i = n/2 ∧ part b j = n-n/2 ∧
      (G = multi (recolor b x j) ∨ index G < index (multi (recolor b x j))) := by
  obtain ⟨b,x,i,j,hb,hx,hij,hp,hm,hq⟩ := last_step hn (by decide : 2 ≤ 2) (by omega) c hu
  obtain ⟨hi,hj⟩ := two_sizes b i j hb hij hp
  refine ⟨b,x,i,j,hb,hx,hij,hi,hj,?_⟩
  let C := recolor b x j
  obtain ⟨hi',hj',_⟩ := recolor_parts b x i j hx hij
  have hi'' : part C i = n/2 - 1 := hi'.trans (by rw [hi])
  have hj'' : part C j = n-n/2 + 1 := hj'.trans (by rw [hj])
  obtain ⟨d,hpos,hdev⟩ := bip_dev C i j hij (by omega) (by omega) (by omega)
  rw [bip_second_count hn C i j hij hi'' hj''] at hdev
  obtain ⟨hm₀,hq₀⟩ := dominated_moments G c hd
  by_cases h : G = multi C
  · exact Or.inl h
  right
  apply strict_compare G (multi C) d hpos (hm₀.trans hm)
  rcases hq with rfl | hq
  · have hmin (v : Fin n) : n/2-1 ≤ (multi C).degree v := by
      rw [multi_degree, Fintype.card_fin]
      rcases show C v = i ∨ C v = j by omega with hi₀ | hj₀
      · rw [hi₀]; omega
      · rw [hj₀]; omega
    have hl := degree_units G C hd (rigid_edges G C hd hrig h) _ (by omega) hmin
    apply (hdev.trans_lt (bip_unit_margin hn)).trans_le
    unfold Deficit.twoUnits Deficit.f
    unfold TSO.f at hl
    rwa [Nat.cast_sub (show 1 ≤ n/2 by omega), Nat.cast_one] at hl
  · apply (hdev.trans_lt (half_bound hn)).trans_le
    unfold C
    linarith only [hq,hq₀]

theorem bip_many (hn : 6 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hf : G.CliqueFree 3) (b c : Fin n → Fin 2) (hb : Balanced (part b))
    (hd : ∀ v, G.degree v ≤ (multi b).degree v)
    (he : G.edgeFinset.card + 2 ≤ (multi b).edgeFinset.card)
    (i j : Fin 2) (hij : i ≠ j) (hi : part c i = n/2-1) (hj : part c j = n-n/2+1) :
    index G < index (multi c) := by
  obtain ⟨k,l,hkl,hk,hl⟩ := bip_ordered b hb
  obtain ⟨d,hpos,hdev⟩ := bip_dev c i j hij (by omega) (by omega) (by omega)
  have hm := bip_second_count (by omega) c i j hij hi hj
  rw [hm] at hdev
  refine strict_compare G (multi c) d hpos ?_ ?_
  · apply (bip_m_le_edges G hf).trans
    rw [hm, Deficit.mSecond, mul_assoc]
    rw [(bip_caps b k l hkl).2, hk, hl] at he
    have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
    have he' : (G.edgeFinset.card:ℝ) + 2 ≤ ((n/2:ℕ):ℝ) * (n - ((n/2:ℕ):ℝ)) := by
      rw [← Nat.cast_sub (show n/2 ≤ n by omega)]
      exact_mod_cast he
    have hn'' : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ) + 1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    have hle : (G.edgeFinset.card:ℝ) ≤ (((n/2:ℕ):ℝ)-1)*(n-((n/2:ℕ):ℝ)+1) := by
      linarith
    linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ (n:ℝ)-2 by linarith)]
  · have hh (v : Fin n) : n/2 ≤ (multi b).degree v ∧ (multi b).degree v ≤ n/2+1 := by
      rw [multi_degree, Fintype.card_fin]
      rcases show b v = k ∨ b v = l by omega with h | h <;> rw [h] <;> omega
    have h₁ := clipped_loss (by decide : 0 < 2) G hf b hb hd he (by omega) (by omega) hh
    have h₂ := bip_Q_diff (by omega) b c hb i j hij hi hj
    linarith only [hdev,h₁,h₂,bip_clip_margin hn]

/-- At five vertices the exceptional case of maximum degree two has at
most five paths. The moved graph has six triples, all heavier. -/
theorem bip_five (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (h : ∀ v, G.degree v ≤ 2)
    (c : Fin 5 → Fin 2) (i j : Fin 2) (hij : i ≠ j)
    (hi : part c i = 1) (hj : part c j = 4) :
    index G < index (multi c) := by
  have hm : m G ≤ 5 := by
    refine (m_le_paths G).trans ?_
    have hp (v : Fin 5) : (G.degree v:ℝ) * (G.degree v - 1) / 2 ≤ 1 := by
      have := h v
      interval_cases G.degree v <;> norm_num
    simpa using sum_le_sum (s := univ) (fun v _ => hp v)
  have hq : Q G ≤ 12 * m G := by
    have hw (s : Finset (Fin 5)) (hs : s ∈ connectedTriples G) : tripleWeight G s ^2 ≤ 12 := by
      rw [tripleWeight, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      have hs' := ((mem_connectedTriples G).mp hs).1
      calc
        _ ≤ ∑ _v ∈ s, (2:ℝ)^2 := sum_le_sum fun v _ =>
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast h v) _
        _ = _ := by rw [sum_const, hs', nsmul_eq_mul]; norm_num
    simpa only [Q, m, sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum hw
  obtain ⟨d,hd,hdev⟩ := bip_dev c i j hij (by omega) (by omega) (by omega)
  have hc := bip_m c i j hij
  have hqc := (bip_caps c i j hij).1
  norm_num [hi, hj, Deficit.P, Deficit.f] at hc hqc
  exact strict_compare G _ d hd (by linarith) (by linarith)

end RunnerUp
