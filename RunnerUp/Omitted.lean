module

public import RunnerUp.AllScore
public import RunnerUp.Move

/-!
# Disconnected triples in a complete multipartite graph

The omitted triples split into disjoint families, one for each color.
Their weights are constant within each family, so their total is an
explicit partwise polynomial. An equal-size transfer has a particularly
simple second difference.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open Finset TSO TripletTuran

variable {n r p : ℕ}

private def inside (b : Fin n → Fin r) (i : Fin r) :=
  (univ.filter (fun v => b v = i)).powersetCard 3

private lemma disjoint_inside (b : Fin n → Fin r) :
    (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (inside b) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro s hi hj
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hi
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #s by omega)
  exact hij ((mem_filter.mp (hsub hx)).2.symm.trans
    (mem_filter.mp ((mem_powersetCard.mp hj).1 hx)).2)

private lemma omitted_set (b : Fin n → Fin r) :
    (univ : Finset (Fin n)).powersetCard 3 \ connectedTriples (multi b) =
      univ.disjiUnion (inside b) (disjoint_inside b) := by
  ext s
  rw [mem_sdiff, mem_disjiUnion, mem_connectedTriples, mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, h⟩
    obtain ⟨x,y,z, _,_,_, rfl⟩ := card_eq_three.mp hc
    have hxy : b x = b y := by
      by_contra hxy
      apply h
      by_cases hxz : b x = b z
      · exact ⟨hc, y,x,z, Ne.symm hxy, by change b y ≠ b z; rw [← hxz]; exact Ne.symm hxy,
          insert_comm _ _ _⟩
      · exact ⟨hc, x,y,z, hxy, hxz, rfl⟩
    have hxz : b x = b z := by
      by_contra hxz
      apply h
      refine ⟨hc, z,x,y, Ne.symm hxz, ?_, ?_⟩
      · change b z ≠ b y
        rw [← hxy]
        exact Ne.symm hxz
      · rw [insert_comm z x, pair_comm z y]
    refine ⟨b x, mem_univ _, mem_powersetCard.mpr ⟨?_, hc⟩⟩
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rfl
    · exact hxy.symm
    · exact hxz.symm
  · rintro ⟨i, _, hs⟩
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
    refine ⟨⟨subset_univ _,hc⟩, ?_⟩
    rintro ⟨_, v,x,y, hv, _, rfl⟩
    exact hv ((mem_filter.mp (hsub (show v ∈ ({v,x,y} : Finset (Fin n)) by simp))).2.trans
      (mem_filter.mp (hsub (show x ∈ ({v,x,y} : Finset (Fin n)) by simp))).2.symm)

private lemma choose_three (a : ℕ) :
    (a.choose 3 : ℝ) = (a:ℝ) * (a-1:ℝ) * (a-2:ℝ) / 6 := by
  by_cases ha : 2 ≤ a
  · have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose a 3)
    norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_sub ha,
      Nat.cast_sub (show 1 ≤ a by omega)] at h
    linarith
  · interval_cases a <;> norm_num [Nat.choose]

/-- Each disconnected triple contained in a part of size a contributes
n−a after division by √3. -/
theorem omitted_multi (b : Fin n → Fin r) :
    (allScore (multi b) - index (multi b)) / Real.sqrt 3 =
      ∑ i, (part b i : ℝ) * ((part b i:ℝ)-1) * ((part b i:ℝ)-2) / 6 * ((n:ℝ) - part b i) := by
  have hsub : connectedTriples (multi b) ⊆ (univ : Finset (Fin n)).powersetCard 3 :=
    fun s hs => mem_powersetCard.mpr ⟨subset_univ _, ((mem_connectedTriples _).mp hs).1⟩
  rw [index_eq, allScore, tso, ← sum_sdiff_eq_sub hsub, omitted_set, sum_disjiUnion,
    div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hi : part b i ≤ n := by
    simpa only [part, card_univ, Fintype.card_fin] using
      card_le_univ (univ.filter (fun v => b v = i))
  have hs (s : Finset (Fin n)) (h : s ∈ inside b i) :
      tripleWeight (multi b) s = Real.sqrt 3 * ((n:ℝ) - part b i) := by
    obtain ⟨hsi, hc⟩ := mem_powersetCard.mp h
    unfold tripleWeight
    have hv (v) (hv : v ∈ s) :
        ((multi b).degree v : ℝ)^2 = ((n:ℝ)-part b i)^2 := by
      rw [multi_degree, (mem_filter.mp (hsi hv)).2, Fintype.card_fin, Nat.cast_sub hi]
    rw [sum_congr rfl hv, sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
      Real.sqrt_sq (sub_nonneg.mpr (by exact_mod_cast hi))]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, inside, card_powersetCard, choose_three]
  unfold part
  field_simp

/-- Increase in omitted weight from changing two equal parts to sizes
p−1 and p+1, in units of √3. -/
theorem omitted_move (b : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : b x = i) (hij : i ≠ j) (hi : part b i = p) (hj : part b j = p) :
    (allScore (multi (recolor b x j)) - index (multi (recolor b x j))) / Real.sqrt 3 -
      (allScore (multi b) - index (multi b))/Real.sqrt 3 =
        ((p:ℝ)-1)*((n:ℝ)-2*p+1) := by
  have hp : 1 ≤ p := by
    rw [← hi]
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  rw [omitted_multi, omitted_multi, ← neg_sub, move_sum b x i j hx hij
    (fun a => (a:ℝ) * ((a:ℝ)-1) * ((a:ℝ)-2) / 6 * ((n:ℝ)-a)), hi, hj, Nat.cast_sub hp]
  push_cast
  ring

end RunnerUp
