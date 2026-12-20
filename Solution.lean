module

public import RunnerUp.Classification
public import RunnerUp.Gap
public import RunnerUp.Three
public import RunnerUp.Witness
public import RunnerUp.Unrestricted

/-!
# Triplet Sombor runners-up and sharp uniform gaps

The classification is exported by the imported modules. The direct bounds
below are proved independently of it. Neither proof assumes a finite search.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open SimpleGraph TripletTuran

private theorem constants :
    (2 * Real.sqrt 3 - Real.sqrt 6) / 3 < 2 * Real.sqrt 3 / 9 ∧
    2 * Real.sqrt 3 - Real.sqrt 6 < Real.sqrt 6 := by
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hb := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hr : 4 * Real.sqrt 3 < 3 * Real.sqrt 6 := by
    by_contra! h
    have := pow_le_pow_left₀ (by positivity) h 2
    nlinarith
  constructor <;> linarith [Real.sqrt_nonneg 3]

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Every nonwinner from order four has a strict loss above the limiting
coefficient, for any finite type of vertex labels. -/
theorem strict_gap (r : ℕ) (hn : 4 ≤ Fintype.card V) (hr : 2 ≤ r)
    (hrn : r ≤ Fintype.card V) (hf : G.CliqueFree (r+1))
    (hne : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    2 * Real.sqrt 3 / 9 * Fintype.card V * ((Fintype.card V:ℝ)-2) <
      index (turanGraph (Fintype.card V) r) - index G := by
  let e := Iso.map (Fintype.equivFin V) G
  rw [index_iso G e]
  exact gap_four _ hn hr hrn (hf.comap e.symm.isContained) (fun ⟨i⟩ => hne ⟨i.comp e⟩)

private theorem labelled_uniform {n r : ℕ} (H : SimpleGraph (Fin n))
    (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) (hf : H.CliqueFree (r+1))
    (hne : ¬ Nonempty (H ≃g turanGraph n r)) :
    let a := (2 * Real.sqrt 3 - Real.sqrt 6) / 3 * n * ((n:ℝ)-2)
    let L := index (turanGraph n r) - index H
    a ≤ L ∧ (a = L ↔ n = 3 ∧ r = 3 ∧ Nonempty (H ≃g turanGraph 3 2)) := by
  dsimp only
  rcases hn.eq_or_lt with hn | hn
  · subst n
    rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
    · rw [(three_two_score H hf hne).2]
      push_cast
      exact ⟨by linarith [constants.2],
        iff_of_false (by linarith [constants.2]) (by simp)⟩
    · obtain ⟨ht, he⟩ := three_three H hne
      rw [triangle_index]
      push_cast
      refine ⟨by linarith, ?_⟩
      simp only [true_and, ← he]
      constructor <;> intro h <;> linarith
  · have h₁ : 0 < (n:ℝ) := by positivity
    have h₂ : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
    have hlt := (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right constants.1 h₁) h₂).trans
      (gap_four H hn hr hrn hf hne)
    exact ⟨hlt.le, iff_of_false hlt.ne (fun h => hn.ne h.1.symm)⟩

/-- Including order three gives a smaller sharp coefficient. Equality
requires the three-vertex path competing with the triangle, and conversely. -/
theorem uniform_gap (r : ℕ) (hn : 3 ≤ Fintype.card V) (hr : 2 ≤ r)
    (hrn : r ≤ Fintype.card V) (hf : G.CliqueFree (r+1))
    (hne : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    let n := Fintype.card V
    let a := (2 * Real.sqrt 3 - Real.sqrt 6) / 3 * n * ((n:ℝ)-2)
    let L := index (turanGraph n r) - index G
    a ≤ L ∧ (a = L ↔ n = 3 ∧ r = 3 ∧ Nonempty (G ≃g turanGraph 3 2)) := by
  let e := Iso.map (Fintype.equivFin V) G
  have h := labelled_uniform _ hn hr hrn (hf.comap e.symm.isContained)
    (fun ⟨i⟩ => hne ⟨i.comp e⟩)
  dsimp only at h ⊢
  rw [index_iso G e]
  refine ⟨h.1, h.2.trans (and_congr_right fun _ => and_congr_right fun _ => ?_)⟩
  exact ⟨fun ⟨i⟩ => ⟨i.comp e⟩, fun ⟨i⟩ => ⟨i.comp e.symm⟩⟩

end RunnerUp
