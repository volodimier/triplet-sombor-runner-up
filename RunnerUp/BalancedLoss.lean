module

public import RunnerUp.Midpoint
public import RunnerUp.Unit
public import RunnerUp.Deletion
public import Turan.Counts
public import Turan.Model

/-!
# Strict gap under a balanced degree majorant

The difference in the two degree sums is even. When two different
vertices have smaller degree, we charge at least one unit at each.
When only one vertex has smaller degree, the vertex deletion argument
puts it at the upper degree, where we can charge two units at once.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset

variable {n r : ℕ}

private theorem sum_charge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℝ) :
    (∑ v, charge n d (G.degree v)) = capQ G + d^2 * capM G := by
  unfold capQ capM
  rw [Fintype.card_fin, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by unfold charge; ring

/-- If all other degrees agree, the positive deficit at one vertex is even. -/
private theorem two_units (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (v : Fin n) (hv : G.degree v < H.degree v)
    (heq : ∀ w, w ≠ v → G.degree w = H.degree w) :
    G.degree v + 2 ≤ H.degree v := by
  have hsum : ∑ w ∈ univ.erase v, G.degree w = ∑ w ∈ univ.erase v, H.degree w :=
    sum_congr rfl fun w hw => heq w (mem_erase.mp hw).1
  have hG := sum_erase_add univ (fun w => G.degree w) (mem_univ v)
  have hH := sum_erase_add univ (fun w => H.degree w) (mem_univ v)
  rw [G.sum_degrees_eq_twice_card_edges] at hG
  rw [H.sum_degrees_eq_twice_card_edges] at hH
  omega

private theorem total_loss {a : ℕ} (hn : 4 ≤ n) (ha : n ≤ 2*a+1) (ha' : a+2 ≤ n)
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hd : ∀ v, a ≤ H.degree v ∧ H.degree v ≤ a+1)
    (hdom : ∀ w, G.degree w ≤ H.degree w)
    (v : Fin n) (hv : G.degree v < H.degree v)
    (hother : H.degree v = a → ∃ w, w ≠ v ∧ G.degree w < H.degree w) :
    cost n a < ∑ w, (charge n ((a:ℝ)+1/2) (H.degree w) -
      charge n ((a:ℝ)+1/2) (G.degree w)) := by
  let d := (a:ℝ)+1/2
  let L := fun w => charge n d (H.degree w) - charge n d (G.degree w)
  have hdeg (w) : H.degree w < n := by have := hd w; omega
  have hnn (w) : 0 ≤ L w :=
    sub_nonneg.mpr (charge_mono d (hdom w) (hdeg w))
  change cost n a < ∑ w, L w
  by_cases h : ∃ w, w ≠ v ∧ G.degree w < H.degree w
  · obtain ⟨w, hwv, hw⟩ := h
    have single (u) (hu : G.degree u < H.degree u) : cost n a < 2 * L u := by
      have h₁ := two_singles hn ha ha' (hd u).1 (hd u).2
      have h₂ := charge_mono (n := n) d (show G.degree u ≤ H.degree u-1 by omega)
        (by have := hdeg u; omega)
      unfold L
      dsimp [d] at h₂ ⊢
      linarith only [h₁, h₂]
    have hsum := sum_le_sum_of_subset_of_nonneg (f := L) (subset_univ {w,v})
      (fun z _ _ => hnn z)
    rw [sum_pair hwv] at hsum
    linarith only [single v hv, single w hw, hsum]
  · have hhigh : H.degree v = a+1 := by
      have := hd v
      have := mt hother h
      omega
    have heq (w) (hw : w ≠ v) : G.degree w = H.degree w :=
      (hdom w).eq_or_lt.resolve_right (fun hlt => h ⟨w, hw, hlt⟩)
    have htwo := two_units G H v hv heq
    have hsmall := charge_mono (n := n) d (show G.degree v ≤ a-1 by omega) (by omega)
    have hsum := sum_le_sum_of_subset_of_nonneg (f := L) (subset_univ {v})
      (fun z _ _ => hnn z)
    rw [sum_singleton] at hsum
    apply lt_of_lt_of_le _ hsum
    unfold L
    rw [hhigh]
    exact lt_of_lt_of_le (double_high hn ha ha') (sub_le_sub_left hsmall _)

/-- A strict loss of degree anywhere under a balanced complete multipartite
majorant forces a strictly positive margin at a suitable center. -/
theorem balanced_loss {n r : ℕ} (hn : 4 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : G.CliqueFree (r+1))
    (c : Fin n → Fin r) (hb : Balanced (part c))
    (hdom : ∀ w, G.degree w ≤ (multi c).degree w)
    (hloss : ∃ v, G.degree v < (multi c).degree v) :
    ∃ d : ℝ, 0 < d ∧ 0 < Q (multi c) - Q G + 3*d^2*(m (multi c) - m G) -
      dev (multi c) d + dev G d - 4/3*d*n*((n:ℝ)-2) := by
  obtain ⟨v,hv⟩ := hloss
  obtain ⟨u, _, hu⟩ := exists_min_image univ (fun w => (multi c).degree w) ⟨v, mem_univ v⟩
  let a := min ((multi c).degree u) (n-2)
  have ha : n ≤ 2*a+1 := by
    have h := multi_degree_lower c hr hb u
    rw [Fintype.card_fin] at h
    unfold a
    omega
  have ha' : a+2 ≤ n := by unfold a; omega
  have hdeg (w) : a ≤ (multi c).degree w ∧ (multi c).degree w ≤ a+1 := by
    have h₁ := hu w (mem_univ w)
    have h₂ := degrees_balanced c hb w u
    have h₃ := (multi c).degree_lt_card_verts w
    rw [Fintype.card_fin] at h₃
    unfold a
    omega
  have hother (h : (multi c).degree v = a) :
      ∃ w, w ≠ v ∧ G.degree w < (multi c).degree w :=
    other_loss hr hrn G hf c hb hdom v hv (fun w => h.le.trans (hdeg w).1)
  have htotal := total_loss hn ha ha' G (multi c) hdeg hdom v hv hother
  rw [sum_sub_distrib, sum_charge, sum_charge] at htotal
  let d := (a:ℝ)+1/2
  have hd : 1/2 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α := ℝ) a]
  have hinterval (w) :
      d-1/2 ≤ ((multi c).degree w : ℝ) ∧ ((multi c).degree w : ℝ) ≤ d+1/2 := by
    have h₁ : (a:ℝ) ≤ (multi c).degree w := by exact_mod_cast (hdeg w).1
    have h₂ : ((multi c).degree w : ℝ) ≤ a+1 := by exact_mod_cast (hdeg w).2
    unfold d
    constructor <;> linarith only [h₁, h₂]
  have hdev := dev_bound (multi c) d (by omega) hd hinterval
  have hnn := dev_nonneg G d
  obtain ⟨hm,hq⟩ := counts_le G
  obtain ⟨hm',hq'⟩ := counts_multi c
  have hmG := mul_le_mul_of_nonneg_left hm (sq_nonneg d)
  have hmH := congrArg (fun z => d^2 * z) hm'
  refine ⟨d, by linarith only [hd], ?_⟩
  unfold cost at htotal
  dsimp only [d] at hdev hnn hmG hmH ⊢
  linarith only [htotal, hdev, hnn, hmG, hmH, hq, hq']

end RunnerUp
