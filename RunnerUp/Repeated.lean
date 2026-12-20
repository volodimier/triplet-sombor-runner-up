module

public import RunnerUp.Move
public import RunnerUp.Midpoint
public import RunnerUp.Radius

/-!
# Sharp lower bound for either repeated-size move

The sign comparison deciding which of the two moves is better is unnecessary
for this bound. Both moves lose strictly more than the proposed coefficient
times n(n-2). No conclusion on arbitrary competitors is assumed here.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO TripletTuran

private theorem repeated_margin (n p d : ℝ) (hp : 2 ≤ p)
    (hsize : 3*p ≤ n+1) (hl : n-p-1/2 ≤ d) (hu : d ≤ n-p+1/2) :
    0 < Sharp.M n p p + 3*d^2*(p-1) - 3/4*Sharp.N n - 4/3*d*n*(n-2) := by
  have ha := Sharp.repeated n p hp (by linarith)
  dsimp only at ha
  have hs : (n-p-1/2)^2 ≤ d^2 := pow_le_pow_left₀ (by linarith) hl 2
  have hb : (n-p-1/2)^2*(p-1) ≤ d^2*(p-1) :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  have hc : d*n*(n-2) ≤ (n-p+1/2)*n*(n-2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by linarith)) (by linarith)
  linarith only [ha, hb, hc]

/-- Every transfer between equal classes of a balanced partition with at
least three classes satisfies the stronger bound, even if a class vanishes. -/
theorem equal_margin {n r p : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (c : Fin n → Fin r) (hb : Balanced (part c)) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) (hi : part c i = p) (hj : part c j = p) :
    ∃ d : ℝ, 0 < d ∧ 0 < Q (multi c) - Q (multi (recolor c x j)) +
      3*d^2*(m (multi c) - m (multi (recolor c x j))) -
      dev (multi c) d - 4/3*d*n*((n:ℝ)-2) := by
  obtain ⟨hp, hsize, d, hd, hl, hu, he, h⟩ := center c i j hij hn hr hrn hb hi hj
  refine ⟨d, by linarith, ?_⟩
  have ha := dev_bound (multi c) d (by omega) hd h
  rw [move_m c x i j hx hij, move_Q c x i j hx hij, hi, hj]
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hmargin :
      0 < Sharp.M n p p + 3*d^2*((p:ℝ)-1) - 3/4*Sharp.N n - 4/3*d*n*((n:ℝ)-2) := by
    rcases eq_or_lt_of_le hp with hp | hp
    · rw [he hp.symm, ← hp]
      norm_num
      linarith only [Sharp.singleton n hn']
    · apply repeated_margin _ _ _ _ _ hl hu
      · exact_mod_cast (show 2 ≤ p by omega)
      · exact_mod_cast hsize
  linarith only [hmargin, ha]

end RunnerUp
