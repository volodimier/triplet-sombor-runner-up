module

public import Turan.Basic
public import Sharp

/-!
# Degree charges for a balanced comparison graph

At midpoint degree `s`, summing the charge bounds the squared weight
sum plus `3 s²` times the connected triple count. We estimate the cost
of a lost degree unit at either of the two balanced degrees.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO

/-- Per-vertex contribution to the upper bound at midpoint degree `s`. -/
def charge (n : ℕ) (s : ℝ) (x : ℕ) : ℝ := ((x : ℝ)^2 + s^2) * f n x

/-- Target loss after midpoint scaling, plus the deviation allowance. -/
def cost (n a : ℕ) : ℝ :=
  4 / 3 * ((a : ℝ) + 1 / 2) * n * ((n : ℝ) - 2) + 3 / 4 * Sharp.N n

theorem charge_mono {n x y : ℕ} (d : ℝ) (h : x ≤ y) (hy : y < n) :
    charge n d x ≤ charge n d y := by
  rcases h.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hx : (x : ℝ) + 1 ≤ y := by exact_mod_cast hxy
  have hn : (y : ℝ) + 1 ≤ n := by exact_mod_cast hy
  have hu : 0 ≤ (y : ℝ) - x := by linarith
  have hv : 0 ≤ 2 * (n : ℝ) - 3 - y - x := by linarith
  have hm : f n x ≤ f n y := by
    unfold f
    linarith only [mul_nonneg hu hv]
  have hp : 0 ≤ f n x := by
    have : 0 ≤ 2 * (n : ℝ) - 3 - x := by linarith
    unfold f
    positivity
  unfold charge
  exact mul_le_mul (add_le_add_left (pow_le_pow_left₀ (by positivity)
    (show (x : ℝ) ≤ y by exact_mod_cast hxy.le) 2) _) hm hp (by positivity)

/-- Each of the two possible degrees costs strictly more than half
the target when reduced by one. -/
theorem two_singles {n a x : ℕ} (hn : 4 ≤ n) (ha : n ≤ 2*a+1) (ha' : a+2 ≤ n)
    (hx : a ≤ x) (hx' : x ≤ a+1) :
    cost n a < 2 * (charge n ((a : ℝ)+1/2) x - charge n ((a : ℝ)+1/2) (x-1)) := by
  have ha2 : 2 ≤ a := by omega
  have hx1 : 1 ≤ x := by omega
  apply sub_pos.mp
  unfold cost charge f Sharp.N
  rw [Nat.cast_sub hx1, Nat.cast_one]
  -- In the interior, shift both slacks until all coefficients are positive.
  by_cases hn' : a + 3 ≤ n
  · let u : ℝ := n - (a : ℝ) - 3
    let v : ℝ := 2 * (a : ℝ) + 1 - n
    have hu : 0 ≤ u := by
      have hh : (a : ℝ) + 3 ≤ n := by exact_mod_cast hn'
      unfold u
      linarith
    have hv : 0 ≤ v := sub_nonneg.mpr (by exact_mod_cast ha)
    rcases show x = a ∨ x = a + 1 by omega with rfl | rfl
    · calc
        0 < (88*u^3 + 236*u^2*v + 296*u^2 + 158*u*v^2 + 640*u*v +
          250*u + 13*v^3 + 228*v^2 + 395*v + 36) / 24 := by positivity
        _ = _ := by unfold u v; ring
    · calc
        0 < (88*u^3 + 236*u^2*v + 536*u^2 + 158*u*v^2 + 832*u*v +
          1018*u + 13*v^3 + 180*v^2 + 587*v + 552) / 24 := by positivity
        _ = _ := by unfold u v; push_cast; ring
  -- On the boundary n = a+2, there is only one free variable.
  · have heq : n = a + 2 := by omega
    subst n
    let v : ℝ := (a : ℝ) - 2
    have hv : 0 ≤ v := sub_nonneg.mpr (by exact_mod_cast ha2)
    rcases show x = a ∨ x = a + 1 by omega with rfl | rfl
    · calc
        0 < (13*v^3 + 109*v^2 + 170*v + 68) / 24 := by positivity
        _ = _ := by unfold v; push_cast; ring
    · calc
        0 < (13*v^3 + 61*v^2 + 74*v + 8) / 24 := by positivity
        _ = _ := by unfold v; push_cast; ring

/-- A two-unit reduction from the larger degree sums the two one-unit losses. -/
theorem double_high {n a : ℕ} (hn : 4 ≤ n) (ha : n ≤ 2*a+1) (ha' : a+2 ≤ n) :
    cost n a < charge n ((a : ℝ)+1/2) (a+1) - charge n ((a : ℝ)+1/2) (a-1) := by
  have hl := two_singles (x := a) hn ha ha' le_rfl (by omega)
  have hh := two_singles (x := a+1) hn ha ha' (by omega) le_rfl
  rw [Nat.add_sub_cancel] at hh
  linarith only [hl, hh]

end RunnerUp
