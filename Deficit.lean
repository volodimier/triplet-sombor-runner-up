module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Polynomial margins for the triplet runner-up estimates

We work over the reals to avoid truncated subtraction. These lemmas establish
the scalar inequalities used in the squared-weight comparison. They make no
graph-theoretic assumptions beyond the stated bounds on the parameters.
-/

@[expose] public section
noncomputable section
namespace RunnerUp.Deficit

/-- Number of triples and the incidence bound at degree d. -/
def N (n : ℝ) : ℝ := n * (n - 1) * (n - 2) / 6

def f (n d : ℝ) : ℝ := d * (2*n - 3 - d) / 2

/-- Squared-weight contribution of a part of size a in a complete multipartite graph. -/
def P (n a : ℝ) : ℝ := a * f n (n-a) * (n-a)^2

/-- Loss in squared weight when two parts p,p change to p−1,p+1. -/
def M (n p : ℝ) : ℝ := 2 * P n p - P n (p-1) - P n (p+1)

/-- Lower bound on the loss from four clipped degree units. -/
def L (n δ : ℝ) : ℝ := 4 * ((2*δ - 2) * f n δ + (δ-2)^2 * (n-δ-2))

set_option maxHeartbeats 1500000 in
/-- The selected parts have size p, and at least one other part has size p+1. -/
theorem clip_small_pair {n p : ℝ} (hp : 2 ≤ p) (hn : 3*p + 1 ≤ n) :
    0 < 4 * (L n (n-p-1) - M n p - 3 * N n / 2) := by
  let u := p - 2
  let v := n - (3*p + 1)
  have hu : 0 ≤ u := sub_nonneg.mpr hp
  have hv : 0 ≤ v := sub_nonneg.mpr hn
  calc
    0 < 181*u^3 + 189*u^2*v + 606*u^2 + 63*u*v^2 + 432*u*v + 519*u +
        7*v^3 + 90*v^2 + 245*v + 46 := by positivity
    _ = _ := by unfold L M N P f u v; ring

set_option maxHeartbeats 1500000 in
/-- The selected parts have largest size p, with at most one smaller part. -/
theorem clip_large_pair {n p : ℝ} (hp : 2 ≤ p) (hn : 3*p - 1 ≤ n) :
    0 < 4 * (L n (n-p) - M n p - 3 * N n / 2) := by
  let u := p - 2
  let v := n - (3*p - 1)
  have hu : 0 ≤ u := sub_nonneg.mpr hp
  have hv : 0 ≤ v := sub_nonneg.mpr hn
  calc
    0 < 181*u^3 + 189*u^2*v + 420*u^2 + 63*u*v^2 + 276*u*v + 339*u +
        7*v^3 + 48*v^2 + 113*v + 84 := by positivity
    _ = _ := by unfold L M N P f u v; ring

/-! ## Triangle-free estimates

Here the balanced sides have sizes q and n−q, and the proposed second
graph has sides q−1 and n−q+1. -/

/-- Connected triple count of the proposed second graph. -/
def mSecond (n q : ℝ) : ℝ := (n-2) * (q-1) * (n-q+1) / 2

/-- Squared-weight loss from the balanced to the proposed second graph. -/
def bipM (n q : ℝ) : ℝ :=
  P n q + P n (n-q) - P n (q-1) - P n (n-q+1)

/-- Squared-weight loss on deleting one edge of the balanced graph.
First lower the endpoint degrees on all incident triples. Then remove the
n−2 triples through both endpoints, accounting also for the third vertex. -/
def R (n q : ℝ) : ℝ :=
  let b := n-q
  f n b * (2*b-1) + f n q * (2*q-1) + (n-2) * ((q-1)^2 + (b-1)^2) +
    (q-1)*b^2 + (b-1)*q^2

/-- Two lost degree units under the proposed second graph as majorant. -/
def twoUnits (n q : ℝ) : ℝ := 2 * (q-1) * f n (q-1)

/-- Subtract the midpoint penalty bound and clear denominators. -/
def margin (n q cost : ℝ) : ℝ := 8 * (cost - 3 * mSecond n q / 4)

theorem bip_even_units {q : ℝ} (hq : 3 ≤ q) :
    0 < margin (2*q) q (twoUnits (2*q) q) := by
  let u := q-3
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  calc
    0 < 18*u^3 + 104*u^2 + 200*u + 128 := by positivity
    _ = _ := by unfold margin mSecond twoUnits f u; ring

theorem bip_odd_units {q : ℝ} (hq : 3 ≤ q) :
    0 < margin (2*q+1) q (twoUnits (2*q+1) q) := by
  let u := q-3
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  calc
    0 < 18*u^3 + 111*u^2 + 219*u + 138 := by positivity
    _ = _ := by unfold margin mSecond twoUnits f u; ring

set_option maxHeartbeats 800000 in
theorem bip_even_deletion {q : ℝ} (hq : 3 ≤ q) :
    0 < margin (2*q) q (R (2*q) q - bipM (2*q) q) := by
  let u := q-3
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  calc
    0 < 74*u^3 + 488*u^2 + 1048*u + 736 := by positivity
    _ = _ := by unfold margin mSecond R bipM P f u; ring

set_option maxHeartbeats 800000 in
theorem bip_odd_deletion {q : ℝ} (hq : 3 ≤ q) :
    0 < margin (2*q+1) q (R (2*q+1) q - bipM (2*q+1) q) := by
  let u := q-3
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  calc
    0 < 58*u^3 + 431*u^2 + 987*u + 714 := by positivity
    _ = _ := by unfold margin mSecond R bipM P f u; ring

set_option maxHeartbeats 800000 in
theorem bip_even_clip {q : ℝ} (hq : 3 ≤ q) :
    0 < margin (2*q) q (L (2*q) q - bipM (2*q) q) := by
  let u := q-3
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  calc
    0 < 106*u^3 + 576*u^2 + 1072*u + 656 := by positivity
    _ = _ := by unfold margin mSecond L bipM P f u; ring

set_option maxHeartbeats 800000 in
theorem bip_odd_clip {q : ℝ} (hq : 3 ≤ q) :
    0 < margin (2*q+1) q (L (2*q+1) q - bipM (2*q+1) q) := by
  let u := q-3
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  calc
    0 < 90*u^3 + 471*u^2 + 635*u + 58 := by positivity
    _ = _ := by unfold margin mSecond L bipM P f u; ring

end RunnerUp.Deficit
