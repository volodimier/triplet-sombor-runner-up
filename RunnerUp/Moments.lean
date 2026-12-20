module

public import Turan.Basic

/-!
# Sampling triples without replacement

The second moment of a sum over a three-element subset has a diagonal
term and a term involving the square of the population sum. This formula
applies to arbitrary real labels, in particular centered squared degrees.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open Finset

variable {α : Type} [DecidableEq α]

/-- Separate the subsets that contain the new point from those that do not. -/
theorem sum_powerset_step {x : α} {s : Finset α} (hx : x ∉ s) (k : ℕ)
    (z : α → ℝ) (g : ℝ → ℝ) :
    ∑ t ∈ (insert x s).powersetCard (k+1), g (∑ i ∈ t, z i) =
    (∑ t ∈ s.powersetCard (k+1), g (∑ i ∈ t, z i)) +
    ∑ t ∈ s.powersetCard k, g (z x + ∑ i ∈ t, z i) := by
  have hn {t : Finset α} {j : ℕ} (ht : t ∈ s.powersetCard j) : x ∉ t :=
    fun h => hx ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert x)) := by
    refine disjoint_left.mpr ?_
    intro t ht hi
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    exact hn ht (mem_insert_self _ _)
  have hinj : Set.InjOn (insert x) (↑(s.powersetCard k) : Set (Finset α)) := by
    intro t ht u hu he
    simpa only [erase_insert (hn ht), erase_insert (hn hu)] using
      congrArg (fun w : Finset α => w.erase x) he
  rw [powersetCard_succ_insert hx, sum_union hd, sum_image hinj]
  exact congrArg (_ + ·) (sum_congr rfl fun t ht => by rw [sum_insert (hn ht)])

theorem pair_first (z : α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powersetCard 2, (∑ i ∈ t, z i) =
    ((s.card : ℝ)-1) * (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x s hx ih =>
    rw [sum_powerset_step hx 1 z (fun a => a), ih, powersetCard_one, sum_map, sum_insert hx,
      card_insert_of_notMem hx]
    simp only [Function.Embedding.coeFn_mk, sum_singleton, sum_add_distrib, sum_const, nsmul_eq_mul]
    push_cast
    ring

theorem pair_second (z : α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powersetCard 2, (∑ i ∈ t, z i)^2 =
    ((s.card : ℝ)-2) * (∑ i ∈ s, (z i)^2) + (∑ i ∈ s, z i)^2 := by
  induction s using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x s hx ih =>
    rw [sum_powerset_step hx 1 z (fun a => a^2), ih, powersetCard_one, sum_map, sum_insert hx,
      sum_insert hx, card_insert_of_notMem hx]
    simp only [Function.Embedding.coeFn_mk, sum_singleton, add_sq, sum_add_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum]
    push_cast
    ring

omit [DecidableEq α] in
private theorem card_pairs (s : Finset α) :
    ((s.powersetCard 2).card : ℝ) = (s.card:ℝ) * ((s.card:ℝ)-1)/2 := by
  rw [card_powersetCard]
  have e := congrArg (fun k : ℕ => (k : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose s.card 2)
  by_cases h : 1 ≤ s.card
  · norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_sub h] at e
    linarith
  · rw [show s.card = 0 by omega]
    norm_num

theorem triple_first (z : α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powersetCard 3, (∑ i ∈ t, z i) =
    ((s.card:ℝ)-1)*((s.card:ℝ)-2)/2 * (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x s hx ih =>
    rw [sum_powerset_step hx 2 z (fun a => a), ih, sum_add_distrib, sum_const, nsmul_eq_mul,
      card_pairs, pair_first, sum_insert hx, card_insert_of_notMem hx]
    push_cast
    ring

/-- Exact second moment, summed over all unordered triples. -/
theorem triple_second (z : α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powersetCard 3, (∑ i ∈ t, z i)^2 =
    ((s.card:ℝ)-2)*((s.card:ℝ)-3)/2 * (∑ i ∈ s, (z i)^2) +
      ((s.card:ℝ)-2)*(∑ i ∈ s, z i)^2 := by
  induction s using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x s hx ih =>
    rw [sum_powerset_step hx 2 z (fun a => a^2), ih, sum_insert hx,
      sum_insert hx, card_insert_of_notMem hx]
    simp only [add_sq, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, card_pairs,
      pair_second, pair_first]
    push_cast
    ring

private theorem add_cube (a b : ℝ) : (a+b)^3 = a^3 + 3*a^2*b + 3*a*b^2 + b^3 := by ring

/-- Cubic power sum over unordered pairs. -/
theorem pair_third (z : α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powersetCard 2, (∑ i ∈ t, z i)^3 =
    ((s.card : ℝ)-4) * (∑ i ∈ s, (z i)^3) + 3*(∑ i ∈ s, z i)*(∑ i ∈ s, (z i)^2) := by
  induction s using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x s hx ih =>
    rw [sum_powerset_step hx 1 z (fun a => a^3), ih, powersetCard_one, sum_map, sum_insert hx,
      sum_insert hx, sum_insert hx, card_insert_of_notMem hx]
    simp only [Function.Embedding.coeFn_mk, sum_singleton, add_cube, sum_add_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum]
    push_cast
    ring

/-- Cubic power sum over unordered triples. -/
theorem triple_third (z : α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powersetCard 3, (∑ i ∈ t, z i)^3 =
    ((s.card:ℝ)-3)*((s.card:ℝ)-6)/2 * (∑ i ∈ s, (z i)^3) +
      3*((s.card:ℝ)-3)*(∑ i ∈ s, z i)*(∑ i ∈ s, (z i)^2) + (∑ i ∈ s, z i)^3 := by
  induction s using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x s hx ih =>
    rw [sum_powerset_step hx 2 z (fun a => a^3), ih, sum_insert hx,
      sum_insert hx, sum_insert hx, card_insert_of_notMem hx]
    simp only [add_cube, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, card_pairs,
      pair_second, pair_first, pair_third]
    push_cast
    ring

/-- Polarization of the quadratic identity gives a mixed sum. -/
theorem triple_cross (z w : α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powersetCard 3, (∑ i ∈ t, z i)*(∑ i ∈ t, w i) =
    ((s.card:ℝ)-2)*((s.card:ℝ)-3)/2 * (∑ i ∈ s, z i*w i) +
      ((s.card:ℝ)-2)*(∑ i ∈ s, z i)*(∑ i ∈ s, w i) := by
  have h := triple_second (fun i => z i + w i) s
  simp only [sum_add_distrib, add_sq, mul_assoc, ← mul_sum, triple_second] at h
  linarith only [h]

end RunnerUp
