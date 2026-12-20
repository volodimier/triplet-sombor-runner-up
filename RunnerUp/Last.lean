module

public import RunnerUp.Move
public import Turan.Transfer

@[expose] public section

/-!
# The last transfer before balance

A transfer from a part to another at least two vertices smaller lowers
the sum of squared sizes. Stop one step before reaching balance, keeping
track of both the number of connected triples and their squared weights.
-/

namespace RunnerUp
open TSO Finset

variable {n r : ℕ}

private theorem step_drop (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) (h : part c j + 2 ≤ part c i) :
    ∑ k, (part (recolor c x j) k)^2 < ∑ k, (part c k)^2 := by
  have he := move_sum c x i j hx hij (fun a => (a : ℝ)^2)
  have hc : (part c j : ℝ) + 2 ≤ part c i := by exact_mod_cast h
  rw [Nat.cast_sub (show 1 ≤ part c i by omega), Nat.cast_add, Nat.cast_one] at he
  have hh : (∑ k, (part (recolor c x j) k : ℝ)^2) < ∑ k, (part c k : ℝ)^2 := by
    linarith
  exact_mod_cast hh

/-- A balancing transfer between two classes increases the second moment
by at least three halves of the total number of unordered triples. -/
theorem step_gain (hn : 3 ≤ n) (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) (h : part c j + 2 ≤ part c i) :
    m (multi c) ≤ m (multi (recolor c x j)) ∧
    Q (multi c) + 3*N n/2 ≤ Q (multi (recolor c x j)) := by
  have ht := sum_le_sum_of_subset (f := part c) (subset_univ {i,j})
  rw [sum_pair hij, sum_part, Fintype.card_fin] at ht
  obtain ⟨hm, hq⟩ := transfer hn h ht
  have moments (a : Fin n → Fin r) :
      3 * m (multi a) = ∑ k, termM n (part a k) ∧
      Q (multi a) = ∑ k, termQ n (part a k) := by
    rw [(counts_multi a).1, (counts_multi a).2, (multi_caps a).1,
      (multi_caps a).2, Fintype.card_fin]
    exact ⟨rfl, rfl⟩
  obtain ⟨hm₀, hq₀⟩ := moments c
  obtain ⟨hm₁, hq₁⟩ := moments (recolor c x j)
  constructor
  · linarith only [hm, hm₀, hm₁, move_sum c x i j hx hij (termM n)]
  · linarith only [hq, hq₀, hq₁, move_sum c x i j hx hij (termQ n)]

/-- An unbalanced partition either comes from a single move away from
balance, or passes through such a partition after at least one improvement.
In both cases the number of connected triples cannot decrease. -/
theorem last_step (hn : 4 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    (c : Fin n → Fin r) (hu : ¬ Balanced (part c)) :
    ∃ (b : Fin n → Fin r) (x : Fin n) (i j : Fin r),
      Balanced (part b) ∧ b x = i ∧ i ≠ j ∧ part b i ≤ part b j ∧
      m (multi c) ≤ m (multi (recolor b x j)) ∧
      (c = recolor b x j ∨ Q (multi c) + 3*N n/2 ≤ Q (multi (recolor b x j))) := by
  obtain ⟨i, hi⟩ := not_forall.mp hu
  obtain ⟨j, hj⟩ := not_forall.mp hi
  have hij : i ≠ j := by intro h; rw [h] at hj; omega
  have h : part c j + 2 ≤ part c i := by omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < part c i by omega)
  have hxi : c x = i := (mem_filter.mp hx).2
  let a := recolor c x j
  by_cases ha : Balanced (part a)
  · have undo : c = recolor a x i := by
      funext v
      by_cases hv : v = x <;> simp [hv, recolor, a, hxi]
    refine ⟨a, x, j, i, ha, by simp [a, recolor], hij.symm, ?_, ?_, Or.inl undo⟩
    · obtain ⟨hi', hj', _⟩ := recolor_parts c x i j hxi hij
      unfold a
      omega
    · rw [← undo]
  · have hdrop : ∑ k, (part a k)^2 < ∑ k, (part c k)^2 := step_drop c x i j hxi hij h
    obtain ⟨b, y, k, l, hb, hy, hkl, hs, hm, hq⟩ := last_step hn hr hrn a ha
    obtain ⟨hm', hq'⟩ := step_gain (by omega) c x i j hxi hij h
    refine ⟨b, y, k, l, hb, hy, hkl, hs, hm'.trans hm, Or.inr ?_⟩
    refine le_trans hq' ?_
    change Q (multi a) ≤ _
    rcases hq with he | hq
    · rw [he]
    · have h₀ : (2 : ℝ) ≤ n := by exact_mod_cast hr.trans hrn
      have hn₁ : 0 ≤ (n : ℝ) - 1 := by linarith
      have hn₂ : 0 ≤ (n : ℝ) - 2 := by linarith
      exact le_trans (le_add_of_nonneg_right (by unfold N; positivity)) hq
termination_by ∑ k, (part c k)^2

end RunnerUp
