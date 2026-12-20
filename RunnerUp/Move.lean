module

public import Turan.Model
public import Turan.Counts
public import Sharp

/-!
# Exact moment losses for a single vertex move

Changing one colour and rebuilding the complete multipartite graph replaces
class sizes a, b by a−1, b+1. The identities hold even if a class disappears.
The differences are signed, so they also cover moves toward balance.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open Finset SimpleGraph TSO

variable {n r : ℕ}

/-- Assign vertex x to part j and leave all other colours unchanged. -/
def recolor (c : Fin n → Fin r) (x : Fin n) (j : Fin r) : Fin n → Fin r :=
  fun v => if v = x then j else c v

/-- Only the source and destination part sizes change. -/
theorem recolor_parts (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) :
    part (recolor c x j) i = part c i - 1 ∧
    part (recolor c x j) j = part c j + 1 ∧
    ∀ k, k ≠ i → k ≠ j → part (recolor c x j) k = part c k := by
  constructor
  · have e : univ.filter (fun v => recolor c x j v = i) =
        (univ.filter (fun v => c v = i)).erase x := by
      ext v
      rw [mem_filter]
      by_cases hv : v = x
      · subst v; simp [recolor, hij.symm]
      · simp [recolor, hv]
    unfold part
    rw [e, card_erase_of_mem (by simp [hx])]
  constructor
  · have e : univ.filter (fun v => recolor c x j v = j) =
        insert x (univ.filter (fun v => c v = j)) := by
      ext v
      rw [mem_filter]
      by_cases hv : v = x
      · subst v; simp [recolor]
      · simp [recolor, hv]
    unfold part
    rw [e, card_insert_of_notMem (by simp [hx, hij])]
  · intro k hki hkj
    unfold part
    congr 1
    ext v
    rw [mem_filter, mem_filter]
    by_cases hv : v = x
    · subst v; simp [recolor, hx, hki.symm, hkj.symm]
    · simp [recolor, hv]

/-- Every partwise sum changes by the four terms at the two affected colours. -/
theorem move_sum (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) (φ : ℕ → ℝ) :
    (∑ k, φ (part c k)) - (∑ k, φ (part (recolor c x j) k)) =
    φ (part c i) + φ (part c j) - φ (part c i - 1) - φ (part c j + 1) := by
  obtain ⟨hi, hj, hk⟩ := recolor_parts c x i j hx hij
  rw [← sum_sub_distrib]
  calc
    _ = ∑ k ∈ ({i,j} : Finset (Fin r)), (φ (part c k) - φ (part (recolor c x j) k)) := by
      symm
      apply sum_subset (subset_univ _)
      intro k _ h
      simp only [mem_insert, mem_singleton, not_or] at h
      rw [hk k h.1 h.2, sub_self]
    _ = _ := by rw [sum_pair hij, hi, hj]; ring

private lemma move_bounds (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) :
    1 ≤ part c i ∧ part c i ≤ n ∧ part c j + 1 ≤ n := by
  have ha : 0 < part c i := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have h := sum_le_sum_of_subset (f := part c) (subset_univ {i, j})
  rw [sum_pair hij, sum_part, Fintype.card_fin] at h
  omega

/-- Exact change in the number of connected induced triples. -/
theorem move_m (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) :
    m (multi c) - m (multi (recolor c x j)) =
      ((part c j : ℝ) - part c i + 1) * ((part c i : ℝ) + part c j - 2) / 2 := by
  obtain ⟨ha, hi, hj⟩ := move_bounds c x i j hx hij
  apply mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0)
  rw [mul_sub, (counts_multi c).1, (counts_multi (recolor c x j)).1,
    (multi_caps c).1, (multi_caps (recolor c x j)).1, Fintype.card_fin,
    move_sum c x i j hx hij (termM n)]
  unfold termM f
  push_cast [Nat.cast_sub hi, Nat.cast_sub hj, Nat.cast_sub ha,
    Nat.cast_sub (show part c j ≤ n by omega), Nat.cast_sub (show part c i - 1 ≤ n by omega)]
  ring

private lemma termQ_eq_P (a : ℕ) (ha : a ≤ n) : termQ n a = Sharp.P n a := by
  unfold termQ termM f Sharp.P
  rw [Nat.cast_sub ha]
  ring

/-- Exact change in the sum of squared triple weights, in the notation of Sharp. -/
theorem move_Q (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) :
    Q (multi c) - Q (multi (recolor c x j)) = Sharp.M n (part c i) (part c j) := by
  obtain ⟨ha, hi, hj⟩ := move_bounds c x i j hx hij
  rw [(counts_multi c).2, (counts_multi (recolor c x j)).2,
    (multi_caps c).2, (multi_caps (recolor c x j)).2, Fintype.card_fin,
    move_sum c x i j hx hij (termQ n), termQ_eq_P _ hi,
    termQ_eq_P (part c j) (by omega), termQ_eq_P (part c i - 1) (by omega),
    termQ_eq_P _ hj, Nat.cast_sub ha, Nat.cast_add, Nat.cast_one, Sharp.M]

private lemma twice_edges (c : Fin n → Fin r) :
    2 * ((multi c).edgeFinset.card : ℝ) =
    ∑ i, (part c i : ℝ) * ((n - part c i : ℕ) : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (multi c).sum_degrees_eq_twice_card_edges
  push_cast at h
  rw [← h, multi_degree_sum, Fintype.card_fin]

/-- A move from one part to an equally large part loses exactly one edge. -/
theorem move_edges (c : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hx : c x = i) (hij : i ≠ j) :
    ((multi c).edgeFinset.card : ℝ) - (multi (recolor c x j)).edgeFinset.card =
      (part c j : ℝ) - part c i + 1 := by
  obtain ⟨ha, hi, hj⟩ := move_bounds c x i j hx hij
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [mul_sub, twice_edges, twice_edges,
    move_sum c x i j hx hij (fun a => (a : ℝ) * ((n - a : ℕ) : ℝ))]
  push_cast [Nat.cast_sub hi, Nat.cast_sub hj, Nat.cast_sub ha,
    Nat.cast_sub (show part c j ≤ n by omega), Nat.cast_sub (show part c i - 1 ≤ n by omega)]
  ring

end RunnerUp
