module

public import RunnerUp.BipDev
public import RunnerUp.MoveIso
public import RunnerUp.Strict
public import Deficit

/-!
# Margins for the two-part runner-up

All polynomials here use q = floor(n/2). We include the small orders in
the same comparison whenever possible.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset Deficit

variable {n : ℕ}

theorem bip_caps (c : Fin n → Fin 2) (i j : Fin 2) (hij : i ≠ j) :
    Q (multi c) = Deficit.P n (part c i) + Deficit.P n (part c j) ∧
    (multi c).edgeFinset.card = part c i * part c j := by
  have hs := bip_parts c i j hij
  have hu : (univ : Finset (Fin 2)) = {i,j} := by
    ext k
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    omega
  constructor
  · rw [(counts_multi c).2, (multi_caps c).2, Fintype.card_fin, hu, sum_pair hij]
    unfold termQ termM TSO.f Deficit.P Deficit.f
    rw [Nat.cast_sub (show part c i ≤ n by omega), Nat.cast_sub (show part c j ≤ n by omega)]
  · have he := congrArg (Nat.cast : ℕ → ℝ) (multi c).sum_degrees_eq_twice_card_edges
    push_cast at he
    rw [multi_degree_sum, Fintype.card_fin, hu, sum_pair hij,
      show n - part c i = part c j by omega,
      show n - part c j = part c i by omega] at he
    have hh : ((multi c).edgeFinset.card:ℝ) = (part c i:ℝ) * part c j := by linarith
    exact_mod_cast hh

theorem bip_ordered (c : Fin n → Fin 2) (hb : Balanced (part c)) :
    ∃ i j, i ≠ j ∧ part c i = n/2 ∧ part c j = n-n/2 := by
  rcases le_total (part c 0) (part c 1) with h | h
  · exact ⟨0, 1, by decide, two_sizes c 0 1 hb (by decide) h⟩
  · exact ⟨1, 0, by decide, two_sizes c 1 0 hb (by decide) h⟩

theorem bip_second_count (hn : 4 ≤ n) (c : Fin n → Fin 2) (i j : Fin 2)
    (hij : i ≠ j) (hi : part c i = n/2-1) (hj : part c j = n-n/2+1) :
    m (multi c) = mSecond n (n/2 : ℕ) := by
  rw [bip_m c i j hij, hi, hj, Nat.cast_add, Nat.cast_sub (show n/2 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ n/2 by omega), Nat.cast_one, mSecond]

theorem bip_Q_diff (hn : 4 ≤ n) (b c : Fin n → Fin 2) (hb : Balanced (part b))
    (i j : Fin 2) (hij : i ≠ j) (hi : part c i = n/2-1) (hj : part c j = n-n/2+1) :
    Q (multi b) - Q (multi c) = bipM n (n/2 : ℕ) := by
  obtain ⟨k,l,hkl,hk,hl⟩ := bip_ordered b hb
  rw [(bip_caps b k l hkl).1, (bip_caps c i j hij).1, hk, hl, hi, hj, Nat.cast_add,
    Nat.cast_sub (show n/2 ≤ n by omega), Nat.cast_sub (show 1 ≤ n/2 by omega),
    Nat.cast_one, bipM]
  ring

private theorem parity_cast (n : ℕ) :
    (n:ℝ) = 2*((n/2:ℕ):ℝ) ∨ (n:ℝ) = 2*((n/2:ℕ):ℝ)+1 := by
  exact_mod_cast (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega)

theorem bip_unit_margin (hn : 4 ≤ n) :
    3*mSecond n (n/2:ℕ)/4 < twoUnits n (n/2:ℕ) := by
  by_cases h : 6 ≤ n
  · have hq : (3:ℝ) ≤ (n/2:ℕ) := by exact_mod_cast (show 3 ≤ n/2 by omega)
    rcases parity_cast n with he | he
    · rw [he]; have := bip_even_units hq; unfold margin at this; linarith
    · rw [he]; have := bip_odd_units hq; unfold margin at this; linarith
  interval_cases n <;> norm_num [mSecond, twoUnits, Deficit.f]

theorem bip_delete_margin (hn : 4 ≤ n) :
    3*mSecond n (n/2:ℕ)/4 < R n (n/2:ℕ) - bipM n (n/2:ℕ) := by
  by_cases h : 6 ≤ n
  · have hq : (3:ℝ) ≤ (n/2:ℕ) := by exact_mod_cast (show 3 ≤ n/2 by omega)
    rcases parity_cast n with he | he
    · rw [he]; have := bip_even_deletion hq; unfold margin at this; linarith
    · rw [he]; have := bip_odd_deletion hq; unfold margin at this; linarith
  interval_cases n <;> norm_num [mSecond, R, Deficit.f, bipM, P]

theorem bip_clip_margin (hn : 6 ≤ n) :
    3*mSecond n (n/2:ℕ)/4 < L n (n/2:ℕ) - bipM n (n/2:ℕ) := by
  have hq : (3:ℝ) ≤ (n/2:ℕ) := by exact_mod_cast (show 3 ≤ n/2 by omega)
  rcases parity_cast n with he | he
  · rw [he]; have := bip_even_clip hq; unfold margin at this; linarith
  · rw [he]; have := bip_odd_clip hq; unfold margin at this; linarith

end RunnerUp
