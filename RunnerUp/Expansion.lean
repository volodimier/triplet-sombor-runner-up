module

public import RunnerUp.ScoreExpansion
public import RunnerUp.Moments
public import RunnerUp.Scalar

/-!
# Summing the expansion over all triples

For each offset vector, three power sums determine the main terms of
the expansion. The error bounds depend only on the first two power sums.
Both tails are kept separately because their constants differ.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open Finset TSO SimpleGraph

variable {n : ℕ}

private def tx (z : Fin n → ℝ) (s : Finset (Fin n)) := (∑ i ∈ s, z i)/3
private def tv (z : Fin n → ℝ) (s : Finset (Fin n)) := (∑ i ∈ s, (z i)^2)/3 - (tx z s)^2

private theorem sumdiv {α : Type} (s : Finset α) (f : α → ℝ) (d : ℝ) :
    ∑ i ∈ s, f i / d = (∑ i ∈ s, f i) / d := by
  simp only [div_eq_mul_inv, sum_mul]

private theorem tx_sum (z : Fin n → ℝ) :
    ∑ s ∈ univ.powersetCard 3, tx z s =
    ((n:ℝ)-1)*((n:ℝ)-2)*(∑ i, z i)/6 := by
  unfold tx
  rw [sumdiv, triple_first, card_univ, Fintype.card_fin]
  ring

private theorem tv_sum (z : Fin n → ℝ) :
    ∑ s ∈ univ.powersetCard 3, tv z s =
    ((n:ℝ)-2)*(n*(∑ i, (z i)^2)-(∑ i, z i)^2)/9 := by
  unfold tv tx
  simp only [sum_sub_distrib, div_pow, sumdiv, triple_first, triple_second, card_univ,
    Fintype.card_fin]
  ring

private theorem txv_sum (z : Fin n → ℝ) :
    ∑ s ∈ univ.powersetCard 3, tx z s * tv z s =
    ((n:ℝ)*((n:ℝ)-3)*(∑ i, (z i)^3) - (∑ i, z i)^3 +
      3*(∑ i, z i)*(∑ i, (z i)^2))/27 := by
  have he (s : Finset (Fin n)) : tx z s * tv z s =
      (∑ i ∈ s, z i)*(∑ i ∈ s, (z i)^2)/9 - (∑ i ∈ s, z i)^3/27 := by
    unfold tv tx
    ring
  simp only [he, sum_sub_distrib, sumdiv, triple_cross, triple_third, card_univ,
    Fintype.card_fin, show ∀ a : ℝ, a * a^2 = a^3 from fun a => by ring]
  ring

private theorem all_count (n : ℕ) :
    (((univ : Finset (Fin n)).powersetCard 3).card : ℝ) = N n := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  by_cases hn : 2 ≤ n
  · have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose n 3)
    norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_sub hn,
      Nat.cast_sub (show 1 ≤ n by omega)] at h
    unfold N
    linarith
  · interval_cases n <;> norm_num [N, Nat.choose]

private theorem triple_expansion (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : ℝ) (hH : 9 ≤ H) (z : Fin n → ℝ) (hz : ∀ i, z i = 2*(G.degree i : ℝ) - H)
    (ha : (∀ i, Scalar.small (z i)) ∨ (∀ i, Scalar.large (z i)))
    (s : Finset (Fin n)) (hs : s ∈ univ.powersetCard 3) :
    let x := tx z s
    let v := tv z s
    tripleWeight G s / Real.sqrt 3 =
      (H+x)/2 + v/(4*H) - x*v/(4*H^2) + Scalar.remainder H x v ∧
    -v/(4*(H-3)^3) ≤ Scalar.remainder H x v ∧
    Scalar.remainder H x v ≤ 49*v/(36*(H-3)^3) := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hs).2
  have hi : i ∉ ({j,k} : Finset (Fin n)) := by simp [hij,hik]
  have ha' : Scalar.allowed (z i) (z j) (z k) :=
    ha.imp (fun h => ⟨h i,h j,h k⟩) (fun h => ⟨h i,h j,h k⟩)
  simp only [hz] at ha'
  simp only [tx, tv, tripleWeight, sum_insert hi, sum_pair hjk, hz, ← add_assoc]
  exact Scalar.weight_expansion H _ _ _ hH ha'

/-- Aggregate the one-triple expansion and its one-sided error estimates. -/
theorem allScore_expansion (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H P₁ P₂ P₃ : ℝ) (hH : 9 ≤ H) (z : Fin n → ℝ)
    (hz : ∀ i, z i = 2*(G.degree i : ℝ) - H)
    (ha : (∀ i, Scalar.small (z i)) ∨ (∀ i, Scalar.large (z i)))
    (h₁ : ∑ i, z i = P₁) (h₂ : ∑ i, (z i)^2 = P₂) (h₃ : ∑ i, (z i)^3 = P₃) :
    scoreExpansion G H P₁ P₂ P₃ := by
  subst P₁ P₂ P₃
  have he := triple_expansion G H hH z hz ha
  have hH' : 0 < H := by linarith
  have hH'' : 0 < H-3 := by linarith
  refine ⟨∑ s ∈ univ.powersetCard 3, Scalar.remainder H (tx z s) (tv z s), ?_, ?_, ?_⟩
  · have hs := sum_congr (s₁ := (univ : Finset (Fin n)).powersetCard 3) rfl
      (fun s hs => (he s hs).1)
    rw [allScore, ← sumdiv, hs]
    simp only [sum_add_distrib, sum_sub_distrib, sumdiv, sum_const, nsmul_eq_mul, all_count,
      tx_sum, tv_sum, txv_sum]
    congr 1
    field_simp
    ring
  · have hl := sum_le_sum (s := (univ : Finset (Fin n)).powersetCard 3) (fun s hs =>
      (he s hs).2.1)
    refine le_trans (le_of_eq ?_) hl
    rw [sumdiv, sum_neg_distrib, tv_sum]
    field_simp
    ring
  · have hu := sum_le_sum (s := (univ : Finset (Fin n)).powersetCard 3) (fun s hs =>
      (he s hs).2.2)
    refine le_trans hu (le_of_eq ?_)
    rw [sumdiv, ← mul_sum, tv_sum]
    field_simp
    ring

end RunnerUp
