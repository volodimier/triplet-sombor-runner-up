module

public import Turan.Index

/-!
# Sum of all triple weights
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open Finset TSO SimpleGraph

/-- The sum over all unordered triples, including disconnected ones.
It depends only on the multiset of degrees. -/
def allScore {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard 3, tripleWeight G s

end RunnerUp
