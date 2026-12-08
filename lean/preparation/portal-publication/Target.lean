import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.SetTheory.Cardinal.Finite

/-- Zero-based cells of the positive odd rectangle of size (2p+1) × (2q+1). -/
abbrev byunBoardCell (p q : ℕ) := Fin (2 * p + 1) × Fin (2 * q + 1)

/-- For z : Fin p × Fin q, the corresponding one-based hole coordinates
are (2(z.1.val+1), 2(z.2.val+1)), both even. -/
def byunEvenHole {p q : ℕ} (z : Fin p × Fin q) : byunBoardCell p q :=
  (⟨2 * z.1.val + 1, by have := z.1.isLt; omega⟩,
   ⟨2 * z.2.val + 1, by have := z.2.isLt; omega⟩)

/-- The cells left after deleting the specified even white hole. -/
abbrev byunLiveCell {p q : ℕ} (z : Fin p × Fin q) :=
  {v : byunBoardCell p q // v ≠ byunEvenHole z}

/-- Edges join cells sharing a side in the punctured rectangle. -/
def byunPuncturedGrid {p q : ℕ} (z : Fin p × Fin q) :
    SimpleGraph (byunLiveCell z) where
  Adj a b :=
    (a.val.1.val = b.val.1.val ∧
      (a.val.2.val + 1 = b.val.2.val ∨ b.val.2.val + 1 = a.val.2.val)) ∨
    (a.val.2.val = b.val.2.val ∧
      (a.val.1.val + 1 = b.val.1.val ∨ b.val.1.val + 1 = a.val.1.val))
  symm.symm := by
    intro a b h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h.symm, h'.symm⟩
    · exact Or.inr ⟨h.symm, h'.symm⟩
  loopless.irrefl := by
    intro a
    simp

/-- Near-perfect matchings leaving the given cell unmatched are perfect
matching subgraphs of the punctured grid. -/
noncomputable def byunMatchingCount {p q : ℕ} (z : Fin p × Fin q) : ℕ :=
  Nat.card {M : (byunPuncturedGrid z).Subgraph // M.IsPerfectMatching}

/-- Byun–Goddard, arXiv:2502.05918v2, §3, Conjecture 2, p. 11. -/
def wishpool_target_prop : Prop :=
  ∀ (p q : ℕ) (z : Fin p × Fin q),
    ¬ ((2 * p + 1) % 4 = 3 ∧ (2 * q + 1) % 4 = 3) →
    4 ∣ byunMatchingCount z
