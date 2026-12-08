-- trureturing-ref: 6c7958c1a9364a81a5d84f1ec67bd3484a2915ea
import Target
import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.BoardResidue

theorem wishpool_solution : wishpool_target_prop := by
  intro p q z h
  have hgcd : Nat.gcd (p + 1) (q + 1) ≠ 2 := by
    intro hg
    have hp : 2 ∣ p + 1 := hg ▸ Nat.gcd_dvd_left (p + 1) (q + 1)
    have hq : 2 ∣ q + 1 := hg ▸ Nat.gcd_dvd_right (p + 1) (q + 1)
    exact h ⟨by omega, by omega⟩
  have hres := ByunBoardResidue.card_boardMatching_modEq_eight z
  rw [ite_eq_right (fun hc => hgcd hc.1)] at hres
  change Int.ModEq 8 (byunMatchingCount z : ℤ) 0 at hres
  have hdiv : (4 : ℤ) ∣ (byunMatchingCount z : ℤ) :=
    Int.modEq_zero_iff_dvd.mp (hres.of_dvd (by decide : (4 : ℤ) ∣ 8))
  exact_mod_cast hdiv
