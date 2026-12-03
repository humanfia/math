import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentLocalLaw

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)
  {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
  (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))

include hsub

theorem local_coefficient_bound (j : GeometricIndex S r bstar × Fin q)
    (i : Fin (F.localSystem j.1).n) :
    ‖(winningSystem (F.localSystem j.1) (prep j.1) j.2).co i‖ ^ 2 ≤
      (M j.1).mass (tag j).1 := by
  by_cases hi : (winningSystem (F.localSystem j.1) (prep j.1) j.2).co i = 0
  · simpa only [hi, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((M j.1).mass_pos (tag j).1).le
  · exact (W.retained_root_geometry M tag hsub j).2 i hi

theorem retained_source_ne_zero (j : GeometricIndex S r bstar × Fin q)
    (i : Fin (F.localSystem j.1).n) (hi : i ∈ W.retained j) :
    (winningSystem (F.localSystem j.1) (prep j.1) j.2).co i ≠ 0 := by
  have hm := ((M j.1).whole_mass_bounds (tag j) i (hsub j hi)).1
  have hp : 0 < ‖(F.localSystem j.1).co i‖ ^ 2 :=
    (mul_pos ((M j.1).mass_pos (tag j).1) (Real.exp_pos _)).trans hm
  have hip : prep j.1 i = j.2 := (Finset.mem_filter.mp hi).2
  simp only [winningSystem_co, Finset.mem_filter, Finset.mem_univ, true_and, hip, ite_true]
  intro hz
  simpa only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lt_self_iff_false] using hp

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
