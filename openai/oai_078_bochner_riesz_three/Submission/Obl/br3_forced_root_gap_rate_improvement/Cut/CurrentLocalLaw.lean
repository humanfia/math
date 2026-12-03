import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

/-- The actual local current law on the full original stochastic sample
carrier. Only its probability is conditioned; all old coordinates remain. -/
noncomputable def localLaw (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < W.currentProb j) :
    ExtendedLaw (winningSystem (F.localSystem j.1) (prep j.1) j.2)
      (R.aperture j.1) Ω := Classical.choose (W.endpoint j hj)

theorem localLaw_probability (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < W.currentProb j) : (W.localLaw j hj).probability = W.laws j :=
  (Classical.choose_spec (W.endpoint j hj)).1

theorem localLaw_site (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < W.currentProb j) :
    (W.localLaw j hj).site = fun ω => geometricSite S r bstar j.1 (x.site ω) :=
  (Classical.choose_spec (W.endpoint j hj)).2.1

theorem localLaw_label (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < W.currentProb j) : (W.localLaw j hj).label = R.label j.1 :=
  (Classical.choose_spec (W.endpoint j hj)).2.2

theorem localLaw_shape (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < W.currentProb j) (ω : Ω) :
    (R.aperture j.1 ((W.localLaw j hj).label ω)).b = (D (x.label ω)).b - bstar ∧
    (R.aperture j.1 ((W.localLaw j hj).label ω)).a = (D (x.label ω)).a - bstar ∧
    (R.aperture j.1 ((W.localLaw j hj).label ω)).U = (D (x.label ω)).U := by
  rw [W.localLaw_label j hj]
  have hs := R.shape j.1 (R.label j.1 ω)
  rw [R.parent] at hs
  exact hs

theorem localLaw_support (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < W.currentProb j) (ω : Ω) (hω : 0 < (W.localLaw j hj).probability ω) :
    F.jointWinnerTag x W.win ω = j ∧ 0 < x.probability ω := by
  rw [W.localLaw_probability j hj] at hω
  exact W.laws_support j hj ω hω

theorem localLaw_physicalTable {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (j : GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j) :
    (W.localLaw j hj).physicalTable = (W.localTest M tag j).law := by
  unfold ExtendedLaw.physicalTable
  rw [W.localLaw_probability j hj, W.localLaw_site j hj, W.localLaw_label j hj]
  rfl

theorem localLaw_score {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (j : GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j) :
    (W.localLaw j hj).score γ = (W.localTest M tag j).score γ := by
  unfold ExtendedLaw.score
  rw [W.localLaw_physicalTable M tag j hj]
  rfl

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
