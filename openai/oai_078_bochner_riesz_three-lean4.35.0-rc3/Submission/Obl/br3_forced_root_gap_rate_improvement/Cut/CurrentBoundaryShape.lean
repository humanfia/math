import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentLocalLaw

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

set_option backward.isDefEq.respectTransparency false in
/-- The binned current apertures have the exact shape required by the
native biased source entropy theorem after the nominal cut. -/
theorem localLaw_boundary_shape (hS : S.InClass B) {γ η ηb : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hηb : 0 ≤ ηb) (hbη : ηb ≤ η / 2)
    (hshape : ∀ ω, 0 < x.probability ω →
      (D (x.label ω)).b ≤ bstar + ηb ∧
      (S.HP - S.t) / 2 - η ≤ (D (x.label ω)).a)
    (j : GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j)
    (ω : Ω) (hω : 0 < (W.localLaw j hj).probability ω) :
    let e := (S.HP - S.t) / 2 - bstar - η
    e ≤ (R.aperture j.1 ((W.localLaw j hj).label ω)).a ∧
    apWeight γ (R.aperture j.1 ((W.localLaw j hj).label ω)).b
      (R.aperture j.1 ((W.localLaw j hj).label ω)).a ≤ (1 - γ) * e + 2 * η := by
  have hpos := (W.localLaw_support j hj ω hω).2
  have hs := W.localLaw_shape j hj ω
  have hcurrent := hshape ω hpos
  have hupper := ((W.localLaw j hj).support ω hω).1.2.2
  change (R.aperture j.1 ((W.localLaw j hj).label ω)).a ≤
    ((F.localSystem j.1).HP - (S.t - r)) / 2 at hupper
  rw [F.localSystem_HP hS] at hupper
  have hb : (R.aperture j.1 ((W.localLaw j hj).label ω)).b ≤ ηb := by linarith only [hs.1, hcurrent.1]
  have ha : (R.aperture j.1 ((W.localLaw j hj).label ω)).a ≤ (S.HP - S.t) / 2 - bstar := by
    linarith only [hupper]
  have hwb := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 + γ by linarith)
  have hwa := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - γ by linarith)
  refine ⟨by linarith only [hs.2.1, hcurrent.2], ?_⟩
  dsimp only [apWeight]
  nlinarith [mul_nonneg (show 0 ≤ 1 - γ by linarith) hηb, mul_nonneg hγ hη]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
