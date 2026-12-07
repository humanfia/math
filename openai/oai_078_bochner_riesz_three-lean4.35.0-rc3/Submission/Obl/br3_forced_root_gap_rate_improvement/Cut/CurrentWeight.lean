import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentBoundaryShape
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NormalizedSigma

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

set_option backward.isDefEq.respectTransparency false in
/-- The original current shape controls its weighted native aperture
weight against the common faithful line depth. -/
theorem current_weight_le_line (hS : S.InClass B) {γ h η ηb : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hh : 0 ≤ h) (hη : 0 ≤ η)
    (hηb : 0 ≤ ηb) (hηbη : ηb ≤ η / 2)
    (hshape : ∀ ω, 0 < x.probability ω →
      (D (x.label ω)).b ≤ bstar + ηb ∧
      (S.HP - S.t) / 2 - η ≤ (D (x.label ω)).a) :
    (∑ j, W.currentProb j * (∑ ω, W.laws j ω *
      apWeight γ (R.aperture j.1 (R.label j.1 ω)).b (R.aperture j.1 (R.label j.1 ω)).a)) -
      (1 - γ) * ((S.HP - S.t) / 2 - h - bstar) ≤ h + 2 * η := by
  classical
  let u := (S.HP - S.t) / 2 - bstar
  let value := (1 - γ) * (u - η) + 2 * η
  have hpoint (j : GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j) :
      (∑ ω, W.laws j ω *
        apWeight γ (R.aperture j.1 (R.label j.1 ω)).b (R.aperture j.1 (R.label j.1 ω)).a) ≤ value := by
    have hs (ω : Ω) : W.laws j ω *
        apWeight γ (R.aperture j.1 (R.label j.1 ω)).b (R.aperture j.1 (R.label j.1 ω)).a ≤
        W.laws j ω * value := by
      rcases (W.nonneg j ω).eq_or_lt with hz | hp
      · simp only [← hz, zero_mul, le_refl]
      · have hb := (W.localLaw_boundary_shape hS hγ hγ1 hη hηb hηbη hshape j hj ω
          (by rw [W.localLaw_probability j hj]; exact hp)).2
        rw [W.localLaw_label j hj] at hb
        exact mul_le_mul_of_nonneg_left hb hp.le
    have H := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hs ω
    rwa [← Finset.sum_mul, W.total j, one_mul] at H
  have hπ (j : GeometricIndex S r bstar × Fin q) : 0 ≤ W.currentProb j := by
    unfold currentProb Submission.Lib.BR3PacketFinite.Information.fiberMass
    exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [x.nonneg ω])
  have H : (∑ j, W.currentProb j * (∑ ω, W.laws j ω *
      apWeight γ (R.aperture j.1 (R.label j.1 ω)).b (R.aperture j.1 (R.label j.1 ω)).a)) ≤ value := by
    calc
      _ ≤ ∑ j, W.currentProb j * value := by
        apply Finset.sum_le_sum
        intro j _
        rcases (hπ j).eq_or_lt with hz | hp
        · simp only [← hz, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hpoint j hp) hp.le
      _ = value := by rw [← Finset.sum_mul, Chain.currentProb_total W, one_mul]
  dsimp only [value, u] at H
  nlinarith [mul_nonneg hγ hh, mul_nonneg (sub_nonneg.mpr hγ1) hη]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
