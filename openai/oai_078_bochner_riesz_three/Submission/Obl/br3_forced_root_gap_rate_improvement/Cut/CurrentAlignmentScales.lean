import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentBoundaryShape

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
/-- The early current aspect provides the nonnegative native depths and
strip scale required by assigned alignment, uniformly over every class. -/
theorem localLaw_alignment_scales (hS : S.InClass B)
    {α h η : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η)
    (hmargin : 2 * h + 2 * η ≤ α / 4) (ht : S.t - r = 2 * h)
    (haspect : ∀ ω, 0 < x.probability ω →
      α / 4 ≤ (D (x.label ω)).a - (D (x.label ω)).b)
    (j : GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j) :
    let u := (S.HP - S.t) / 2 - bstar
    0 ≤ u - 2 * h - 2 * η ∧
    u - 2 * h - 2 * η ≤ (F.localSystem j.1).HP / 2 ∧
    (F.localSystem j.1).ρt ≤ S.ε ^ (u - η) ∧
    (F.localSystem j.1).HP / 2 = u + h := by
  dsimp only
  let p := W.localLaw j hj
  obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun ω _ => p.nonneg ω)).mp (show (0 : ℝ) < ∑ ω, p.probability ω by rw [p.total]; norm_num)
  have hs := p.support ω hω
  have hp : 0 < x.probability ω := (W.localLaw_support j hj ω hω).2
  have hd := W.localLaw_shape j hj ω
  have ha := haspect ω hp
  have hHP := F.localSystem_HP hS j.1
  have htop : (F.localSystem j.1).HP / 2 = (S.HP - S.t) / 2 - bstar + h := by
    rw [hHP]
    linarith only [ht]
  have hnatural : (S.HP - S.t) / 2 - bstar =
      ((F.localSystem j.1).HP - (F.localSystem j.1).t) / 2 := by
    change (S.HP - S.t) / 2 - bstar = ((F.localSystem j.1).HP - (S.t - r)) / 2
    rw [hHP]
    ring
  have hupper : (R.aperture j.1 (p.label ω)).a ≤ (S.HP - S.t) / 2 - bstar := by
    rw [hnatural]
    exact hs.1.2.2
  have hb : 0 ≤ (R.aperture j.1 (p.label ω)).b := hs.1.1
  have hlower : α / 4 ≤ (S.HP - S.t) / 2 - bstar := by
    linarith only [ha, hd.1, hd.2.1, hupper, hb]
  refine ⟨by linarith only [hmargin, hlower], ?_, ?_, htop⟩
  · linarith only [htop, hh, hη]
  · rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_eq_rpow (F.valid j.1)]
    change S.ε ^ _ ≤ S.ε ^ _
    apply Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le
    rw [← hnatural]
    linarith only [hη]

/-- The scalar consequence of the native alignment inequality at a
fixed aspect gap. -/
theorem alignment_obstruction {γ α e jb loss δ h η ξ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hh : 0 ≤ h) (hη : 0 ≤ η)
    (hgap : α / 4 - η ≤ e - jb)
    (halign : 2 * γ * (e - jb) ≤ loss + 3 * δ +
      10 * h + 11 * η + 3 * ξ + (1 - γ) * (h + η)) :
    γ * α / 2 ≤ loss + 3 * δ + 11 * h + 14 * η + 3 * ξ := by
  have h1 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * γ by positivity)
  have h2 := mul_nonneg hγ (show 0 ≤ h + η by positivity)
  have h3 := mul_nonneg (sub_nonneg.mpr hγ1) hη
  nlinarith only [h1, h2, h3, halign]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
