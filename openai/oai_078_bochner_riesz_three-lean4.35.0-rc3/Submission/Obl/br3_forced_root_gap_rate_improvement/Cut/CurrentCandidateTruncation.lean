import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentLocalLaw
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.WinningPairing
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SmallTagTruncation
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.CandidateProximity

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

noncomputable def currentCandidatePrecision (B : ClassBounds) (hB : B.Valid)
    (Ce : ℝ) (hCe : 0 ≤ Ce) (floorPower θ : ℝ) (hθ : 0 < θ) : ℝ :=
  Classical.choose (PacketSystem.exists_uniform_small_tag_subclass_truncation B hB
    Ce 16 hCe (by norm_num) (P := floorPower) hθ)

theorem currentCandidatePrecision_pos (B : ClassBounds) (hB : B.Valid)
    (Ce : ℝ) (hCe : 0 ≤ Ce) (floorPower θ : ℝ) (hθ : 0 < θ) :
    0 < currentCandidatePrecision B hB Ce hCe floorPower θ hθ :=
  (Classical.choose_spec (PacketSystem.exists_uniform_small_tag_subclass_truncation B hB
    Ce 16 hCe (by norm_num) (P := floorPower) hθ)).1

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

set_option backward.isDefEq.respectTransparency false in
/-- Native truncation on each positive CURRENT class. The original floor,
actual winner mass, family energy and literal nominal buffer supply every
tail hypothesis. Its factor four is independent of all class counts. -/
theorem candidate_mass_bound (hB' : B'.Valid) (hC : 0 ≤ C) (hK : 0 ≤ Kenergy)
    {θ R' : ℝ} (hθ : 0 < θ) (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    (hsmall : S.ε < currentCandidatePrecision B' hB' (C * Kenergy)
      (mul_nonneg hC hK) floorPower θ hθ)
    (ht : 0 ≤ S.t - r)
    (shift : GeometricIndex S r bstar → Fin 16)
    (off : GeometricIndex S r bstar → Fin 4 → ℝ)
    (hscale : ∀ geo, S.ε ^ (-θ) * (F.localSystem geo).ρ0 ≤ (F.localSystem geo).ρt)
    (hq : (q : ℝ) ≤ S.ε ^ (-(1 : ℝ)))
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω))
    (hbuffer : ∀ ω, 0 < x.probability ω →
      let geo := geometricTag S r bstar (x.site ω)
      LocalStrip.Buffered (F.localSystem geo)
        (64 * ((2 * R' + 1) * (F.localSystem geo).ρt)) (shift geo) (off geo)
        (geometricSite S r bstar geo (x.site ω)))
    (j : GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j)
    (ω : Ω) (hω : 0 < (W.localLaw j hj).probability ω) :
    let T := winningSystem (F.localSystem j.1) (prep j.1) j.2
    let width := 64 * ((2 * R' + 1) * T.ρt)
    let cand := LocalStrip.candidates T width (shift j.1) (off j.1)
      ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) (W.retained j)
      (LocalStrip.query T width (shift j.1) (off j.1) ((W.localLaw j hj).site ω))
    T.mass ((W.localLaw j hj).site ω) ≤
      4 * ‖T.pairing ((W.localLaw j hj).site ω) (T.superpos cand T.co)‖ ^ 2 := by
  obtain ⟨hjoint, hpos⟩ := W.localLaw_support j hj ω hω
  let T := F.localSystem j.1
  let O := geometricSite S r bstar j.1 (x.site ω)
  let width := 64 * ((2 * R' + 1) * T.ρt)
  let cand := LocalStrip.candidates T width (shift j.1) (off j.1)
    ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) (W.retained j)
    (LocalStrip.query T width (shift j.1) (off j.1) O)
  have hsub : cand ⊆ W.retained j := Finset.filter_subset _ _
  have hbuf : LocalStrip.Buffered T width (shift j.1) (off j.1) O := by
    have hg : geometricTag S r bstar (x.site ω) = j.1 := congrArg Prod.fst hjoint
    have hb := hbuffer ω hpos
    dsimp only at hb
    rw [hg] at hb
    exact hb
  have henergy : (∑ i, ‖T.co i‖ ^ 2) ≤ (C * Kenergy) * (∑ i, ‖S.co i‖ ^ 2) := by
    calc
      _ ≤ C * geometricInputNorm S B r bstar j.1 ^ 2 := F.energy j.1
      _ ≤ C * (Kenergy * ∑ i, ‖S.co i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (F.input_energy j.1) hC
      _ = _ := by ring
  have hwin : S.mass (x.site ω) ≤ 16 * (q : ℝ) ^ 2 *
      ‖T.pairing O (T.superpos (W.retained j) T.co)‖ ^ 2 := by
    have hm := W.mass ω hpos
    rw [hjoint] at hm
    rwa [winningSystem_mass_superpos (F.valid j.1)] at hm
  have hgeom := LocalStrip.noncandidate_far_or_separated (F.valid j.1)
    (shift j.1) (off j.1) O (W.retained j) hbuf hR' hR'0 le_rfl
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot (F.valid j.1) ht)
    (hscale j.1)
  have Htrunc := (Classical.choose_spec
    (PacketSystem.exists_uniform_small_tag_subclass_truncation B' hB' (C * Kenergy) 16
      (mul_nonneg hC hK) (by norm_num) (P := floorPower) hθ)).2
  have hm := Htrunc T (F.valid j.1) hsmall (∑ i, ‖S.co i‖ ^ 2) (S.mass (x.site ω))
    q (W.retained j) cand O henergy (hfloor ω hpos) hwin hq hsub
    (fun i hi hn _ => hgeom i hi hn)
  dsimp only
  rw [W.localLaw_site j hj]
  change (winningSystem T (prep j.1) j.2).mass O ≤
    4 * ‖(winningSystem T (prep j.1) j.2).pairing O
      ((winningSystem T (prep j.1) j.2).superpos cand
        (winningSystem T (prep j.1) j.2).co)‖ ^ 2
  rw [winningSystem_mass_superpos (F.valid j.1),
    winningSystem_pairing_subset (prep j.1) j.2 cand hsub]
  exact hm

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
