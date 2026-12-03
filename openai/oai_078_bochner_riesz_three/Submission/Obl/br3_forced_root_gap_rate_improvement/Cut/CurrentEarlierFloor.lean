import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierWinnerRows
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.SelectedMassFloor
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CanonicalRowFloor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- The precision depends only on the fixed analytic bounds, the original
floor power and the canonical normalization, before all finite families. -/
noncomputable def currentEarlierFloorPrecision (B' : ClassBounds) (hB' : B'.Valid)
    (floorPower C : ℝ) : ℝ :=
  min (Classical.choose (PacketSystem.exists_selected_mass_floor_precision B' hB'
      (Cmass := 16) (by norm_num) floorPower))
    (Classical.choose (exists_canonical_row_floor_precision C))

theorem currentEarlierFloorPrecision_pos (B' : ClassBounds) (hB' : B'.Valid)
    (floorPower C : ℝ) : 0 < currentEarlierFloorPrecision B' hB' floorPower C :=
  lt_min (Classical.choose_spec (PacketSystem.exists_selected_mass_floor_precision B' hB'
      (Cmass := 16) (by norm_num) floorPower)).1
    (Classical.choose_spec (exists_canonical_row_floor_precision C)).1

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

set_option backward.isDefEq.respectTransparency false in
/-- A positive current winner mass bin has a fixed floor relative to the
ORIGINAL coefficient energy, by native singleton Bessel and source count. -/
theorem selected_mass_floor (hB' : B'.Valid)
    (hsmall : S.ε < currentEarlierFloorPrecision B' hB' floorPower C)
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (hq : (q : ℝ) ≤ S.ε ^ (-(1 : ℝ)))
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω))
    (j : GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j) :
    S.ε ^ (floorPower + 2 * B'.Hhi + 3) * (∑ i, ‖S.co i‖ ^ 2) ≤
      (M j.1).mass (tag j).1 := by
  have htot : 0 < ∑ ω, W.laws j ω := by rw [W.total j]; norm_num
  obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => W.nonneg j ω)).mp htot
  obtain ⟨hJ, hpos⟩ := W.laws_support j hj ω hω
  let T := winningSystem (F.localSystem j.1) (prep j.1) j.2
  have hT : T.InClass B' := winningSystem_inClass (F.valid j.1) (prep j.1) j.2
  have hmass : S.mass (x.site ω) ≤ 16 * (q : ℝ) ^ 2 *
      ‖T.pairing (geometricSite S r bstar j.1 (x.site ω))
        (T.superpos Finset.univ T.co)‖ ^ 2 := by
    have ht := W.mass ω hpos
    rw [hJ] at ht
    change S.mass (x.site ω) ≤ 16 * (q : ℝ) ^ 2 * T.mass _ at ht
    simpa only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.mass,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.input_eq_superpos] using ht
  have hcoeff : ∀ i ∈ (Finset.univ : Finset (Fin T.n)),
      ‖T.co i‖ ^ 2 ≤ (M j.1).mass (tag j).1 := by
    intro i _
    by_cases hi : T.co i = 0
    · simpa only [hi, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (M j.1).mass_pos (tag j).1 |>.le
    · exact (W.retained_root_geometry M tag hsub j).2 i hi
  have hbin := (Classical.choose_spec (PacketSystem.exists_selected_mass_floor_precision B' hB'
    (Cmass := 16) (by norm_num) floorPower)).2
  exact hbin T hT
    (hsmall.trans_le (min_le_left _ _)) (∑ i, ‖S.co i‖ ^ 2) (S.mass (x.site ω)) q
    Finset.univ (geometricSite S r bstar j.1 (x.site ω)) ((M j.1).mass (tag j).1)
    ((M j.1).mass_pos (tag j).1).le (hfloor ω hpos) hmass hq hcoeff

set_option backward.isDefEq.respectTransparency false in
/-- The actual assigned earlier law has an occupied-row floor relative
to the original energy. The only loss beyond the selected mass bin is its
coefficient bin width and the fixed canonical normalization. -/
theorem assigned_earlier_rows_floor (hS : S.InClass B) (hB' : B'.Valid)
    (hsmall : S.ε < currentEarlierFloorPrecision B' hB' floorPower C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (hq : (q : ℝ) ≤ S.ε ^ (-(1 : ℝ)))
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω))
    {N : ℕ} (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ)
    (hsupp : ∀ O a, 0 < p O a → ∃ (j : GeometricIndex S r bstar)
      (i : Fin (F.roots j).n) (z : Fin q), F.earlierRoot O = ⟨j, i⟩ ∧
        0 < W.currentProb (j, z) ∧ i ∈ W.retained (j, z)) :
    ∀ O a, 0 < p O a →
      S.ε ^ (floorPower + 2 * B'.Hhi + ξ + 4) * (∑ i, ‖S.co i‖ ^ 2) ≤
        (F.earlierSystem color).mass O := by
  intro O a hOa
  obtain ⟨j, i, z, hO, hj, hi⟩ := hsupp O a hOa
  have hbin := W.selected_mass_floor hB' hsmall M tag hsub hq hfloor (j, z) hj
  have hcoef : S.ε ^ ξ * (M j).mass (tag (j, z)).1 ≤ ‖(F.roots j).co i‖ ^ 2 := by
    have hh := ((M j).whole_mass_bounds (tag (j, z)) i (hsub (j, z) hi)).1.le
    have heq : Real.exp (-(ξ * S.ℓ)) = S.ε ^ ξ := by
      rw [Real.rpow_def_of_pos hS.1,
        Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
      congr 1
      ring
    rwa [heq, mul_comm] at hh
  have hcanonical : (F.roots j).co i = (C : ℂ) *
      (F.earlierSystem color).pairing O (F.earlierSystem color).input := by
    have hc := F.earlierSystem_canonical hS color O
    exact (congrArg (fun z : F.EarlierIndex => (F.roots z.1).co z.2) hO).symm.trans hc
  have hcanon := (Classical.choose_spec (exists_canonical_row_floor_precision C)).2
    S.ε (∑ i, ‖S.co i‖ ^ 2) ((M j).mass (tag (j, z)).1)
    (floorPower + 2 * B'.Hhi + 3) ξ hS.1 (hsmall.trans_le (min_le_right _ _))
    ((F.roots j).co i) ((F.earlierSystem color).pairing O (F.earlierSystem color).input)
    hbin hcoef hcanonical
  change _ ≤ ‖(F.earlierSystem color).pairing O (F.earlierSystem color).input‖ ^ 2
  have heq : floorPower + 2 * B'.Hhi + ξ + 4 = (floorPower + 2 * B'.Hhi + 3) + ξ + 1 := by ring
  rw [← heq] at hcanon
  exact hcanon

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
