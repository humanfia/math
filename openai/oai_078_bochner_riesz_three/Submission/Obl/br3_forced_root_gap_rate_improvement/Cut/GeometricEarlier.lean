-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/GeometricEarlier.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricFamily
import Submission.Obl.br3_forced_root_gap_rate_improvement.TimeFloor
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Basic

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

noncomputable def geometricEarlierColorCount (B' : ClassBounds) : ℕ :=
  transportedLocalizerColorCount 1 B'.J B'.R

noncomputable def geometricEarlierBounds (B B' : ClassBounds) (τ : ℝ) : ClassBounds :=
  ClassBounds.withCanonicalTests
    (Submission.Obl.br3_forced_root_gap_rate_improvement.ClassBounds.atTimeFloor B τ)
    (2 * B.R + 2 + B'.R) (geometricEarlierColorCount B')

theorem valid_geometricEarlierBounds {B B' : ClassBounds} (hB : B.Valid)
    {τ : ℝ} (hτ : 0 < τ) : (geometricEarlierBounds B B' τ).Valid :=
  ClassBounds.valid_withCanonicalTests
    (Submission.Obl.br3_forced_root_gap_rate_improvement.ClassBounds.valid_atTimeFloor hB hτ) _ _

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

abbrev EarlierIndex := (j : GeometricIndex S r bstar) × Fin (F.roots j).n

noncomputable def earlierRoot : Fin (Fintype.card F.EarlierIndex) → F.EarlierIndex :=
  (Fintype.equivFin F.EarlierIndex).symm

noncomputable def earlierLoc (i : Fin (Fintype.card F.EarlierIndex)) : GeometricIndex S r bstar :=
  (F.earlierRoot i).1

noncomputable def earlierTime (i : Fin (Fintype.card F.EarlierIndex)) : ℝ :=
  geometricAnchor S r bstar (F.earlierRoot i).1

noncomputable def earlierVelocity (i : Fin (Fintype.card F.EarlierIndex)) : E2 :=
  localVelocity (S.ε ^ bstar) (geometricVelocity S r bstar (F.earlierRoot i).1)
    ((F.roots (F.earlierRoot i).1).V (F.earlierRoot i).2)

noncomputable def earlierPosition (i : Fin (Fintype.card F.EarlierIndex)) : E2 :=
  localVelocity (S.ε ^ r * S.ε ^ bstar) (geometricPosition S r bstar (F.earlierRoot i).1)
    ((F.roots (F.earlierRoot i).1).X (F.earlierRoot i).2)

noncomputable def earlierWindow (i : Fin (Fintype.card F.EarlierIndex)) : E2 → ℂ :=
  fun v => star ((F.roots (F.earlierRoot i).1).η (F.earlierRoot i).2 v) / (C : ℂ)

noncomputable abbrev earlierSystem (color : Fin (Fintype.card F.EarlierIndex) → ℕ) : PacketSystem :=
  { S with
    t := r
    m := Fintype.card F.EarlierIndex
    c := F.earlierTime
    W := F.earlierVelocity
    Y := F.earlierPosition
    ψ := F.earlierWindow
    scol := color }

theorem earlierSystem_sameInput (color : Fin (Fintype.card F.EarlierIndex) → ℕ) :
    Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.SameInput S
      (F.earlierSystem color) :=
  ⟨r, Fintype.card F.EarlierIndex, F.earlierTime, F.earlierVelocity, F.earlierPosition,
    F.earlierWindow, color, rfl⟩

theorem roots_atomsIn (j : GeometricIndex S r bstar) :
    (F.roots j).AtomsIn B' (cutFrequency S r bstar ^ (-(1 : ℝ) / 2)) :=
  ⟨(F.valid j).2.2.2.2.2.2.2.2.1,
    (F.valid j).2.2.2.2.2.2.2.2.2.1, (F.valid j).2.2.2.2.2.2.2.2.2.2.1⟩

theorem earlierSystem_canonical (hS : S.InClass B)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (i : Fin (Fintype.card F.EarlierIndex)) :
    (F.roots (F.earlierRoot i).1).co (F.earlierRoot i).2 =
      (C : ℂ) * (F.earlierSystem color).pairing i (F.earlierSystem color).input := by
  have hρ := local_earlier_velocity_scale hS.1
    (by linarith [hS.2.2.1] : 0 < S.lam) r bstar
  change _ = (C : ℂ) * packetTest S.lam S.Φ (F.earlierTime i)
    (S.lam ^ (-(1 : ℝ) / 2) * S.ε ^ (-(r / 2)))
    (F.earlierVelocity i) (F.earlierPosition i) (F.earlierWindow i) S.input
  rw [← hρ]
  exact (F.canonical (F.earlierRoot i).1 (F.earlierRoot i).2).2

theorem physical_root_separation (hS : S.InClass B) (j : GeometricIndex S r bstar)
    (a b : Fin (F.roots j).n) (hab : a ≠ b) (hc : (F.roots j).col a = (F.roots j).col b) :
    (PacketSystem.atDuration S r).ρt ≤
        ‖localVelocity (S.ε ^ bstar) (geometricVelocity S r bstar j) ((F.roots j).V a) -
          localVelocity (S.ε ^ bstar) (geometricVelocity S r bstar j) ((F.roots j).V b)‖ ∨
      (PacketSystem.atDuration S r).σt ≤
        ‖localVelocity (S.ε ^ r * S.ε ^ bstar) (geometricPosition S r bstar j) ((F.roots j).X a) -
          localVelocity (S.ε ^ r * S.ε ^ bstar) (geometricPosition S r bstar j) ((F.roots j).X b)‖ := by
  have hsv : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos hS.1 _
  have hsx : 0 < S.ε ^ r * S.ε ^ bstar := mul_pos (Real.rpow_pos_of_pos hS.1 _) hsv
  have hlam : 0 < S.lam := by linarith [hS.2.2.1]
  have hρ := local_earlier_velocity_scale hS.1 hlam r bstar
  have hσ := local_earlier_position_scale hS.1 hlam r bstar
  change S.ε ^ bstar * cutFrequency S r bstar ^ (-(1 : ℝ) / 2) =
    (PacketSystem.atDuration S r).ρt at hρ
  change (S.ε ^ r * S.ε ^ bstar) * cutFrequency S r bstar ^ (-(1 : ℝ) / 2) =
    (PacketSystem.atDuration S r).σt at hσ
  have hnorm (s : ℝ) (hs : 0 < s) (V x y : E2) :
      ‖localVelocity s V x - localVelocity s V y‖ = s * ‖x - y‖ := by
    rw [show localVelocity s V x - localVelocity s V y = s • (x - y) by
      dsimp [localVelocity]; module]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  rcases (F.roots_atomsIn j).2.1 a b hab hc with hv | hx
  · left
    rw [hnorm _ hsv, ← hρ]
    exact mul_le_mul_of_nonneg_left hv hsv.le
  · right
    rw [hnorm _ hsx, ← hσ]
    exact mul_le_mul_of_nonneg_left hx hsx.le

/-- All canonical earlier observations of the SAME original input fit
one class whose bounds precede the geometric and atom alphabets. Its
coloring is derived from actual scaled root separation across all cells. -/
theorem exists_earlierSystem_inClass (hB : B.Valid) (hB' : B'.Valid) (hS : S.InClass B)
    {τ : ℝ} (hτ : 0 < τ) (hτr : τ ≤ r) (hrt : r ≤ S.t)
    (hb : 0 ≤ bstar) (hbHP : 2 * bstar ≤ S.HP - S.t) :
    ∃ color : Fin (Fintype.card F.EarlierIndex) → Fin (geometricEarlierColorCount B'),
      (F.earlierSystem (fun i => (color i).val)).InClass (geometricEarlierBounds B B' τ) := by
  classical
  let Bₑ := Submission.Obl.br3_forced_root_gap_rate_improvement.ClassBounds.atTimeFloor B τ
  have hBₑ : Bₑ.Valid :=
    Submission.Obl.br3_forced_root_gap_rate_improvement.ClassBounds.valid_atTimeFloor hB hτ
  have hSₑ : S.InClass Bₑ :=
    Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.inClass_atTimeFloor hS
      (hτr.trans hrt)
  have hr : 0 ≤ r := hτ.le.trans hτr
  have hsv : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos hS.1 _
  have hsx : 0 < S.ε ^ r * S.ε ^ bstar := mul_pos (Real.rpow_pos_of_pos hS.1 _) hsv
  have hD : 0 ≤ B'.R := by linarith [hB'.2.2.2.2.1]
  have hΛ : 1 ≤ cutFrequency S r bstar := by
    have hh := PacketSystem.nominal_frequency_lower hS (r := r) (bstar := bstar) (h := 0)
      (by linarith only [hbHP, hrt])
    simpa only [neg_zero, Real.rpow_zero, cutFrequency] using hh
  let acol : Fin (Fintype.card F.EarlierIndex) → Fin B'.J := fun i =>
    ⟨(F.roots (F.earlierRoot i).1).col (F.earlierRoot i).2,
      (F.roots_atomsIn (F.earlierRoot i).1).1 (F.earlierRoot i).2⟩
  have hcenters (i : Fin (Fintype.card F.EarlierIndex)) :
      ‖F.earlierVelocity i - geometricVelocity S r bstar (F.earlierLoc i)‖ ≤ B'.R * S.ε ^ bstar ∧
      ‖F.earlierPosition i - geometricPosition S r bstar (F.earlierLoc i)‖ ≤
        B'.R * (S.ε ^ r * S.ε ^ bstar) := by
    have hroot := (F.roots_atomsIn (F.earlierRoot i).1).2.2 (F.earlierRoot i).2
    constructor
    · change ‖localVelocity (S.ε ^ bstar) _ _ - geometricVelocity S r bstar (F.earlierRoot i).1‖ ≤ _
      simpa only [localVelocity, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hsv,
        mul_comm] using mul_le_mul_of_nonneg_left hroot.1 hsv.le
    · change ‖localVelocity (S.ε ^ r * S.ε ^ bstar) _ _ - geometricPosition S r bstar (F.earlierRoot i).1‖ ≤ _
      simpa only [localVelocity, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hsx,
        mul_comm] using mul_le_mul_of_nonneg_left hroot.2.1 hsx.le
  have hsep (i l : Fin (Fintype.card F.EarlierIndex)) (hil : i ≠ l)
      (hloc : F.earlierLoc i = F.earlierLoc l) (hcolor : acol i = acol l) :
      (PacketSystem.atDuration S r).ρt ≤ ‖F.earlierVelocity i - F.earlierVelocity l‖ ∨
        (PacketSystem.atDuration S r).σt ≤ ‖F.earlierPosition i - F.earlierPosition l‖ := by
    have hc := congrArg Fin.val hcolor
    change (F.roots (F.earlierRoot i).1).col (F.earlierRoot i).2 =
      (F.roots (F.earlierRoot l).1).col (F.earlierRoot l).2 at hc
    change (F.earlierRoot i).1 = (F.earlierRoot l).1 at hloc
    dsimp only [earlierVelocity, earlierPosition]
    generalize hzi : F.earlierRoot i = zi at hc hloc ⊢
    generalize hzl : F.earlierRoot l = zl at hc hloc ⊢
    rcases zi with ⟨j, a⟩
    rcases zl with ⟨j', b⟩
    dsimp only at hloc hc ⊢
    subst j'
    have hab : a ≠ b := by
      intro hab
      subst b
      exact hil ((Fintype.equivFin F.EarlierIndex).symm.injective (hzi.trans hzl.symm))
    exact F.physical_root_separation hS j a b hab hc
  exact nominal_grid_canonical_observation_class hBₑ hSₑ r bstar B'.R hb hD hτr
    (hrt.trans hS.2.2.2.2.2.2.1) hΛ (geometricLabel S r bstar)
    (geometricLabel_injective S r bstar)
    (fun j => ((geometricLocalizers S r bstar).equivFin.symm j).property)
    F.earlierLoc acol F.earlierVelocity F.earlierPosition F.earlierWindow
    (fun i => (F.canonical (F.earlierRoot i).1 (F.earlierRoot i).2).1) hsep hcenters

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
