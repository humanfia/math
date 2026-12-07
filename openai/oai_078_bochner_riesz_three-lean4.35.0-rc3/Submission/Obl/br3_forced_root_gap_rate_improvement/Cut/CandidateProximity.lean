import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedSourceMenu
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.CandidateProximity
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SourcePrecision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped Classical

/-- Velocity differences are exactly multiplied by the nominal scale. -/
theorem nominal_source_velocity_sub {sv : ℝ} (hsv : 0 < sv)
    (V W v : E2) :
    localVelocity sv V v - W = sv • (v - nominalLocalVelocity sv V W) := by
  simp only [localVelocity, nominalLocalVelocity, smul_sub, smul_smul,
    mul_inv_cancel₀ hsv.ne', one_smul]
  module

/-- The actual candidate trajectory has exactly the localized displacement,
even when the nominal anchor differs from the dyadic clock. -/
theorem nominal_source_displacement {sv sc : ℝ} (hsv : 0 < sv) (hsc : 0 < sc)
    (Cr c : ℝ) (V X Y v x : E2) :
    X + (sc * sv) • x + (c - Cr) • localVelocity sv V v - Y =
      -(sc * sv) • (nominalLocalPosition sv sc Cr V X c Y - x -
        (nominalLocalTime sc Cr c - 1 / 2) • v) := by
  have hcoef : (sc * sv) * (nominalLocalTime sc Cr c - 1 / 2) = (c - Cr) * sv := by
    dsimp [nominalLocalTime]
    field_simp
    ring
  rw [neg_smul]
  apply eq_neg_iff_add_eq_zero.mpr
  simp only [smul_sub, smul_smul, nominalLocalPosition, localVelocity,
    ← mul_assoc, mul_inv_cancel₀ (mul_pos hsc hsv).ne', one_smul]
  rw [hcoef]
  module

namespace PreparedBaseFamilies

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy γ ξ η : ℝ} {H : ℕ → ℝ}
  (L : PreparedBaseFamilies S B B' r floorPower C Q E Kenergy γ ξ η H)

set_option backward.isDefEq.respectTransparency false in
/-- Actual native candidates are among the simultaneous physical menu's
possible source points. No selected candidate is added to the menu later. -/
theorem candidate_possible (hS : S.InClass B) {h θ R' Cb : ℝ}
    (hθ : 0 ≤ θ) (hR' : 0 ≤ R') (hCb : 256 * (2 * R' + 1) ≤ Cb)
    (hduration : S.t = r + 2 * h) (hh : 0 ≤ h)
    (n : PreparedBaseBin S η)
    (geo : GeometricIndex S r ((n.val : ℝ) * η))
    (j : Fin 16) (off : Fin 4 → ℝ)
    (Fret : Finset (Fin ((L n).family.localSystem geo).n))
    (O : Fin ((L n).family.localSystem geo).m)
    (i : Fin ((L n).family.localSystem geo).n)
    (hi : i ∈ LocalStrip.candidates ((L n).family.localSystem geo)
      (64 * (2 * R' + 1) * ((L n).family.localSystem geo).ρt) j off
      ((S.ε ^ (-θ) + 2 * R' + 1) * ((L n).family.localSystem geo).ρ0) Fret
      (LocalStrip.query ((L n).family.localSystem geo)
        (64 * (2 * R' + 1) * ((L n).family.localSystem geo).ρt) j off O)) :
    L.Possible Cb ((S.HP - S.t) / 2) h θ
      (fiberObservation (geometricTag S r ((n.val : ℝ) * η)) geo O)
      ⟨n, geo, i⟩ := by
  let F := (L n).family
  let T := F.localSystem geo
  let b := (n.val : ℝ) * η
  let Ophys := fiberObservation (geometricTag S r b) geo O
  have hsv : 0 < S.ε ^ b := Real.rpow_pos_of_pos hS.1 _
  have hsc : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 _
  have hT : 1 ≤ S.ε ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
  have ht : 0 ≤ T.t := by change 0 ≤ S.t - r; linarith
  obtain ⟨hv, hx⟩ := LocalStrip.candidate_native_proximity (F.valid geo) hR' hT
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot (F.valid geo) ht)
    j off hi
  have htclock : L.sourceTime ⟨n, geo, i⟩ = PacketSystem.earlierCenter S r (S.c Ophys) := by
    change TimeBoxes.center (TimeBoxes.exponent S.ε r) (geometricLabel S r b geo).1 = _
    have htag := fiberObservation_tag (geometricTag S r b) geo O
    have hg := geometricLabel_tag S r b Ophys
    change geometricTag S r b Ophys = geo at htag
    rw [htag] at hg
    rw [hg]
    rfl
  have hρv : S.ε ^ b * T.ρt = S.ε ^ ((S.HP - S.t) / 2) := by
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_eq_rpow (F.valid geo)]
    change S.ε ^ b * S.ε ^ ((T.HP - (S.t - r)) / 2) = _
    rw [F.localSystem_HP hS, ← Real.rpow_add hS.1]
    congr 1
    dsimp [b]
    ring
  have hρx : (S.ε ^ r * S.ε ^ b) * T.ρ0 =
      S.ε ^ (r + (S.HP - S.t) / 2 + h) := by
    rw [PacketSystem.rho0_eq_eps_rpow (F.valid geo), F.localSystem_HP hS]
    change (S.ε ^ r * S.ε ^ b) * S.ε ^ ((S.HP - r - 2 * b) / 2) = _
    rw [← Real.rpow_add hS.1, ← Real.rpow_add hS.1]
    congr 1
    linarith
  refine ⟨htclock, ?_, ?_⟩
  · have he : L.sourceVelocity ⟨n, geo, i⟩ - S.W Ophys =
        S.ε ^ b • (T.V i - T.W O) :=
      nominal_source_velocity_sub hsv (geometricVelocity S r b geo) (S.W Ophys) (T.V i)
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hsv]
    calc
      _ ≤ S.ε ^ b * (256 * (2 * R' + 1) * T.ρt) := mul_le_mul_of_nonneg_left hv hsv.le
      _ = 256 * (2 * R' + 1) * (S.ε ^ b * T.ρt) := by ring
      _ = 256 * (2 * R' + 1) * S.ε ^ ((S.HP - S.t) / 2) := by rw [hρv]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCb (Real.rpow_pos_of_pos hS.1 _).le
  · have he :
        L.sourcePosition ⟨n, geo, i⟩ + (S.c Ophys - L.sourceTime ⟨n, geo, i⟩) •
            L.sourceVelocity ⟨n, geo, i⟩ - S.Y Ophys =
          -(S.ε ^ r * S.ε ^ b) • (T.Y O - T.X i - (T.c O - 1 / 2) • T.V i) := by
      have hh := nominal_source_displacement hsv hsc (geometricAnchor S r b geo)
        (S.c Ophys) (geometricVelocity S r b geo) (geometricPosition S r b geo)
        (S.Y Ophys) (T.V i) (T.X i)
      change geometricPosition S r b geo + (S.ε ^ r * S.ε ^ b) • T.X i +
        (L.sourceTime ⟨n, geo, i⟩ - geometricAnchor S r b geo) •
          localVelocity (S.ε ^ b) (geometricVelocity S r b geo) (T.V i) +
        (S.c Ophys - L.sourceTime ⟨n, geo, i⟩) •
          localVelocity (S.ε ^ b) (geometricVelocity S r b geo) (T.V i) -
        S.Y Ophys = _
      calc
        _ = geometricPosition S r b geo + (S.ε ^ r * S.ε ^ b) • T.X i +
          (S.c Ophys - geometricAnchor S r b geo) •
            localVelocity (S.ε ^ b) (geometricVelocity S r b geo) (T.V i) - S.Y Ophys := by module
        _ = _ := hh
    rw [he, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos hsc hsv)]
    calc
      _ ≤ (S.ε ^ r * S.ε ^ b) * (256 * (2 * R' + 1) * S.ε ^ (-θ) * T.ρ0) :=
        mul_le_mul_of_nonneg_left hx (mul_pos hsc hsv).le
      _ = 256 * (2 * R' + 1) * S.ε ^ (r + (S.HP - S.t) / 2 + h - θ) := by
        calc
          _ = 256 * (2 * R' + 1) *
            (S.ε ^ (-θ) * ((S.ε ^ r * S.ε ^ b) * T.ρ0)) := by ring
          _ = _ := by
            rw [hρx, ← Real.rpow_add hS.1]
            congr 2
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCb (Real.rpow_pos_of_pos hS.1 _).le

end PreparedBaseFamilies

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
