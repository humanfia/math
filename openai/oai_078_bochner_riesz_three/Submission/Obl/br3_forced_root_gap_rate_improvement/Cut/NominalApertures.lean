-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalApertures.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalApertures.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalTimeMenu
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalPairing
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ReferenceCaps

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

theorem localPosition_at_same_anchor {sv sc : ℝ} (hsv : 0 < sv) (hsc : 0 < sc)
    (Cr : ℝ) (V X : E2) (c : ℝ) (Y : E2) :
    localPosition sv sc Cr V X c
      (nominalLocalPosition sv sc Cr V X (localTime sc Cr c) Y) = Y := by
  simp only [localPosition, nominalLocalPosition, smul_smul,
    mul_inv_cancel₀ (mul_pos hsc hsv).ne', one_smul]
  abel

/-- One FIXED sixteen-valued cover transfers an original aperture to the
EXACT nominal localized observation system. Four residues recover its new
time box; the four translated position rectangles preserve the original
depths after the affine shift. Everything is chosen BEFORE the site. -/
theorem exists_nominal_aperture_cover_with_frame {ε t r : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 ≤ t - r)
    (bstar Cr : ℝ) (V X : E2) (D : Aperture) :
    ∃ E : Fin 4 × (Bool × Bool) → Aperture,
      (∀ tag, (E tag).b = D.b - bstar ∧ (E tag).a = D.a - bstar) ∧
      (∀ tag, (E tag).U = D.U) ∧
      ∀ (c : ℝ) (W Y : E2), c ∈ Set.Icc (0 : ℝ) 1 →
      nominalLocalTime (ε ^ r) Cr c ∈ Set.Icc (0 : ℝ) 1 →
      TimeBoxes.box (TimeBoxes.exponent ε t) c = D.k →
      InRect D.U D.z (ε ^ D.b) (ε ^ D.a) W →
      InRect D.U D.w (ε ^ (D.b + t)) (ε ^ (D.a + t))
        (Y + (TimeBoxes.center (TimeBoxes.exponent ε t) D.k - c) • W) →
      ∃ tag,
        TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr c) = (E tag).k ∧
        InRect (E tag).U (E tag).z (ε ^ (E tag).b) (ε ^ (E tag).a)
          (nominalLocalVelocity (ε ^ bstar) V W) ∧
        InRect (E tag).U (E tag).w (ε ^ ((E tag).b + (t - r))) (ε ^ ((E tag).a + (t - r)))
          (nominalLocalRef ε t r Cr (ε ^ bstar) c V X W Y) := by
  classical
  have hsv : 0 < ε ^ bstar := Real.rpow_pos_of_pos hε _
  have hsc : 0 < ε ^ r := Real.rpow_pos_of_pos hε _
  let knew := nominalNewBoxFor ε t r Cr D.k
  let Cnew := fun tag : Fin 4 => TimeBoxes.center (TimeBoxes.exponent ε (t - r)) (knew tag)
  let Dnew := fun tag : Fin 4 => localTime (ε ^ r) Cr (Cnew tag)
  let shift := fun tag : Fin 4 => Dnew tag - TimeBoxes.center (TimeBoxes.exponent ε t) D.k
  let centers : Fin 4 → Bool × Bool → E2 := fun tag => Classical.choose
    (inRect_four_cover D.U (D.w + shift tag • D.z) (ε ^ (D.b + t)) (ε ^ (D.a + t)))
  have hcover (tag : Fin 4) := Classical.choose_spec
    (inRect_four_cover D.U (D.w + shift tag • D.z) (ε ^ (D.b + t)) (ε ^ (D.a + t)))
  let E : Fin 4 × (Bool × Bool) → Aperture := fun tag =>
    ⟨knew tag.1, D.U, nominalLocalVelocity (ε ^ bstar) V D.z,
      nominalLocalPosition (ε ^ bstar) (ε ^ r) Cr V X (Dnew tag.1) (centers tag.1 tag.2),
      D.b - bstar, D.a - bstar⟩
  refine ⟨E, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, ?_⟩
  intro c W Y hc hcloc hbox hv hp
  let tagt := timeBoxResidue
    (TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr c))
  have htime : knew tagt =
      TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr c) :=
    nominalNewBoxFor_eq hε hε1 hd Cr hc hcloc hbox rfl
  have hcenter : Cnew tagt = TimeBoxes.center (TimeBoxes.exponent ε (t - r))
      (TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr c)) := by
    dsimp [Cnew]
    rw [htime]
  have hphys : Dnew tagt = nominalBoxAnchor ε t r Cr c := by
    dsimp [Dnew, nominalBoxAnchor]
    rw [hcenter]
  have hshift : |shift tagt| ≤ ε ^ t := by
    change |Dnew tagt - TimeBoxes.center (TimeBoxes.exponent ε t) D.k| ≤ _
    simpa only [hbox, ← hphys] using nominal_anchor_shift_le hε t r Cr hc hcloc
  let Pold := Y + (TimeBoxes.center (TimeBoxes.exponent ε t) D.k - c) • W
  have hp' : InRect D.U D.w (ε ^ D.b * ε ^ t) (ε ^ D.a * ε ^ t) Pold := by
    simpa only [Real.rpow_add hε] using hp
  have hshifted := inRect_shift_time D.U (c := 0) (c' := shift tagt) W Pold D.z D.w
    (by simpa only [sub_zero] using hshift) hv (by simpa using hp')
  have hpoint : Pold + shift tagt • W = Y + (Dnew tagt - c) • W := by
    dsimp [Pold, shift]
    module
  have hdouble : InRect D.U (D.w + shift tagt • D.z)
      (2 * ε ^ (D.b + t)) (2 * ε ^ (D.a + t)) (Y + (Dnew tagt - c) • W) := by
    simpa only [zero_smul, add_zero, sub_zero, Real.rpow_add hε, hpoint] using hshifted
  obtain ⟨tagp, hpos⟩ := hcover tagt _ hdouble
  have hvel : InRect D.U (nominalLocalVelocity (ε ^ bstar) V D.z)
      (ε ^ (D.b - bstar)) (ε ^ (D.a - bstar))
      (nominalLocalVelocity (ε ^ bstar) V W) := by
    have hh := inRect_localVelocity_depth hε D.U V
      (nominalLocalVelocity (ε ^ bstar) V D.z) (nominalLocalVelocity (ε ^ bstar) V W)
      bstar D.b D.a
    rw [localVelocity_nominalLocalVelocity hsv, localVelocity_nominalLocalVelocity hsv] at hh
    exact hh.mp hv
  have href : localPosition (ε ^ bstar) (ε ^ r) Cr V X (Cnew tagt)
      (nominalLocalRef ε t r Cr (ε ^ bstar) c V X W Y) = Y + (Dnew tagt - c) • W := by
    unfold localPosition
    rw [nominalLocalRef_physical hε hsv, ← hphys]
    change X + (Dnew tagt - Cr) • V +
      ((Y + (Dnew tagt - c) • W) - X - (Dnew tagt - Cr) • V) = _
    abel
  have hlocalpos : InRect D.U
      (nominalLocalPosition (ε ^ bstar) (ε ^ r) Cr V X (Dnew tagt) (centers tagt tagp))
      (ε ^ ((D.b - bstar) + (t - r))) (ε ^ ((D.a - bstar) + (t - r)))
      (nominalLocalRef ε t r Cr (ε ^ bstar) c V X W Y) := by
    have hh := inRect_localPosition_depth hε D.U Cr (Cnew tagt) V X
      (nominalLocalPosition (ε ^ bstar) (ε ^ r) Cr V X (Dnew tagt) (centers tagt tagp))
      (nominalLocalRef ε t r Cr (ε ^ bstar) c V X W Y) r bstar D.b D.a t
    rw [localPosition_at_same_anchor hsv hsc, href] at hh
    exact hh.mp hpos
  exact ⟨(tagt, tagp), htime.symm, hvel, hlocalpos⟩

/-- The earlier cover interface, obtained by forgetting its exact frame
identity. The stronger form is used when retaining full sample labels. -/
theorem exists_nominal_aperture_cover {ε t r : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 ≤ t - r)
    (bstar Cr : ℝ) (V X : E2) (D : Aperture) :
    ∃ E : Fin 4 × (Bool × Bool) → Aperture,
      (∀ tag, (E tag).b = D.b - bstar ∧ (E tag).a = D.a - bstar) ∧
      ∀ (c : ℝ) (W Y : E2), c ∈ Set.Icc (0 : ℝ) 1 →
      nominalLocalTime (ε ^ r) Cr c ∈ Set.Icc (0 : ℝ) 1 →
      TimeBoxes.box (TimeBoxes.exponent ε t) c = D.k →
      InRect D.U D.z (ε ^ D.b) (ε ^ D.a) W →
      InRect D.U D.w (ε ^ (D.b + t)) (ε ^ (D.a + t))
        (Y + (TimeBoxes.center (TimeBoxes.exponent ε t) D.k - c) • W) →
      ∃ tag,
        TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr c) = (E tag).k ∧
        InRect (E tag).U (E tag).z (ε ^ (E tag).b) (ε ^ (E tag).a)
          (nominalLocalVelocity (ε ^ bstar) V W) ∧
        InRect (E tag).U (E tag).w (ε ^ ((E tag).b + (t - r))) (ε ^ ((E tag).a + (t - r)))
          (nominalLocalRef ε t r Cr (ε ^ bstar) c V X W Y) := by
  obtain ⟨E, hdepth, -, hcover⟩ :=
    exists_nominal_aperture_cover_with_frame hε hε1 hd bstar Cr V X D
  exact ⟨E, hdepth, hcover⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
