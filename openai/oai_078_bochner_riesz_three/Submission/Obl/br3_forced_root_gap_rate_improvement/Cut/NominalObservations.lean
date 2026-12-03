-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalObservations.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalObservations.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalAnchorColors

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

noncomputable def nominalLocalVelocity (sv : ℝ) (V W : E2) : E2 := sv⁻¹ • (W - V)

noncomputable def nominalLocalPosition (sv sc Cr : ℝ) (V X : E2) (c : ℝ) (Y : E2) : E2 :=
  (sc * sv)⁻¹ • (Y - X - (c - Cr) • V)

noncomputable def nominalLocalRef (ε t r Cr sv c : ℝ) (V X W Y : E2) : E2 :=
  nominalLocalPosition sv (ε ^ r) Cr V X c Y +
    (TimeBoxes.center (TimeBoxes.exponent ε (t - r))
      (TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr c)) -
        nominalLocalTime (ε ^ r) Cr c) • nominalLocalVelocity sv V W

/-- Transport to the NEW local box midpoint is exactly transport to the
corresponding physical time, including the localizer's moving center. -/
theorem nominalLocalRef_physical {ε sv : ℝ} (hε : 0 < ε) (hsv : 0 < sv)
    (t r Cr c : ℝ) (V X W Y : E2) :
    (ε ^ r * sv) • nominalLocalRef ε t r Cr sv c V X W Y =
      (Y + (nominalBoxAnchor ε t r Cr c - c) • W) - X -
        (nominalBoxAnchor ε t r Cr c - Cr) • V := by
  have hsc : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  let C := TimeBoxes.center (TimeBoxes.exponent ε (t - r))
    (TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr c))
  have hcoef : (ε ^ r * sv) * (C - nominalLocalTime (ε ^ r) Cr c) * sv⁻¹ =
      nominalBoxAnchor ε t r Cr c - c := by
    dsimp [C, nominalLocalTime, nominalBoxAnchor, localTime]
    field_simp
    ring
  dsimp [nominalLocalRef, nominalLocalPosition, nominalLocalVelocity]
  rw [smul_add]
  simp only [smul_smul, mul_inv_cancel₀ (mul_pos hsc hsv).ne', one_smul]
  have hcoef' : (ε ^ r * sv) * ((C - nominalLocalTime (ε ^ r) Cr c) * sv⁻¹) =
      nominalBoxAnchor ε t r Cr c - c := by simpa only [mul_assoc] using hcoef
  rw [hcoef']
  module

/-- Within the same NEW local time box, all affine moving-center terms
cancel from differences of transported positions. -/
theorem nominalLocalRef_sub {ε sv : ℝ} (hε : 0 < ε) (hsv : 0 < sv)
    (t r Cr x y : ℝ) (V X W W' Y Y' : E2)
    (hbox : TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr x) =
      TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr y)) :
    (ε ^ r * sv) •
      (nominalLocalRef ε t r Cr sv x V X W Y - nominalLocalRef ε t r Cr sv y V X W' Y') =
      (Y + (nominalBoxAnchor ε t r Cr x - x) • W) -
        (Y' + (nominalBoxAnchor ε t r Cr y - y) • W') := by
  rw [smul_sub, nominalLocalRef_physical hε hsv, nominalLocalRef_physical hε hsv]
  have hanchor : nominalBoxAnchor ε t r Cr x = nominalBoxAnchor ε t r Cr y := by
    dsimp [nominalBoxAnchor]
    rw [hbox]
  rw [hanchor]
  abel

/-- Actual separation in normalized coordinates at the EXACT local duration
t-r. The palette is fixed before all observation counts and all time boxes. -/
theorem recolor_nominal_local_observations {n J : ℕ}
    (c : Fin n → ℝ) (W Y : Fin n → E2) (col : Fin n → Fin J)
    {ε t ρ sv : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 ≤ t)
    (hρ : 0 < ρ) (hsv : 0 < sv) (r Cr : ℝ) (V X : E2)
    (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)
    (hcloc : ∀ i, nominalLocalTime (ε ^ r) Cr (c i) ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      TimeBoxes.box (TimeBoxes.exponent ε t) (c i) =
        TimeBoxes.box (TimeBoxes.exponent ε t) (c j) →
      ρ ≤ ‖W i - W j‖ ∨ ε ^ t * ρ ≤
        ‖(Y i + (TimeBoxes.center (TimeBoxes.exponent ε t)
            (TimeBoxes.box (TimeBoxes.exponent ε t) (c i)) - c i) • W i) -
          (Y j + (TimeBoxes.center (TimeBoxes.exponent ε t)
            (TimeBoxes.box (TimeBoxes.exponent ε t) (c j)) - c j) • W j)‖) :
    ∃ g : Fin n → Fin (4 * (J * 104976 + 1)),
      ∀ i j, i ≠ j → g i = g j →
      TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr (c i)) =
        TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr (c j)) →
      ρ / sv ≤ ‖nominalLocalVelocity sv V (W i) - nominalLocalVelocity sv V (W j)‖ ∨
      (ε ^ t * ρ) / (ε ^ r * sv) ≤
        ‖nominalLocalRef ε t r Cr sv (c i) V X (W i) (Y i) -
          nominalLocalRef ε t r Cr sv (c j) V X (W j) (Y j)‖ := by
  obtain ⟨g, hg⟩ := recolor_nominal_observations c W Y col hε hε1 ht hρ r Cr hc hcloc hsep
  refine ⟨g, ?_⟩
  intro i j hij hcol hbox
  rcases hg i j hij hcol hbox with hv | hx
  · left
    simpa [nominalLocalVelocity, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hsv, sub_sub_sub_cancel_right, div_eq_inv_mul] using
      mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hsv.le)
  · right
    rw [← nominalLocalRef_sub hε hsv t r Cr (c i) (c j) V X (W i) (W j) (Y i) (Y j) hbox,
      norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hε r) hsv)] at hx
    exact (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hε r) hsv)).mpr (by simpa [mul_comm] using hx)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
