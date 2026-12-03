/-
Adapted from: here:o069, session x0263, branch x0263, commit ff6c809cf55e.
Source: Submission/Lib/BR3ScalarTangents/RegularPoint.lean.
This same-tree helper was not in the accepted library when adapted.
Written by session x0263 from the supplied paper and pinned Mathlib.
-/

import Mathlib

namespace Submission.Obl.br3_zero_endpoint_profile_tangent

open MeasureTheory Filter Set
open scoped ENNReal

/-- A monotone function with total increment at most the interval length
has a derivative at most one at a point of any prescribed full-measure
regular set. The Jacobian formula accounts for possible singular growth. -/
theorem exists_regular_derivative_le_one {F : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hF : MonotoneOn F (Icc a b))
    (hinc : F b - F a ≤ b - a)
    (P : ℝ → Prop) (hPm : MeasurableSet {x | P x})
    (hP : ∀ᵐ x ∂volume.restrict (Ioo a b), P x)
    (hDiff : ∀ᵐ x ∂volume.restrict (Ioo a b), DifferentiableAt ℝ F x) :
    ∃ x : ℝ, x ∈ Ioo a b ∧ P x ∧ DifferentiableAt ℝ F x ∧ deriv F x ≤ 1 := by
  classical
  by_contra H
  let E : Set ℝ := Ioo a b ∩ {x | P x ∧ DifferentiableAt ℝ F x}
  have hEm : MeasurableSet E :=
    measurableSet_Ioo.inter (hPm.inter (measurableSet_of_differentiableAt ℝ F))
  have hEae : E =ᵐ[volume] Ioo a b := by
    have hPa := (ae_restrict_iff' measurableSet_Ioo).mp hP
    have hDa := (ae_restrict_iff' measurableSet_Ioo).mp hDiff
    filter_upwards [hPa, hDa] with x hpx hdx
    apply propext
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hpx hx, hdx hx⟩⟩
  have hvol : volume E = volume (Ioo a b) := measure_congr hEae
  have hE0 : volume E ≠ 0 := by
    rw [hvol, Real.volume_Ioo]
    positivity
  have hderiv (x : ℝ) (hx : x ∈ E) : 1 < deriv F x := by
    apply lt_of_not_ge
    intro hx1
    exact H ⟨x, hx.1, hx.2.1, hx.2.2, hx1⟩
  have hstrict : volume E < ∫⁻ x in E, ENNReal.ofReal (deriv F x) := by
    have hfinite : (∫⁻ _ in E, (1 : ℝ≥0∞)) ≠ ∞ := by
      rw [lintegral_one, Measure.restrict_apply_univ, hvol, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have hlt := setLIntegral_strict_mono (μ := volume) (f := fun _ : ℝ => (1 : ℝ≥0∞))
      hEm hE0 (measurable_deriv F).ennreal_ofReal hfinite
      (Eventually.of_forall (fun x hx => ?_))
    · simpa only [lintegral_one, Measure.restrict_apply_univ] using hlt
    · have hx1 := hderiv x hx
      have hx0 : 0 < deriv F x := by linarith
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_lt_ofReal_iff hx0).mpr hx1
  have hsub : E ⊆ Icc a b := fun x hx => ⟨hx.1.1.le, hx.1.2.le⟩
  have hJac : (∫⁻ x in E, ENNReal.ofReal (deriv F x)) = volume (F '' E) :=
    lintegral_deriv_eq_volume_image_of_monotoneOn hEm
      (fun x hx => hx.2.2.hasDerivAt.hasDerivWithinAt) (hF.mono hsub)
  have himage : F '' E ⊆ Icc (F a) (F b) := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨hF ⟨le_rfl, hab.le⟩ (hsub hx) hx.1.1.le,
      hF (hsub hx) ⟨hab.le, le_rfl⟩ hx.1.2.le⟩
  have hbound : volume (F '' E) ≤ volume E := by
    calc
      volume (F '' E) ≤ volume (Icc (F a) (F b)) := measure_mono himage
      _ = ENNReal.ofReal (F b - F a) := Real.volume_Icc
      _ ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal hinc
      _ = volume E := by rw [hvol, Real.volume_Ioo]
  exact (not_lt_of_ge hbound) (hstrict.trans_eq hJac)

private theorem ae_differentiableAt_of_monotoneOn_Icc {F : ℝ → ℝ} {u v : ℝ}
    (hF : MonotoneOn F (Icc u v)) :
    ∀ᵐ x ∂volume.restrict (Ioo u v), DifferentiableAt ℝ F x := by
  have hFo : MonotoneOn F (Ioo u v) := hF.mono Ioo_subset_Icc_self
  filter_upwards [hFo.ae_differentiableWithinAt measurableSet_Ioo,
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  exact hx.differentiableAt (isOpen_Ioo.mem_nhds hmem)

/-- The nesting constraints and a nonpositive net aspect change supply
a common regular point with nonpositive ordinary aspect derivative. -/
theorem exists_common_shape_derivative {u v : ℝ} (huv : u < v)
    (b a S : ℝ → ℝ)
    (hb : AntitoneOn b (Icc u v))
    (ha : MonotoneOn (fun t => a t + t) (Icc u v))
    (hS : MonotoneOn S (Icc u v))
    (he : (a v - b v) - (a u - b u) ≤ 0) :
    ∃ x : ℝ, x ∈ Ioo u v ∧ DifferentiableAt ℝ b x ∧
      DifferentiableAt ℝ a x ∧ DifferentiableAt ℝ S x ∧
      deriv a x - deriv b x ≤ 0 := by
  have hbDiff : ∀ᵐ x ∂volume.restrict (Ioo u v), DifferentiableAt ℝ b x := by
    filter_upwards [ae_differentiableAt_of_monotoneOn_Icc hb.neg] with x hx
    simpa using hx.neg
  have haDiff : ∀ᵐ x ∂volume.restrict (Ioo u v), DifferentiableAt ℝ a x := by
    filter_upwards [ae_differentiableAt_of_monotoneOn_Icc ha] with x hx
    have hh := hx.sub differentiableAt_id
    change DifferentiableAt ℝ (fun t : ℝ => (a t + t) - t) x at hh
    simpa only [add_sub_cancel_right] using hh
  have hSDiff : ∀ᵐ x ∂volume.restrict (Ioo u v), DifferentiableAt ℝ S x :=
    ae_differentiableAt_of_monotoneOn_Icc hS
  let F (t : ℝ) := a t - b t + t
  have hF : MonotoneOn F (Icc u v) := by
    intro r hr t ht hrt
    have h1 := ha hr ht hrt
    have h2 := hb hr ht hrt
    dsimp only [F]
    linarith
  have hFinc : F v - F u ≤ v - u := by dsimp only [F]; linarith only [he]
  have hFDiff : ∀ᵐ x ∂volume.restrict (Ioo u v), DifferentiableAt ℝ F x := by
    filter_upwards [haDiff, hbDiff] with x hax hbx
    exact (hax.sub hbx).add differentiableAt_id
  let P (x : ℝ) := DifferentiableAt ℝ b x ∧ DifferentiableAt ℝ a x ∧ DifferentiableAt ℝ S x
  have hPm : MeasurableSet {x | P x} :=
    (measurableSet_of_differentiableAt ℝ b).inter
      ((measurableSet_of_differentiableAt ℝ a).inter (measurableSet_of_differentiableAt ℝ S))
  have hP : ∀ᵐ x ∂volume.restrict (Ioo u v), P x := by
    filter_upwards [hbDiff, haDiff, hSDiff] with x hbx hax hSx
    exact ⟨hbx, hax, hSx⟩
  obtain ⟨x, hx, ⟨hbx, hax, hSx⟩, hFx, hle⟩ :=
    exists_regular_derivative_le_one huv hF hFinc P hPm hP hFDiff
  have hFderiv : HasDerivAt F (deriv a x - deriv b x + 1) x :=
    (hax.hasDerivAt.sub hbx.hasDerivAt).add (hasDerivAt_id x)
  rw [hFderiv.deriv] at hle
  exact ⟨x, hx, hbx, hax, hSx, by linarith only [hle]⟩

end Submission.Obl.br3_zero_endpoint_profile_tangent
