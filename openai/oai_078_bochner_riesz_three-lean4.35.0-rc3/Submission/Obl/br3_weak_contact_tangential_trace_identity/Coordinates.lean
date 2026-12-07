import Mathlib
import Submission.Lib.BR3ContactJump

/-!
The shear and its area preservation are imported from the accepted
`Submission.Lib.BR3ContactJump` library. The reflection chooses the side
of the frozen tangent half-ball.
-/

namespace Submission.Obl.br3_weak_contact_tangential_trace_identity

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Topology

noncomputable abbrev tangentShear (p : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  Submission.Lib.BR3ContactJump.tangentShear p

theorem tangentShear_measurePreserving (p : ℝ) :
    MeasurePreserving (tangentShear p) volume volume :=
  Submission.Lib.BR3ContactJump.tangentShear_measurePreserving p

def sideSign (k : Fin 2) : ℝ := if k = 0 then -1 else 1

lemma abs_sideSign (k : Fin 2) : |sideSign k| = 1 := by
  unfold sideSign
  split_ifs <;> norm_num

lemma sideSign_sq (k : Fin 2) : sideSign k * sideSign k = 1 := by
  unfold sideSign
  split_ifs <;> norm_num

/-- Positive first coordinates parametrize the specified side. -/
noncomputable def tangentCoordinates (p : ℝ) (k : Fin 2) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun q := (sideSign k * q.1 - p * q.2, q.2)
  invFun q := (sideSign k * (q.1 + p * q.2), q.2)
  left_inv q := by
    by_cases hk : k = 0 <;> ext <;> simp [sideSign, hk]
  right_inv q := by
    by_cases hk : k = 0 <;> ext <;> simp [sideSign, hk]
  map_add' q r := by ext <;> dsimp; ring
  map_smul' c q := by ext <;> dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma tangentCoordinates_apply (p : ℝ) (k : Fin 2) (q : ℝ × ℝ) :
    tangentCoordinates p k q = (sideSign k * q.1 - p * q.2, q.2) := rfl

theorem tangentCoordinates_measurePreserving (p : ℝ) (k : Fin 2) :
    MeasurePreserving (tangentCoordinates p k) volume volume := by
  change MeasurePreserving (fun q : ℝ × ℝ => (sideSign k * q.1 - p * q.2, q.2)) volume volume
  by_cases hk : k = 0
  · have hr : MeasurePreserving (fun q : ℝ × ℝ => (-q.1, q.2)) volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
    have h := (tangentShear_measurePreserving p).comp hr
    change MeasurePreserving (fun q : ℝ × ℝ => (-q.1 - p * q.2, q.2)) volume volume at h
    simpa [sideSign, hk] using h
  · have h := tangentShear_measurePreserving p
    change MeasurePreserving (fun q : ℝ × ℝ => (q.1 - p * q.2, q.2)) volume volume at h
    simpa [sideSign, hk] using h

theorem affine_tangentCoordinates_quasiMeasurePreserving
    (x : ℝ × ℝ) (p : ℝ) (k : Fin 2) {h : ℝ} (hh : h ≠ 0) :
    QuasiMeasurePreserving (fun q => x + h • tangentCoordinates p k q) volume volume :=
  (measurePreserving_add_left volume x).quasiMeasurePreserving.comp
    ((quasiMeasurePreserving_smul (volume : Measure (ℝ × ℝ)) hh).comp
      (tangentCoordinates_measurePreserving p k).quasiMeasurePreserving)

end Submission.Obl.br3_weak_contact_tangential_trace_identity
