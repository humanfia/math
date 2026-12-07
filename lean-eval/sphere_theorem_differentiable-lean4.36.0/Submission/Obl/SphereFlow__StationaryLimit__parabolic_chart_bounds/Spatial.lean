import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Directional

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit time field on spacetime. -/
def timeField : ℝ × E → ℝ × E := fun _ => (1, 0)

/-- A stationary spatial field, lifted to spacetime. -/
def spatialField (A : E → E) : ℝ × E → ℝ × E := fun p => (0, A p.2)

theorem differentiableAt_spatialField {A : E → E} {p : ℝ × E}
    (hA : DifferentiableAt ℝ A p.2) : DifferentiableAt ℝ (spatialField A) p := by
  exact (differentiableAt_const (0 : ℝ)).prodMk (hA.comp p differentiableAt_snd)

theorem contDiffAt_spatialField {A : E → E} {p : ℝ × E}
    (hA : ContDiffAt ℝ ∞ A p.2) : ContDiffAt ℝ ∞ (spatialField A) p := by
  exact contDiffAt_const.prodMk (hA.comp p contDiffAt_snd)

/-- A stationary spatial field commutes with the unit time field. -/
theorem lieBracket_time_spatial {A : E → E} {p : ℝ × E}
    (hA : DifferentiableAt ℝ A p.2) :
    VectorField.lieBracket ℝ timeField (spatialField A) p = 0 := by
  have hs : HasFDerivAt (fun q : ℝ × E => A q.2)
      ((fderiv ℝ A p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) p :=
    hA.hasFDerivAt.comp p hasFDerivAt_snd
  have hl := (hasFDerivAt_const (0 : ℝ) p).prodMk hs
  change fderiv ℝ (fun q : ℝ × E => (0, A q.2)) p (1, 0) -
    fderiv ℝ (fun _ : ℝ × E => ((1 : ℝ), (0 : E))) p (0, A p.2) = 0
  rw [hl.fderiv, fderiv_fun_const]
  simp

/-- Mixed time and stationary-frame derivatives commute. -/
theorem fieldD_time_spatial_comm {A : E → E} {f : ℝ × E → ℝ} {p : ℝ × E}
    (hA : DifferentiableAt ℝ A p.2) (hf : ContDiffAt ℝ ∞ f p) :
    fieldD timeField (fieldD (spatialField A) f) p =
      fieldD (spatialField A) (fieldD timeField f) p := by
  have h := fieldD_comm (X := timeField) (differentiableAt_const ((1 : ℝ), (0 : E)))
    (differentiableAt_spatialField hA) hf
  have hz : fieldD (VectorField.lieBracket ℝ timeField (spatialField A)) f p = 0 := by
    unfold fieldD
    rw [lieBracket_time_spatial hA, map_zero]
  rw [hz] at h
  exact sub_eq_zero.mp h

/-- The time-field derivative is the usual derivative of a time slice. -/
theorem fieldD_time_eq_deriv {f : ℝ × E → ℝ} {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) :
    fieldD timeField f p = deriv (fun t : ℝ => f (t, p.2)) p.1 := by
  have hl : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h := hf.hasFDerivAt.comp_hasDerivAt p.1 hl
  exact h.deriv.symm

/-- A lifted spatial field differentiates the spatial slice. -/
theorem fieldD_spatial_eq_fderiv {A : E → E} {f : ℝ × E → ℝ} {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) :
    fieldD (spatialField A) f p = fderiv ℝ (fun z : E => f (p.1, z)) p.2 (A p.2) := by
  have hl := (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have h := hf.hasFDerivAt.comp p.2 hl
  have he : fderiv ℝ (fun z : E => f (p.1, z)) p.2 =
      (fderiv ℝ f p).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) := by
    convert! h.fderiv using 1
  rw [he]
  simp [fieldD, spatialField]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
