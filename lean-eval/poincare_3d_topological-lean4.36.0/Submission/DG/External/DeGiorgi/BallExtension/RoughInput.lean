-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/DeGiorgi/BallExtension/Core.lean, DifferentialGeometry/External/DeGiorgi/BallExtension/Geometry.lean, DifferentialGeometry/External/DeGiorgi/BallExtension/RoughInput.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.DeGiorgi.SobolevSpace
import Submission.DG.External.DeGiorgi.UnitBallApproximation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/DeGiorgi/BallExtension/Core.lean ======
section


/-!
# Ball Extension Core

Core definitions and basic algebra for the explicit unit-ball extension operator.
-/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Retraction used for the explicit unit-ball extension operator. -/
def unitBallRetraction (x : E) : E :=
  if ‖x‖ ≤ 1 then
    x
  else if ‖x‖ < 2 then
    (‖x‖ ^ (2 : ℕ))⁻¹ • x
  else
    0

/-- Radial cutoff used for the explicit unit-ball extension operator. -/
def unitBallCutoff (x : E) : ℝ :=
  min 1 (max (2 - ‖x‖) 0)

/-- Explicit unit-ball extension operator. -/
def unitBallExtension (u : E → ℝ) (x : E) : ℝ :=
  unitBallCutoff x * u (unitBallRetraction x)

omit [NeZero d] in
lemma unitBallExtension_zero :
    unitBallExtension (d := d) (fun _ : E => (0 : ℝ)) = fun _ : E => (0 : ℝ) := by
  funext x
  simp [unitBallExtension]

omit [NeZero d] in
lemma unitBallExtension_add (u v : E → ℝ) :
    unitBallExtension (d := d) (fun x => u x + v x) =
      fun x => unitBallExtension (d := d) u x + unitBallExtension (d := d) v x := by
  funext x
  simp [unitBallExtension, mul_add]

omit [NeZero d] in
lemma unitBallExtension_sub (u v : E → ℝ) :
    unitBallExtension (d := d) (fun x => u x - v x) =
      fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x := by
  funext x
  simp [unitBallExtension, sub_eq_add_neg, mul_add]

omit [NeZero d] in
lemma unitBallRetraction_eq_self_of_norm_le_one {x : E} (hx : ‖x‖ ≤ 1) :
    unitBallRetraction (d := d) x = x := by
  simp [unitBallRetraction, hx]

omit [NeZero d] in
lemma unitBallRetraction_eq_self_of_mem_ball {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    unitBallRetraction (d := d) x = x := by
  apply unitBallRetraction_eq_self_of_norm_le_one (d := d)
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact le_of_lt hx

omit [NeZero d] in
lemma unitBallExtension_eq_of_mem_ball {u : E → ℝ} {x : E}
    (hx : x ∈ Metric.ball (0 : E) 1) :
    unitBallExtension (d := d) u x = u x := by
  unfold unitBallExtension unitBallCutoff
  rw [unitBallRetraction_eq_self_of_mem_ball (d := d) hx]
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hgt : 1 < 2 - ‖x‖ := by linarith
  rw [max_eq_left (by positivity), min_eq_left (le_of_lt hgt), one_mul]

omit [NeZero d] in
lemma unitBallRetraction_eq_smul_of_annulus {x : E}
    (h1 : 1 < ‖x‖) (h2 : ‖x‖ < 2) :
    unitBallRetraction (d := d) x = (‖x‖ ^ (2 : ℕ))⁻¹ • x := by
  have hx1 : ¬ ‖x‖ ≤ 1 := by linarith
  simp [unitBallRetraction, hx1, h2]

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/BallExtension/Core.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/BallExtension/Geometry.lean ======
section


/-!
# Ball Extension Geometry

Shell, inversion, derivative, and decomposition lemmas for the explicit
unit-ball extension operator.
-/

noncomputable section

open MeasureTheory Topology Set
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The outer shell on which the explicit unit-ball extension uses sphere inversion. -/
def unitBallOuterShell : Set E := {x : E | 1 < ‖x‖ ∧ ‖x‖ < 2}

/-- The inner shell that is the image of `unitBallOuterShell` under sphere inversion. -/
def unitBallInnerShell : Set E := {x : E | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}

omit [NeZero d] in
lemma measurableSet_unitBallOuterShell : MeasurableSet (unitBallOuterShell (d := d)) := by
  unfold unitBallOuterShell
  exact measurableSet_lt (measurable_const (a := (1 : ℝ))) measurable_norm
    |>.inter (measurableSet_lt measurable_norm (measurable_const (a := (2 : ℝ))))

omit [NeZero d] in
lemma measurableSet_unitBallInnerShell : MeasurableSet (unitBallInnerShell (d := d)) := by
  unfold unitBallInnerShell
  exact measurableSet_lt (measurable_const (a := (1 / 2 : ℝ))) measurable_norm
    |>.inter (measurableSet_lt measurable_norm (measurable_const (a := (1 : ℝ))))

omit [NeZero d] in
lemma mem_unitBallOuterShell {x : E} :
    x ∈ unitBallOuterShell (d := d) ↔ 1 < ‖x‖ ∧ ‖x‖ < 2 := Iff.rfl

omit [NeZero d] in
lemma mem_unitBallInnerShell {x : E} :
    x ∈ unitBallInnerShell (d := d) ↔ (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1 := Iff.rfl

omit [NeZero d] in
lemma unitBallRetraction_eq_inversion_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    unitBallRetraction (d := d) x = EuclideanGeometry.inversion (0 : E) 1 x := by
  rcases hx with ⟨h1, h2⟩
  rw [unitBallRetraction_eq_smul_of_annulus (d := d) h1 h2, EuclideanGeometry.inversion]
  simp [dist_eq_norm, div_eq_mul_inv]

omit [NeZero d] in
lemma inversion_mem_unitBallInnerShell_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    EuclideanGeometry.inversion (0 : E) 1 x ∈ unitBallInnerShell (d := d) := by
  rcases hx with ⟨h1, h2⟩
  rw [mem_unitBallInnerShell]
  constructor
  · have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one h1
    rw [← dist_zero_right (EuclideanGeometry.inversion (0 : E) 1 x),
      EuclideanGeometry.dist_inversion_center (c := (0 : E)) (x := x) (R := (1 : ℝ)),
      dist_zero_right]
    field_simp [hxpos.ne']
    linarith
  · have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one h1
    rw [← dist_zero_right (EuclideanGeometry.inversion (0 : E) 1 x),
      EuclideanGeometry.dist_inversion_center (c := (0 : E)) (x := x) (R := (1 : ℝ)),
      dist_zero_right]
    field_simp [hxpos.ne']
    linarith

omit [NeZero d] in
lemma inversion_mem_unitBallOuterShell_of_mem_innerShell {x : E}
    (hx : x ∈ unitBallInnerShell (d := d)) :
    EuclideanGeometry.inversion (0 : E) 1 x ∈ unitBallOuterShell (d := d) := by
  rcases hx with ⟨h1, h2⟩
  rw [mem_unitBallOuterShell]
  constructor
  · have hxpos : 0 < ‖x‖ := by linarith
    rw [← dist_zero_right (EuclideanGeometry.inversion (0 : E) 1 x),
      EuclideanGeometry.dist_inversion_center (c := (0 : E)) (x := x) (R := (1 : ℝ)),
      dist_zero_right]
    field_simp [hxpos.ne']
    linarith
  · have hxpos : 0 < ‖x‖ := by linarith
    rw [← dist_zero_right (EuclideanGeometry.inversion (0 : E) 1 x),
      EuclideanGeometry.dist_inversion_center (c := (0 : E)) (x := x) (R := (1 : ℝ)),
      dist_zero_right]
    field_simp [hxpos.ne']
    linarith

omit [NeZero d] in
lemma inversion_image_unitBallOuterShell :
    EuclideanGeometry.inversion (0 : E) 1 '' unitBallOuterShell (d := d) =
      unitBallInnerShell (d := d) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact inversion_mem_unitBallInnerShell_of_mem_outerShell (d := d) hx
  · intro hy
    refine ⟨EuclideanGeometry.inversion (0 : E) 1 y, ?_, ?_⟩
    · exact inversion_mem_unitBallOuterShell_of_mem_innerShell (d := d) hy
    · exact EuclideanGeometry.inversion_inversion (c := (0 : E)) (R := (1 : ℝ)) one_ne_zero y

omit [NeZero d] in
lemma inversion_image_unitBallInnerShell :
    EuclideanGeometry.inversion (0 : E) 1 '' unitBallInnerShell (d := d) =
      unitBallOuterShell (d := d) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact inversion_mem_unitBallOuterShell_of_mem_innerShell (d := d) hx
  · intro hy
    refine ⟨EuclideanGeometry.inversion (0 : E) 1 y, ?_, ?_⟩
    · exact inversion_mem_unitBallInnerShell_of_mem_outerShell (d := d) hy
    · exact EuclideanGeometry.inversion_inversion (c := (0 : E)) (R := (1 : ℝ)) one_ne_zero y

omit [NeZero d] in
lemma injOn_inversion_unitBallOuterShell :
    InjOn (EuclideanGeometry.inversion (0 : E) 1) (unitBallOuterShell (d := d)) := by
  exact (EuclideanGeometry.inversion_injective (c := (0 : E)) (R := (1 : ℝ)) one_ne_zero).injOn

omit [NeZero d] in
lemma injOn_inversion_unitBallInnerShell :
    InjOn (EuclideanGeometry.inversion (0 : E) 1) (unitBallInnerShell (d := d)) := by
  exact (EuclideanGeometry.inversion_injective (c := (0 : E)) (R := (1 : ℝ)) one_ne_zero).injOn

omit [NeZero d] in
lemma hasFDerivWithinAt_inversion_unitBallInnerShell {x : E}
    (hx : x ∈ unitBallInnerShell (d := d)) :
    HasFDerivWithinAt (EuclideanGeometry.inversion (0 : E) 1)
      (((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E))
      (unitBallInnerShell (d := d)) x := by
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    rcases hx with ⟨h1, _h2⟩
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  simpa using
    (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx0).hasFDerivWithinAt

omit [NeZero d] in
lemma abs_det_fderiv_inversion_zero_one' {x : E} (hx : x ≠ (0 : E)) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| =
      ((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E := by
  have hfd :
      HasFDerivAt (EuclideanGeometry.inversion (0 : E) 1)
        (((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)) x := by
    simpa using
      (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx)
  have hreflect :
      ((((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).det : ℝ) = -1 := by
    rw [ContinuousLinearMap.det]
    calc
      LinearMap.det ((((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).toLinearMap)
          = (-1 : ℝ) ^ Module.finrank ℝ (((ℝ ∙ x)ᗮ)ᗮ : Submodule ℝ E) := by
              exact ((ℝ ∙ x)ᗮ).det_reflection
      _ = (-1 : ℝ) ^ Module.finrank ℝ (ℝ ∙ x : Submodule ℝ E) := by
            rw [Submodule.orthogonal_orthogonal]
      _ = (-1 : ℝ) ^ (1 : ℕ) := by
            rw [finrank_span_singleton hx]
      _ = -1 := by norm_num
  have hnn : 0 ≤ (((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E : ℝ) := by
    positivity
  calc
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det|
        = |((((1 / dist x (0 : E)) ^ 2) •
            ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).det)| := by
              rw [hfd.fderiv]
    _ = |(((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E) *
          ((((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).det)| := by
            simp [ContinuousLinearMap.det, LinearMap.det_smul]
    _ = |(((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E)| *
          |((((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).det)| := by
            rw [abs_mul]
    _ = (((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E) * 1 := by
          rw [abs_of_nonneg hnn, hreflect]
          norm_num
    _ = ((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E := by ring

omit [NeZero d] in
lemma abs_det_fderiv_inversion_zero_one {x : E} (hx : x ≠ (0 : E)) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| =
      ((1 / ‖x‖) ^ 2) ^ d := by
  simpa [dist_zero_right, finrank_euclideanSpace_fin] using
    abs_det_fderiv_inversion_zero_one' (d := d) hx

omit [NeZero d] in
lemma abs_det_fderiv_inversion_zero_one_le_of_mem_innerShell {x : E}
    (hx : x ∈ unitBallInnerShell (d := d)) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| ≤ (2 : ℝ) ^ (2 * d) := by
  rcases hx with ⟨h1, _h2⟩
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  rw [abs_det_fderiv_inversion_zero_one (d := d) hx0]
  have hnorm_pos : 0 < ‖x‖ := by linarith
  have hbound : (1 / ‖x‖ : ℝ) ≤ 2 := by
    field_simp [hnorm_pos.ne']
    linarith
  calc
    ((1 / ‖x‖) ^ 2) ^ d ≤ (2 ^ 2 : ℝ) ^ d := by
      gcongr
    _ = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul]

omit [NeZero d] in
lemma lintegral_outerShell_comp_inversion_le
    (Φ : E → ℝ≥0∞) :
    ∫⁻ y in unitBallOuterShell (d := d),
        Φ (EuclideanGeometry.inversion (0 : E) 1 y) ∂volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
        ∫⁻ x in unitBallInnerShell (d := d), Φ x ∂volume := by
  let inv : E → E := EuclideanGeometry.inversion (0 : E) 1
  let f' : E → E →L[ℝ] E := fun x =>
    (((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E))
  have himage :
      inv '' unitBallInnerShell (d := d) = unitBallOuterShell (d := d) :=
    inversion_image_unitBallInnerShell (d := d)
  have hcov :=
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := volume) (s := unitBallInnerShell (d := d)) (f := inv) (f' := f')
      measurableSet_unitBallInnerShell
      (fun x hx => by
        simpa [inv, f'] using hasFDerivWithinAt_inversion_unitBallInnerShell (d := d) hx)
      injOn_inversion_unitBallInnerShell
      (fun y => Φ (inv y))
  rw [himage] at hcov
  calc
    ∫⁻ y in unitBallOuterShell (d := d), Φ (EuclideanGeometry.inversion (0 : E) 1 y) ∂volume
        = ∫⁻ x in unitBallInnerShell (d := d), ENNReal.ofReal |(f' x).det| * Φ (inv (inv x))
            ∂volume := by
              simpa [inv] using hcov
    _ ≤ ∫⁻ x in unitBallInnerShell (d := d),
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * Φ (inv (inv x)) ∂volume := by
            refine lintegral_mono_ae ?_
            rw [ae_restrict_iff' measurableSet_unitBallInnerShell]
            refine Filter.Eventually.of_forall ?_
            intro x hx
            have hweight :
                ENNReal.ofReal |(f' x).det| ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) := by
              have hx0 : x ≠ (0 : E) := by
                intro hx0
                have : 0 < ‖x‖ := by
                  rcases hx with ⟨h1, _h2⟩
                  linarith
                simp [hx0] at this
              have hfderiv : f' x = fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x := by
                have hfdx :
                    HasFDerivAt (EuclideanGeometry.inversion (0 : E) 1) (f' x) x := by
                  simpa [f'] using
                    (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx0)
                exact hfdx.fderiv.symm
              exact ENNReal.ofReal_le_ofReal
                (by simpa [hfderiv] using
                  abs_det_fderiv_inversion_zero_one_le_of_mem_innerShell (d := d) hx)
            exact mul_le_mul' hweight le_rfl
    _ = ∫⁻ x in unitBallInnerShell (d := d),
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * Φ x ∂volume := by
            congr with x
            simp [inv, EuclideanGeometry.inversion_inversion, (by norm_num : (1 : ℝ) ≠ 0)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
          ∫⁻ x in unitBallInnerShell (d := d), Φ x ∂volume := by
            rw [lintegral_const_mul']
            simp

omit [NeZero d] in
lemma unitBallCutoff_eq_two_sub_norm_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    unitBallCutoff (d := d) x = 2 - ‖x‖ := by
  rcases hx with ⟨h1, h2⟩
  unfold unitBallCutoff
  have hleft : 2 - ‖x‖ ≤ 1 := by linarith
  have hright : 0 ≤ 2 - ‖x‖ := by linarith
  rw [max_eq_left hright, min_eq_right hleft]

omit [NeZero d] in
lemma norm_fderiv_inversion_zero_one {x : E} (hx : x ≠ (0 : E)) :
    ‖fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x‖ ≤ (1 / ‖x‖) ^ 2 := by
  have hfd :
      HasFDerivAt (EuclideanGeometry.inversion (0 : E) 1)
        (((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)) x := by
    simpa using
      (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx)
  have hreflect :
      ‖((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_le_iff
      (f := ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)) (M := 1) (by positivity)).2 ?_
    intro y
    simp [((ℝ ∙ x)ᗮ).reflection.norm_map y]
  calc
    ‖fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x‖
        = ‖(((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E))‖ := by
            rw [hfd.fderiv]
    _ = |(1 / dist x (0 : E)) ^ 2| * ‖((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |(1 / dist x (0 : E)) ^ 2| * 1 := by
          gcongr
    _ = (1 / ‖x‖) ^ 2 := by
          rw [abs_of_nonneg]
          · simp [dist_zero_right]
          · positivity

omit [NeZero d] in
lemma norm_fderiv_inversion_le_one_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    ‖fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x‖ ≤ 1 := by
  rcases hx with ⟨h1, _h2⟩
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  have hnorm_ge_one : 1 ≤ ‖x‖ := by linarith
  have hle : (1 / ‖x‖ : ℝ) ≤ 1 := by
    simpa [one_div] using (inv_le_one_of_one_le₀ hnorm_ge_one)
  have hsq : (1 / ‖x‖ : ℝ) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ (1 / ‖x‖ : ℝ) := by positivity
    have hsq' := mul_self_le_mul_self hnn hle
    simpa [sq] using hsq'
  exact (norm_fderiv_inversion_zero_one (d := d) hx0).trans hsq

omit [NeZero d] in
lemma isOpen_unitBallOuterShell : IsOpen (unitBallOuterShell (d := d)) := by
  unfold unitBallOuterShell
  exact isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm |>.inter
    (isOpen_lt continuous_norm (continuous_const (y := (2 : ℝ))))

omit [NeZero d] in
lemma hasFDerivAt_unitBallCutoff_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    HasFDerivAt (unitBallCutoff (d := d)) (-(fderiv ℝ (fun y : E => ‖y‖) x)) x := by
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    rcases hx with ⟨h1, _h2⟩
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  have hnorm : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    differentiableAt_id.norm ℝ hx0
  have hfd_annulus :
      HasFDerivAt (fun y : E => 2 - ‖y‖) (-(fderiv ℝ (fun y : E => ‖y‖) x)) x := by
    simpa using hnorm.hasFDerivAt.const_sub (2 : ℝ)
  have heq :
      unitBallCutoff (d := d) =ᶠ[𝓝 x] fun y : E => 2 - ‖y‖ := by
    filter_upwards [isOpen_unitBallOuterShell (d := d) |>.mem_nhds hx] with y hy
    exact unitBallCutoff_eq_two_sub_norm_of_mem_outerShell (d := d) hy
  exact hfd_annulus.congr_of_eventuallyEq heq

lemma norm_fderiv_unitBallCutoff_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    ‖fderiv ℝ (unitBallCutoff (d := d)) x‖ = 1 := by
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    rcases hx with ⟨h1, _h2⟩
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  have hnorm : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    differentiableAt_id.norm ℝ hx0
  have hfd_cutoff :=
    hasFDerivAt_unitBallCutoff_of_mem_outerShell (d := d) hx
  rw [hfd_cutoff.fderiv, norm_neg]
  simpa using norm_fderiv_norm hnorm

lemma norm_fderiv_unitBallExtension_le_of_mem_outerShell
    {u : E → ℝ} (hu : Differentiable ℝ u) {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    ‖fderiv ℝ (unitBallExtension (d := d) u) x‖ ≤
      |u (EuclideanGeometry.inversion (0 : E) 1 x)| +
      ‖fderiv ℝ u (EuclideanGeometry.inversion (0 : E) 1 x)‖ := by
  let inv : E → E := EuclideanGeometry.inversion (0 : E) 1
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    rcases hx with ⟨h1, _h2⟩
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  have hcutoff :
      HasFDerivAt (unitBallCutoff (d := d)) (fderiv ℝ (unitBallCutoff (d := d)) x) x := by
    simpa [(hasFDerivAt_unitBallCutoff_of_mem_outerShell (d := d) hx).fderiv] using
      (hasFDerivAt_unitBallCutoff_of_mem_outerShell (d := d) hx)
  have hinv :
      HasFDerivAt inv (fderiv ℝ inv x) x := by
    simpa [inv, (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx0).fderiv]
      using
      (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx0)
  have hcomp :
      HasFDerivAt (fun y : E => u (inv y))
        ((fderiv ℝ u (inv x)).comp (fderiv ℝ inv x)) x := by
    exact (hu (inv x)).hasFDerivAt.comp x hinv
  have hprod := hcutoff.mul hcomp
  have hext :
      unitBallExtension (d := d) u =ᶠ[𝓝 x] fun y : E => unitBallCutoff y * u (inv y) := by
    filter_upwards [isOpen_unitBallOuterShell (d := d) |>.mem_nhds hx] with y hy
    rw [unitBallExtension, unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hy]
  have hprod_ext :
      HasFDerivAt (unitBallExtension (d := d) u)
        (unitBallCutoff x • ((fderiv ℝ u (inv x)).comp (fderiv ℝ inv x)) +
          u (inv x) • fderiv ℝ (unitBallCutoff (d := d)) x) x := by
    simpa [mul_comm, add_comm, add_left_comm, add_assoc] using hprod.congr_of_eventuallyEq hext
  rw [hprod_ext.fderiv]
  calc
    ‖unitBallCutoff x • (fderiv ℝ u (inv x)).comp (fderiv ℝ inv x) +
        u (inv x) • fderiv ℝ (unitBallCutoff (d := d)) x‖
        ≤ ‖unitBallCutoff x • (fderiv ℝ u (inv x)).comp (fderiv ℝ inv x)‖ +
          ‖u (inv x) • fderiv ℝ (unitBallCutoff (d := d)) x‖ := norm_add_le _ _
    _ = |unitBallCutoff x| * ‖(fderiv ℝ u (inv x)).comp (fderiv ℝ inv x)‖ +
          |u (inv x)| * ‖fderiv ℝ (unitBallCutoff (d := d)) x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |unitBallCutoff x| * (‖fderiv ℝ u (inv x)‖ * ‖fderiv ℝ inv x‖) +
          |u (inv x)| * ‖fderiv ℝ (unitBallCutoff (d := d)) x‖ := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ |unitBallCutoff x| * ‖fderiv ℝ u (inv x)‖ + |u (inv x)| * 1 := by
          gcongr
          · exact mul_le_of_le_one_right (norm_nonneg _) <|
              norm_fderiv_inversion_le_one_of_mem_outerShell (d := d) hx
          · exact by
              rw [norm_fderiv_unitBallCutoff_of_mem_outerShell (d := d) hx]
    _ ≤ ‖fderiv ℝ u (inv x)‖ + |u (inv x)| := by
          have hcut : |unitBallCutoff x| ≤ 1 := by
            have hcut_nonneg : 0 ≤ unitBallCutoff x := by
              unfold unitBallCutoff
              exact le_min (by positivity) (le_max_right _ _)
            rw [abs_of_nonneg hcut_nonneg]
            have hcut_le : unitBallCutoff x ≤ 1 := by
              unfold unitBallCutoff
              exact min_le_left _ _
            exact hcut_le
          nlinarith [norm_nonneg (fderiv ℝ u (inv x)), abs_nonneg (u (inv x))]
    _ = |u (inv x)| + ‖fderiv ℝ u (inv x)‖ := by ring

omit [NeZero d] in
lemma unitBallInnerShell_subset_ball_zero_one :
    unitBallInnerShell (d := d) ⊆ Metric.ball (0 : E) 1 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact hx.2

omit [NeZero d] in
lemma unitBallOuterShell_subset_ball_zero_two :
    unitBallOuterShell (d := d) ⊆ Metric.ball (0 : E) 2 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact hx.2

omit [NeZero d] in
lemma ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere :
    Metric.ball (0 : E) 2 =
      Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d) ∪ Metric.sphere (0 : E) 1 := by
  ext x
  constructor
  · intro hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    by_cases h1 : ‖x‖ < 1
    · exact Or.inl <| Or.inl <| by simpa [Metric.mem_ball, dist_zero_right] using h1
    · have h1' : 1 ≤ ‖x‖ := by linarith
      by_cases h1eq : ‖x‖ = 1
      · exact Or.inr <| by simpa [Metric.mem_sphere, dist_zero_right] using h1eq
      · have h1lt : 1 < ‖x‖ := lt_of_le_of_ne h1' (by simpa [eq_comm] using h1eq)
        exact Or.inl <| Or.inr ⟨h1lt, hx⟩
  · rintro ((hx | hx) | hx)
    · rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      exact lt_trans hx (by norm_num : (1 : ℝ) < 2)
    · rw [Metric.mem_ball, dist_zero_right]
      exact hx.2
    · have hsphere : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      rw [Metric.mem_ball, dist_zero_right]
      linarith

omit [NeZero d] in
lemma disjoint_ball_zero_one_outerShell :
    Disjoint (Metric.ball (0 : E) 1) (unitBallOuterShell (d := d)) := by
  refine disjoint_left.2 ?_
  intro x hx1 hx2
  rw [Metric.mem_ball, dist_zero_right] at hx1
  exact (not_lt_of_ge (le_of_lt hx2.1)) hx1

omit [NeZero d] in
lemma disjoint_ball_zero_one_outerShell_union_sphere :
    Disjoint (Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d)) (Metric.sphere (0 : E) 1) := by
  refine disjoint_left.2 ?_
  intro x hx hs
  rw [Metric.mem_sphere, dist_zero_right] at hs
  rcases hx with hx | hx
  · rw [Metric.mem_ball, dist_zero_right] at hx
    linarith
  · linarith [hx.1]

omit [NeZero d] in
lemma fderiv_unitBallExtension_eq_of_mem_ball
    {u : E → ℝ} {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    fderiv ℝ (unitBallExtension (d := d) u) x = fderiv ℝ u x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  exact unitBallExtension_eq_of_mem_ball (d := d) hy

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/BallExtension/Geometry.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/BallExtension/RoughInput.lean ======
section


/-!
# Ball Extension Rough Input

Analytic bounds, measurable-function interfaces, and rough-input witness
packaging for the explicit unit-ball extension operator.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma lintegral_rpow_abs_unitBallExtension_outerShell_le
    {p : ℝ} (hp : 0 ≤ p) {u : E → ℝ} :
    ∫⁻ x in unitBallOuterShell (d := d),
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume := by
  let Φ : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |u x|) ^ p
  let inv : E → E := EuclideanGeometry.inversion (0 : E) 1
  calc
    ∫⁻ x in unitBallOuterShell (d := d),
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume
      ≤ ∫⁻ x in unitBallOuterShell (d := d), Φ (inv x) ∂volume := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_unitBallOuterShell]
          refine Filter.Eventually.of_forall ?_
          intro x hx
          have hcut_nonneg : 0 ≤ unitBallCutoff (d := d) x := by
            unfold unitBallCutoff
            exact le_min (by positivity) (le_max_right _ _)
          have hcut_le : unitBallCutoff (d := d) x ≤ 1 := by
            unfold unitBallCutoff
            exact min_le_left _ _
          have hcut_abs : |unitBallCutoff (d := d) x| ≤ 1 := by
            rw [abs_of_nonneg hcut_nonneg]
            exact hcut_le
          have hnorm :
              |unitBallExtension (d := d) u x| ≤ |u (inv x)| := by
            rw [unitBallExtension, unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hx]
            calc
              |unitBallCutoff (d := d) x * u (inv x)|
                  = |unitBallCutoff (d := d) x| * |u (inv x)| := by rw [abs_mul]
              _ ≤ 1 * |u (inv x)| := by
                    gcongr
              _ = |u (inv x)| := by ring
          exact ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal hnorm) hp
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
          ∫⁻ x in unitBallInnerShell (d := d), Φ x ∂volume := by
            simpa [Φ, inv] using
              lintegral_outerShell_comp_inversion_le (d := d) (Φ := Φ)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
          ∫⁻ x in Metric.ball (0 : E) 1, Φ x ∂volume := by
            exact mul_le_mul_right (lintegral_mono_set
              (unitBallInnerShell_subset_ball_zero_one (d := d)))
              _

private lemma lintegral_rpow_abs_unitBallExtension_ball_two_le
    {p : ℝ} (hp : 0 ≤ p) {u : E → ℝ} :
    ∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume := by
  let F : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p
  let G : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |u x|) ^ p
  have hsphere_zero : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  have hball :
      ∫⁻ x in Metric.ball (0 : E) 1, F x ∂volume =
        ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
    refine lintegral_congr_ae ?_
    exact (ae_restrict_iff' measurableSet_ball).2 <| Filter.Eventually.of_forall <| fun x hx => by
      simp [F, G, unitBallExtension_eq_of_mem_ball (d := d) hx]
  calc
    ∫⁻ x in Metric.ball (0 : E) 2, F x ∂volume
        = ∫⁻ x in (Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d)) ∪ Metric.sphere (0 : E) 1,
            F x ∂volume := by
              rw [ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere (d := d)]
    _ = ∫⁻ x in Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d), F x ∂volume +
          ∫⁻ x in Metric.sphere (0 : E) 1, F x ∂volume := by
            rw [lintegral_union Metric.isClosed_sphere.measurableSet
              (disjoint_ball_zero_one_outerShell_union_sphere (d := d))]
    _ = ∫⁻ x in Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d), F x ∂volume := by
          rw [setLIntegral_measure_zero _ _ hsphere_zero, add_zero]
    _ = ∫⁻ x in Metric.ball (0 : E) 1, F x ∂volume +
          ∫⁻ x in unitBallOuterShell (d := d), F x ∂volume := by
            rw [lintegral_union measurableSet_unitBallOuterShell
              (disjoint_ball_zero_one_outerShell (d := d))]
    _ ≤ ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume +
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
            ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
              rw [hball]
              gcongr
              exact lintegral_rpow_abs_unitBallExtension_outerShell_le (d := d) hp
    _ = (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
          ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
            ring

private lemma lintegral_rpow_norm_fderiv_unitBallExtension_outerShell_le
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫⁻ x in unitBallOuterShell (d := d),
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
        (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
         ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
  let Φu : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |u x|) ^ p
  let ΦDu : E → ℝ≥0∞ := fun x => (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p
  let Ψ : E → ℝ≥0∞ := fun x => (2 : ℝ≥0∞) ^ (p - 1) * (Φu x + ΦDu x)
  let inv : E → E := EuclideanGeometry.inversion (0 : E) 1
  have huDiff : Differentiable ℝ u := hu.differentiable_one
  have hPhiDu_m : Measurable ΦDu := by
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((hu.continuous_fderiv one_ne_zero).measurable.norm.ennreal_ofReal)
  calc
    ∫⁻ x in unitBallOuterShell (d := d),
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume
      ≤ ∫⁻ x in unitBallOuterShell (d := d), Ψ (inv x) ∂volume := by
            refine lintegral_mono_ae ?_
            rw [ae_restrict_iff' measurableSet_unitBallOuterShell]
            refine Filter.Eventually.of_forall ?_
            intro x hx
            have hpoint :
                ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖
                  ≤ ENNReal.ofReal |u (inv x)| +
                    ENNReal.ofReal ‖fderiv ℝ u (inv x)‖ := by
              have hle := norm_fderiv_unitBallExtension_le_of_mem_outerShell (d := d) huDiff hx
              exact by
                rw [← ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _)]
                exact ENNReal.ofReal_le_ofReal hle
            calc
              (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p
                  ≤ (ENNReal.ofReal |u (inv x)| + ENNReal.ofReal ‖fderiv ℝ u (inv x)‖) ^ p := by
                    exact ENNReal.rpow_le_rpow hpoint (by positivity)
              _ ≤ (2 : ℝ≥0∞) ^ (p - 1) *
                    ((ENNReal.ofReal |u (inv x)|) ^ p +
                      (ENNReal.ofReal ‖fderiv ℝ u (inv x)‖) ^ p) := by
                        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
              _ = Ψ (inv x) := by
                    simp [Ψ, Φu, ΦDu]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
          ∫⁻ x in unitBallInnerShell (d := d), Ψ x ∂volume := by
            simpa [Ψ, inv] using lintegral_outerShell_comp_inversion_le (d := d) (Φ := Ψ)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * ((2 : ℝ≥0∞) ^ (p - 1) *
          ∫⁻ x in unitBallInnerShell (d := d), (Φu x + ΦDu x) ∂volume) := by
            rw [lintegral_const_mul']
            simp
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          ∫⁻ x in unitBallInnerShell (d := d), (Φu x + ΦDu x) ∂volume := by
            ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in unitBallInnerShell (d := d), Φu x ∂volume +
           ∫⁻ x in unitBallInnerShell (d := d), ΦDu x ∂volume) := by
            congr 2
            rw [lintegral_add_right' _ hPhiDu_m.aemeasurable.restrict]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, Φu x ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1, ΦDu x ∂volume) := by
            have hsum :
                ∫⁻ x in unitBallInnerShell (d := d), Φu x ∂volume +
                    ∫⁻ x in unitBallInnerShell (d := d), ΦDu x ∂volume
                  ≤ ∫⁻ x in Metric.ball (0 : E) 1, Φu x ∂volume +
                    ∫⁻ x in Metric.ball (0 : E) 1, ΦDu x ∂volume := by
              exact add_le_add
                (lintegral_mono_set (unitBallInnerShell_subset_ball_zero_one (d := d)))
                (lintegral_mono_set (unitBallInnerShell_subset_ball_zero_one (d := d)))
            gcongr

private lemma lintegral_rpow_norm_fderiv_unitBallExtension_ball_two_le
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
  let F : E → ℝ≥0∞ := fun x => (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p
  let G : E → ℝ≥0∞ := fun x => (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p
  have hsphere_zero : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  have hball :
      ∫⁻ x in Metric.ball (0 : E) 1, F x ∂volume =
        ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
    refine lintegral_congr_ae ?_
    exact (ae_restrict_iff' measurableSet_ball).2 <| Filter.Eventually.of_forall <| fun x hx => by
      simp [F, G, fderiv_unitBallExtension_eq_of_mem_ball (d := d) hx]
  calc
    ∫⁻ x in Metric.ball (0 : E) 2, F x ∂volume
        = ∫⁻ x in (Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d)) ∪ Metric.sphere (0 : E) 1,
            F x ∂volume := by
              rw [ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere (d := d)]
    _ = ∫⁻ x in Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d), F x ∂volume +
          ∫⁻ x in Metric.sphere (0 : E) 1, F x ∂volume := by
            rw [lintegral_union Metric.isClosed_sphere.measurableSet
              (disjoint_ball_zero_one_outerShell_union_sphere (d := d))]
    _ = ∫⁻ x in Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d), F x ∂volume := by
          rw [setLIntegral_measure_zero _ _ hsphere_zero, add_zero]
    _ = ∫⁻ x in Metric.ball (0 : E) 1, F x ∂volume +
          ∫⁻ x in unitBallOuterShell (d := d), F x ∂volume := by
            rw [lintegral_union measurableSet_unitBallOuterShell
              (disjoint_ball_zero_one_outerShell (d := d))]
    _ ≤ (∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume) +
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
              rw [hball]
              gcongr
              exact lintegral_rpow_norm_fderiv_unitBallExtension_outerShell_le (d := d) hp hu

theorem smooth_unitBallExtension_W1p_estimate
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume
    ∧
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume)
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
  exact ⟨lintegral_rpow_abs_unitBallExtension_ball_two_le (d := d) (by linarith : 0 ≤ p),
    lintegral_rpow_norm_fderiv_unitBallExtension_ball_two_le (d := d) hp hu⟩

private theorem smooth_unitBallExtension_fun_sub_estimate
    {p : ℝ} (hp : 1 ≤ p) {u v : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal |unitBallExtension (d := d) u x - unitBallExtension (d := d) v x|) ^ p
          ∂volume)
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x - v x|) ^ p ∂volume := by
  simpa [unitBallExtension_sub (d := d) u v] using
    (smooth_unitBallExtension_W1p_estimate (d := d) (p := p) hp (u := fun x => u x - v x)
      (hu.sub hv)).1

private theorem smooth_unitBallExtension_grad_sub_estimate
    {p : ℝ} (hp : 1 ≤ p) {u v : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal ‖fderiv ℝ (fun y => unitBallExtension (d := d) u y -
            unitBallExtension (d := d) v y) x‖) ^ p ∂volume)
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ (fun y => u y - v y) x‖) ^ p
            ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x - v x|) ^ p ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1,
             (ENNReal.ofReal ‖fderiv ℝ (fun y => u y - v y) x‖) ^ p ∂volume) := by
  simpa [unitBallExtension_sub (d := d) u v] using
    (smooth_unitBallExtension_W1p_estimate (d := d) (p := p) hp (u := fun x => u x - v x)
      (hu.sub hv)).2

def smoothUnitBallExtensionGrad (u : E → ℝ) : E → E :=
  fun x => WithLp.toLp 2 fun i =>
    (fderiv ℝ (unitBallExtension (d := d) u) x) (EuclideanSpace.single i 1)

def unitBallShellFormula (u : E → ℝ) : E → ℝ :=
  fun x => (2 - ‖x‖) * u (EuclideanGeometry.inversion (0 : E) 1 x)

omit [NeZero d] in
lemma unitBallExtension_eq_shellFormula_of_mem_outerShell
    {u : E → ℝ} {x : E} (hx : x ∈ unitBallOuterShell (d := d)) :
    unitBallExtension (d := d) u x = unitBallShellFormula (d := d) u x := by
  rw [unitBallExtension, unitBallCutoff_eq_two_sub_norm_of_mem_outerShell (d := d) hx,
    unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hx, unitBallShellFormula]

omit [NeZero d] in
lemma contDiffOn_unitBallShellFormula
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiffOn ℝ 1 (unitBallShellFormula (d := d) u) (unitBallOuterShell (d := d)) := by
  have hnorm :
      ContDiffOn ℝ 1 (fun x : E => ‖x‖) (unitBallOuterShell (d := d)) := by
    refine ContDiffOn.norm (𝕜 := ℝ) contDiffOn_id ?_
    intro x hx
    have hx0 : 0 < ‖x‖ := by linarith [hx.1]
    intro hxz
    simp [hxz] at hx0
  have hscalar :
      ContDiffOn ℝ 1 (fun x : E => 2 - ‖x‖) (unitBallOuterShell (d := d)) :=
    contDiffOn_const.sub hnorm
  have hinv :
      ContDiffOn ℝ 1 (fun x : E => EuclideanGeometry.inversion (0 : E) 1 x)
        (unitBallOuterShell (d := d)) := by
    have hne : ∀ x ∈ unitBallOuterShell (d := d), ‖x‖ ≠ 0 := by
      intro x hx
      exact ne_of_gt (by linarith [hx.1])
    have hfactor : ContDiffOn ℝ 1 (fun x : E => (1 / ‖x‖) ^ (2 : ℕ))
        (unitBallOuterShell (d := d)) :=
      (contDiffOn_const.div hnorm hne).pow 2
    have hscaled : ContDiffOn ℝ 1 (fun x : E => (1 / ‖x‖) ^ (2 : ℕ) • x)
        (unitBallOuterShell (d := d)) :=
      contDiff_smul.comp_contDiffOn (hfactor.prodMk contDiffOn_id)
    exact hscaled.congr fun x hx => by
      rw [EuclideanGeometry.inversion, dist_zero_right]
      simp only [vsub_eq_sub, vadd_eq_add, sub_zero, add_zero]
  exact hscalar.mul (hu.comp_contDiffOn hinv)

omit [NeZero d] in
private lemma tendsto_integral_mul_of_eLpNorm_tendsto_zero_p
    {μ : Measure E} {f : E → ℝ} {g : ℕ → E → ℝ} {p q : ℝ}
    (hpq : p⁻¹ + q⁻¹ = 1) (hp : 1 < p) (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) μ)
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ)
    (hlim : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, f x * g n x ∂μ) atTop (nhds 0) := by
  have hpqR : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, hpq⟩
  let C : ℝ := MeasureTheory.lpNorm f (ENNReal.ofReal q) μ
  have hlim' : Tendsto (fun n => MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop
    (nhds 0) := by
    have hlim_toReal :
        Tendsto (fun n => (eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) atTop (nhds 0) :=
      (ENNReal.tendsto_toReal_zero_iff (fun n => (hg n).eLpNorm_ne_top)).2 hlim
    have hEq :
        (fun n => (eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) =
          (fun n => MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) := by
      funext n
      exact MeasureTheory.toReal_eLpNorm
    simpa [hEq] using hlim_toReal
  have hbound :
      ∀ n, |∫ x, f x * g n x ∂μ| ≤ C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ := by
    intro n
    have h_int :
        |∫ x, f x * g n x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := by
      calc
        |∫ x, f x * g n x ∂μ| = ‖∫ x, f x * g n x ∂μ‖ := by rw [Real.norm_eq_abs]
        _ ≤ ∫ x, ‖f x * g n x‖ ∂μ := by
          simpa using norm_integral_le_integral_norm (μ := μ) (f := fun x => f x * g n x)
        _ = ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := by simp_rw [norm_mul]
    have h_holder :=
      MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
        (μ := μ) (f := f) (g := g n) (p := q) (q := p) hpqR.symm hf (hg n)
    have hp0 : ENNReal.ofReal p ≠ 0 := by
      intro hp0'
      have : p ≤ 0 := by simpa [ENNReal.ofReal_eq_zero] using hp0'
      linarith
    have hq0 : ENNReal.ofReal q ≠ 0 := by
      intro hq0'
      have : q ≤ 0 := by simpa [ENNReal.ofReal_eq_zero] using hq0'
      linarith
    have h_f_lp :
        MeasureTheory.lpNorm f (ENNReal.ofReal q) μ =
          (∫ x, ‖f x‖ ^ q ∂μ) ^ q⁻¹ := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using
        (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
          (μ := μ) (p := ENNReal.ofReal q) (f := f) hq0 (by simp) hf.aestronglyMeasurable)
    have h_g_lp :
        MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ =
          (∫ x, ‖g n x‖ ^ p ∂μ) ^ p⁻¹ := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using
        (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
          (μ := μ) (p := ENNReal.ofReal p) (f := g n) hp0 (by simp) (hg n).aestronglyMeasurable)
    calc
      |∫ x, f x * g n x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := h_int
      _ ≤ C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ := by
        simpa [C, h_f_lp, h_g_lp, mul_comm, mul_left_comm, mul_assoc] using h_holder
  have h_upper :
      Tendsto (fun n => C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0) := by
    simpa using Tendsto.const_mul C hlim'
  have h_abs :
      Tendsto (fun n => |∫ x, f x * g n x ∂μ|) atTop (nhds 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound h_upper
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h_abs

/-- Zero-extension of a compactly supported local `W₀^{1,p}` witness to all of
`ℝ^d`. -/
theorem zeroExtend_memW01p_p
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ}
    (hv : MemW01p (ENNReal.ofReal p) v Ω) :
    MemW01p (ENNReal.ofReal p) (Ω.indicator v) Set.univ := by
  classical
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  let hw : MemW1pWitness (ENNReal.ofReal p) v Ω := Classical.choose hv.2
  let hExφ := Classical.choose_spec hv.2
  let φ : ℕ → E → ℝ := Classical.choose hExφ
  have hφspec := Classical.choose_spec hExφ
  have hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) := hφspec.1
  have hφ_compact : ∀ n, HasCompactSupport (φ n) := hφspec.2.1
  have hφ_sub : ∀ n, tsupport (φ n) ⊆ Ω := hφspec.2.2.1
  have hφ_fun :
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) := hφspec.2.2.2.1
  have hφ_grad :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0) := hφspec.2.2.2.2
  let hwExt := zeroExtendMemW1pWitnessP (d := d) hΩ hp hv hw
  refine ⟨hwExt.memW1p, hwExt, φ, hφ_smooth, hφ_compact, ?_, ?_, ?_⟩
  · intro n
    simp
  · have hEq :
        (fun n => eLpNorm (fun x => φ n x - Ω.indicator v x) (ENNReal.ofReal p) volume) =
          fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω) := by
      funext n
      have hFn :
          (fun x => φ n x - Ω.indicator v x) =
            Ω.indicator (fun x => φ n x - v x) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [hx]
        · have hφx : φ n x = 0 := zero_outside_of_tsupport_subset (Ω := Ω) (hφ_sub n) hx
          simp [hx, hφx]
      rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
        (μ := volume) (s := Ω) (p := ENNReal.ofReal p) hΩ_meas.nullMeasurableSet]
    rw [Measure.restrict_univ, hEq]
    simpa using hφ_fun
  · intro i
    have hEq :
        (fun n =>
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwExt.weakGrad x i)
            (ENNReal.ofReal p) volume) =
          fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω) := by
      funext n
      have hFn :
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwExt.weakGrad x i) =
            Ω.indicator
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [hwExt, zeroExtendMemW1pWitnessP, hx]
        · have hdx :
              (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) = 0 := by
            exact fderiv_apply_zero_outside_of_tsupport_subset (Ω := Ω) (hf := hφ_smooth n)
              (hsub := hφ_sub n) hx i
          simp [hwExt, zeroExtendMemW1pWitnessP, hx, hdx]
      rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
        (μ := volume) (s := Ω) (p := ENNReal.ofReal p) hΩ_meas.nullMeasurableSet]
    rw [Measure.restrict_univ, hEq]
    simpa using hφ_grad i

/-- Global smooth compactly supported approximation for a local witness whose
support is already compactly contained in the source open set. -/
theorem exists_global_smooth_W1p_approx_of_localizedWitness
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Ω)
    (hu_compact : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ Ω) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
                Ω.indicator (fun y => hw.weakGrad y i) x)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) := by
  have hu0 : MemW01p (ENNReal.ofReal p) u Ω :=
    memW01p_of_memW1p_of_tsupport_subset hΩ hp hw.memW1p hu_compact hu_sub
  let hwExt := zeroExtendMemW1pWitnessP (d := d) hΩ hp hu0 hw
  have hu_eq_ind : Ω.indicator u = u := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · simp [hx, zero_outside_of_tsupport_subset (Ω := Ω) hu_sub hx]
  have huExt0 : MemW01p (ENNReal.ofReal p) (Ω.indicator u) Set.univ :=
    zeroExtend_memW01p_p (d := d) hΩ hp hu0
  rcases huExt0.2 with ⟨hw0, φ, hφ_smooth, hφ_compact, hφ_sub, hφ_fun, hφ_grad⟩
  refine ⟨φ, hφ_smooth, hφ_compact, ?_, ?_⟩
  · simpa [hu_eq_ind] using hφ_fun
  · intro i
    have hp_le : 1 ≤ p := le_of_lt hp
    have hcomp :
        (fun x => hw0.weakGrad x i) =ᵐ[volume.restrict Set.univ]
          (fun x => (Ω.indicator (fun y => hw.weakGrad y i)) x) := by
      filter_upwards [MemW1pWitness.ae_eq_p (d := d) isOpen_univ hp_le hw0 hwExt] with x hx
      simpa [zeroExtendMemW1pWitnessP, hwExt] using congrArg (fun z : E => z i) hx
    have hEqSeq :
        (fun n =>
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
              Ω.indicator (fun y => hw.weakGrad y i) x)
            (ENNReal.ofReal p) volume) =
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw0.weakGrad x i)
              (ENNReal.ofReal p) volume) := by
      funext n
      refine eLpNorm_congr_ae ?_
      have hcomp' :
          (fun x => hw0.weakGrad x i) =ᵐ[volume]
            (fun x => (Ω.indicator (fun y => hw.weakGrad y i)) x) := by
        simpa [Measure.restrict_univ] using hcomp
      filter_upwards [hcomp'] with x hx
      simp [hx]
    rw [hEqSeq]
    simpa [Measure.restrict_univ] using hφ_grad i

/-- Explicit `L^p` constant from the unit-ball extension estimate. -/
abbrev CUnitBallExtensionFun (d : ℕ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))

/-- Explicit gradient-side constant from the smooth unit-ball extension estimate. -/
abbrev CUnitBallExtensionGrad (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1)

omit [NeZero d] in
lemma unitBallCutoff_eq_zero_of_two_le_norm {x : E} (hx : 2 ≤ ‖x‖) :
    unitBallCutoff (d := d) x = 0 := by
  unfold unitBallCutoff
  rw [max_eq_right (by linarith), min_eq_right (by positivity)]

omit [NeZero d] in
lemma unitBallExtension_eq_zero_of_two_le_norm {u : E → ℝ} {x : E}
    (hx : 2 ≤ ‖x‖) :
    unitBallExtension (d := d) u x = 0 := by
  rw [unitBallExtension, unitBallCutoff_eq_zero_of_two_le_norm (d := d) hx, zero_mul]

omit [NeZero d] in
private lemma unitBallExtension_eq_zero_of_not_mem_closedBall_two {u : E → ℝ} {x : E}
    (hx : x ∉ Metric.closedBall (0 : E) 2) :
    unitBallExtension (d := d) u x = 0 := by
  apply unitBallExtension_eq_zero_of_two_le_norm (d := d)
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  linarith

omit [NeZero d] in
lemma unitBallExtension_hasCompactSupport (u : E → ℝ) :
    HasCompactSupport (unitBallExtension (d := d) u) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : E) 2) isClosed_closedBall
  intro x hx
  exact unitBallExtension_eq_zero_of_not_mem_closedBall_two (d := d) hx

omit [NeZero d] in
theorem norm_fderiv_eq_norm_partials_local
    {f : E → ℝ} {x : E} :
    ‖fderiv ℝ f x‖ =
      ‖WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1))‖ := by
  let v : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
  have hv :
      v = WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)) := by
    have hv_map : (InnerProductSpace.toDual ℝ E) v = fderiv ℝ f x := by
      simp [v]
    ext i
    calc
      v i = inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
        simpa using
          (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) v).symm
      _ = ((InnerProductSpace.toDual ℝ E) v) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [InnerProductSpace.toDual_apply_apply]
      _ = (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [hv_map]
      _ = (WithLp.toLp 2
            (fun j => (fderiv ℝ f x) (EuclideanSpace.single j 1))) i := by
        rfl
  calc
    ‖fderiv ℝ f x‖ = ‖v‖ := by
      simp [v]
    _ = ‖WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1))‖ := by
      rw [hv]

omit [NeZero d] in
theorem aestronglyMeasurable_euclidean_of_components_local
    {G : E → E}
    (hG_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume) :
    AEStronglyMeasurable G volume := by
  have h_ofLp : AEMeasurable (fun x => (WithLp.ofLp (G x) : Fin d → ℝ)) volume := by
    rw [aemeasurable_pi_iff]
    intro i
    simpa using (hG_comp i).aemeasurable
  have h_toLp_cont : Continuous (fun x : Fin d → ℝ => WithLp.toLp 2 x) := by
    simpa using (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  have h_toLp_meas : Measurable (fun x : Fin d → ℝ => WithLp.toLp 2 x) := h_toLp_cont.measurable
  have h_id : (fun x => WithLp.toLp 2 (WithLp.ofLp (G x))) = G := by
    funext x
    simp
  exact (h_toLp_meas.comp_aemeasurable h_ofLp).aestronglyMeasurable.congr <| EventuallyEq.of_eq h_id

private theorem eLpNorm_le_of_lintegral_rpow_ofReal_le
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {f : α → F} {A : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ)
    (hA : ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ ≤ A) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ A ^ (1 / p) := by
  have hp0 : (ENNReal.ofReal p) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hptop : (ENNReal.ofReal p) ≠ ∞ := by
    simp
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf]
  have hp_nonneg : 0 ≤ 1 / p := by
    positivity
  simpa [ENNReal.toReal_ofReal (le_of_lt hp)] using ENNReal.rpow_le_rpow hA hp_nonneg

theorem lintegral_rpow_norm_eq_eLpNorm_pow
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {f : α → F}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  let pnn : ℝ≥0 := Real.toNNReal p
  have hpnn0 : pnn ≠ 0 := by
    intro hzero
    have hp_nonpos : p ≤ 0 := Real.toNNReal_eq_zero.mp hzero
    linarith
  have hpnn_real : (pnn : ℝ) = p := by
    simp [pnn, Real.toNNReal_of_nonneg (le_of_lt hp)]
  have hpnn_enn : (pnn : ℝ≥0∞) = ENNReal.ofReal p := by
    change (Real.toNNReal p : ℝ≥0∞) = ENNReal.ofReal p
    rfl
  calc
    ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ
      = ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ (pnn : ℝ) ∂μ := by simp [hpnn_real]
    _ = eLpNorm f (pnn : ℝ≥0∞) μ ^ (pnn : ℝ) := by
      simpa using
        (MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := pnn) hpnn0 hf).symm
    _ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by simp [hpnn_real, hpnn_enn]

private lemma lintegral_rpow_abs_unitBallExtension_ball_two_le_local
    {p : ℝ} (hp : 0 ≤ p) {u : E → ℝ} :
    ∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume := by
  let F : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p
  let G : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |u x|) ^ p
  have hsphere_zero : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  have hball :
      ∫⁻ x in Metric.ball (0 : E) 1, F x ∂volume =
        ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
    refine lintegral_congr_ae ?_
    exact (ae_restrict_iff' measurableSet_ball).2 <| Filter.Eventually.of_forall <| fun x hx => by
      simp [F, G, unitBallExtension_eq_of_mem_ball (d := d) hx]
  calc
    ∫⁻ x in Metric.ball (0 : E) 2, F x ∂volume
        = ∫⁻ x in (Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d)) ∪ Metric.sphere (0 : E) 1,
            F x ∂volume := by
              rw [ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere (d := d)]
    _ = ∫⁻ x in Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d), F x ∂volume +
          ∫⁻ x in Metric.sphere (0 : E) 1, F x ∂volume := by
            rw [lintegral_union Metric.isClosed_sphere.measurableSet
              (disjoint_ball_zero_one_outerShell_union_sphere (d := d))]
    _ = ∫⁻ x in Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d), F x ∂volume := by
          rw [setLIntegral_measure_zero _ _ hsphere_zero, add_zero]
    _ = ∫⁻ x in Metric.ball (0 : E) 1, F x ∂volume +
          ∫⁻ x in unitBallOuterShell (d := d), F x ∂volume := by
            rw [lintegral_union measurableSet_unitBallOuterShell
              (disjoint_ball_zero_one_outerShell (d := d))]
    _ ≤ ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume +
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
            ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
              rw [hball]
              gcongr
              exact lintegral_rpow_abs_unitBallExtension_outerShell_le (d := d) hp
    _ = (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
          ∫⁻ x in Metric.ball (0 : E) 1, G x ∂volume := by
          ring

lemma lintegral_rpow_abs_unitBallExtension_sub_le_local
    {p : ℝ} (hp : 0 < p) {u v : E → ℝ} :
    ∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x -
        unitBallExtension (d := d) v x|) ^ p ∂volume
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x - v x|) ^ p ∂volume := by
  have hsupport :
      (fun x => (ENNReal.ofReal |unitBallExtension (d := d) u x -
        unitBallExtension (d := d) v x|) ^ p) =
        (Metric.ball (0 : E) 2).indicator
          (fun x => (ENNReal.ofReal |unitBallExtension (d := d) u x -
            unitBallExtension (d := d) v x|) ^ p) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : E) 2
    · simp [hx]
    · have hnorm : 2 ≤ ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hx
        linarith
      have hu0 : unitBallExtension (d := d) u x = 0 :=
        unitBallExtension_eq_zero_of_two_le_norm (d := d) (u := u) hnorm
      have hv0 : unitBallExtension (d := d) v x = 0 :=
        unitBallExtension_eq_zero_of_two_le_norm (d := d) (u := v) hnorm
      simp [hx, hu0, hv0, hp]
  calc
    ∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x -
        unitBallExtension (d := d) v x|) ^ p ∂volume
        = ∫⁻ x, (Metric.ball (0 : E) 2).indicator
            (fun x => (ENNReal.ofReal |unitBallExtension (d := d) u x -
              unitBallExtension (d := d) v x|) ^ p) x ∂volume := by
          simpa using congrArg (fun g : E → ℝ≥0∞ => ∫⁻ x, g x ∂volume) hsupport
    _ = ∫⁻ x in Metric.ball (0 : E) 2,
          (ENNReal.ofReal |unitBallExtension (d := d) u x -
            unitBallExtension (d := d) v x|) ^ p ∂volume := by
          exact MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet _
    _ ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
          ∫⁻ x in Metric.ball (0 : E) 1,
            (ENNReal.ofReal |u x - v x|) ^ p ∂volume := by
          simpa [unitBallExtension_sub (d := d) u v] using
            lintegral_rpow_abs_unitBallExtension_ball_two_le_local (d := d) hp.le
              (u := fun x => u x - v x)

private theorem tendsto_pair_sum_atTop_zero
    {a : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (nhds 0)) :
    Tendsto (fun nm : ℕ × ℕ => a nm.1 + a nm.2) atTop (nhds 0) := by
  rw [← Filter.prod_atTop_atTop_eq]
  simpa using (ha.comp Filter.tendsto_fst).add (ha.comp Filter.tendsto_snd)

theorem tendsto_zero_of_le_pair_sum
    {b : ℕ × ℕ → ℝ≥0∞} {a : ℕ → ℝ≥0∞}
    (hb : ∀ nm : ℕ × ℕ, b nm ≤ a nm.1 + a nm.2)
    (ha : Tendsto a atTop (nhds 0)) :
    Tendsto b atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pair_sum_atTop_zero ha) (fun _ => bot_le) hb

omit [NeZero d] in
private theorem measurable_unitBallRetraction :
    Measurable (unitBallRetraction (d := d)) := by
  classical
  unfold unitBallRetraction
  refine Measurable.piecewise (measurableSet_le measurable_norm measurable_const) measurable_id ?_
  refine Measurable.piecewise (measurableSet_lt measurable_norm measurable_const) ?_
    measurable_const
  exact ((measurable_norm.pow_const 2).inv).smul measurable_id

omit [NeZero d] in
private theorem measurable_unitBallCutoff :
    Measurable (unitBallCutoff (d := d)) := by
  unfold unitBallCutoff
  exact measurable_const.min ((measurable_const.sub measurable_norm).max measurable_const)

omit [NeZero d] in
theorem measurable_unitBallExtension
    {u : E → ℝ} (hu : Measurable u) :
    Measurable (unitBallExtension (d := d) u) := by
  unfold unitBallExtension
  exact (measurable_unitBallCutoff (d := d)).mul (hu.comp (measurable_unitBallRetraction (d := d)))

/-- AEStronglyMeasurable for unitBallExtension of rough u.
Uses measurable representative + ae_eq transfer. -/
theorem aestronglyMeasurable_unitBallExtension_of_memLp
    {p : ℝ≥0∞} {u : E → ℝ}
    (hu : MemLp u p (volume.restrict (Metric.ball (0 : E) 1))) :
    AEStronglyMeasurable (unitBallExtension (d := d) u) volume := by
  -- Get measurable representative
  let u' := hu.aestronglyMeasurable.mk u
  have hu'_meas : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu'_ae : u =ᵐ[volume.restrict (Metric.ball (0 : E) 1)] u' :=
    hu.aestronglyMeasurable.ae_eq_mk
  -- unitBallExtension u' is measurable
  have hext_meas : Measurable (unitBallExtension (d := d) u') :=
    measurable_unitBallExtension (d := d) hu'_meas
  -- unitBallExtension u =ᵐ unitBallExtension u'
  -- because the retraction maps into closedBall(0,1) and u =ᵐ u' on ball(0,1)
  have hae_ext : unitBallExtension (d := d) u =ᵐ[volume] unitBallExtension (d := d) u' := by
    -- On the annulus {1 < ‖x‖ < 2}, retraction is inversion x ↦ x/‖x‖² which is
    -- a smooth diffeomorphism onto {1/2 < ‖y‖ < 1}. Preimage of null set under
    -- smooth diffeomorphism is null. Combined with: ball case (retract = id),
    -- sphere case (measure 0), and {‖x‖ ≥ 2} case (cutoff = 0).
    have hN : ∀ᵐ x ∂(volume : Measure E), x ∈ Metric.ball (0 : E) 1 → u x = u' x := by
      rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball] at hu'_ae
    have hSph : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 1 := by
      have h0 : (volume : Measure E) (Metric.sphere (0 : E) 1) = 0 :=
        MeasureTheory.Measure.addHaar_sphere _ _ _
      exact ae_iff.mpr (by convert h0 using 1; simp only [not_not, Set.ofPred_mem_eq])
    -- This follows from inversion being a smooth diffeomorphism (Lipschitz on compact subsets).
    have hAnn : ∀ᵐ x ∂(volume : Measure E),
        1 < ‖x‖ → ‖x‖ < 2 →
          u (unitBallRetraction (d := d) x) = u' (unitBallRetraction (d := d) x) := by
      let badInner : Set E := {y | y ∈ unitBallInnerShell (d := d) ∧ u y ≠ u' y}
      have hbadInner_ae : ∀ᵐ y ∂(volume : Measure E), y ∉ badInner := by
        filter_upwards [hN] with y hy
        intro hy_bad
        exact hy_bad.2 (hy <| by
          rcases hy_bad.1 with ⟨_hy_half, hy_lt_one⟩
          exact Metric.mem_ball.mpr (by rwa [dist_zero_right]))
      have hbadInner_zero : (volume : Measure E) badInner = 0 := by
        simpa [badInner] using (ae_iff.mp hbadInner_ae)
      have hdiff_badInner :
          DifferentiableOn ℝ (EuclideanGeometry.inversion (0 : E) 1) badInner := by
        intro y hy
        have hy0 : y ≠ (0 : E) := by
          intro hy0
          rcases hy.1 with ⟨hy_half, _hy_lt_one⟩
          have : (0 : ℝ) < ‖y‖ := by linarith
          simp [hy0] at this
        have hInv :=
          EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hy0
        exact hInv.differentiableAt.differentiableWithinAt
      have himage_badInner_zero :
          (volume : Measure E) (EuclideanGeometry.inversion (0 : E) 1 '' badInner) = 0 := by
        exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
          (μ := (volume : Measure E)) hdiff_badInner hbadInner_zero
      let badOuter : Set E := {x |
        x ∈ unitBallOuterShell (d := d) ∧
        u (unitBallRetraction (d := d) x) ≠ u' (unitBallRetraction (d := d) x)}
      have hbadOuter_subset :
          badOuter ⊆ EuclideanGeometry.inversion (0 : E) 1 '' badInner := by
        intro x hx
        rcases hx with ⟨hx_shell, hx_bad⟩
        refine ⟨EuclideanGeometry.inversion (0 : E) 1 x, ?_, ?_⟩
        · refine ⟨inversion_mem_unitBallInnerShell_of_mem_outerShell (d := d) hx_shell, ?_⟩
          simpa [unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hx_shell] using hx_bad
        · exact EuclideanGeometry.inversion_inversion (c := (0 : E)) (R := (1 : ℝ)) one_ne_zero x
      have hbadOuter_zero : (volume : Measure E) badOuter = 0 := by
        exact measure_mono_null hbadOuter_subset himage_badInner_zero
      have hbadOuter_ae : ∀ᵐ x ∂(volume : Measure E), x ∉ badOuter := by
        exact ae_iff.mpr (by simpa [badOuter, Set.ofPred_mem_eq] using hbadOuter_zero)
      filter_upwards [hbadOuter_ae] with x hxBad
      intro hx1 hx2
      by_contra hneq
      exact hxBad ⟨⟨hx1, hx2⟩, hneq⟩
    filter_upwards [hN, hSph, hAnn] with x hx_ball hx_sph hx_ann
    simp only [unitBallExtension]
    by_cases h2 : 2 ≤ ‖x‖
    · simp [unitBallCutoff_eq_zero_of_two_le_norm (d := d) h2]
    · push Not at h2
      rw [Metric.mem_sphere, dist_zero_right] at hx_sph
      rcases lt_or_gt_of_ne hx_sph with h1 | h1
      · -- ‖x‖ < 1: retraction = identity, x ∈ ball(0,1)
        rw [unitBallRetraction_eq_self_of_norm_le_one (d := d) h1.le]
        congr 1; exact hx_ball (Metric.mem_ball.mpr (by rwa [dist_zero_right]))
      · -- 1 < ‖x‖ < 2: use the annulus lemma
        congr 1; exact hx_ann h1 h2
  exact hext_meas.aestronglyMeasurable.congr hae_ext.symm

theorem eLpNorm_unitBallExtension_sub_le_local
    {p : ℝ} (hp : 1 < p) {u v : E → ℝ} :
    eLpNorm (fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x)
      (ENNReal.ofReal p) volume
      ≤
    (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p) *
      eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  by_cases hf : MemLp (fun x => u x - v x) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball (0 : E) 1))
  · have hext : AEStronglyMeasurable
        (fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x) volume := by
      simpa only [unitBallExtension_sub] using
        aestronglyMeasurable_unitBallExtension_of_memLp hf
    have hp0 : 0 < p := by linarith
    have hInt :=
      lintegral_rpow_abs_unitBallExtension_sub_le_local (d := d) (p := p) hp0 (u := u) (v := v)
    calc
      eLpNorm (fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x)
          (ENNReal.ofReal p) volume
        ≤ ((1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
            ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x - v x|) ^ p ∂volume) ^ (1 / p) := by
              simpa [Real.norm_eq_abs] using
                (eLpNorm_le_of_lintegral_rpow_ofReal_le (α := E) (F := ℝ)
                  (f := fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x)
                  hp0 hext hInt)
      _ = (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p) *
            eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
              (volume.restrict (Metric.ball (0 : E) 1)) := by
            have hAbs :
                (fun x => (ENNReal.ofReal |u x - v x|) ^ p) =
                  (fun x => (ENNReal.ofReal ‖u x - v x‖) ^ p) := by
              funext x
              simp [Real.norm_eq_abs]
            have hPow :=
              lintegral_rpow_norm_eq_eLpNorm_pow (μ := volume.restrict (Metric.ball (0 : E) 1))
                (p := p) hp0 hf.aestronglyMeasurable
            rw [hAbs, hPow]
            have hMul :
                ((1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
                    eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
                      (volume.restrict (Metric.ball (0 : E) 1)) ^ p) ^ (1 / p) =
                  (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p) *
                    (eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
                      (volume.restrict (Metric.ball (0 : E) 1)) ^ p) ^ (1 / p) := by
              exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
            rw [hMul]
            have hPowCancel :
                (eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
                  (volume.restrict (Metric.ball (0 : E) 1)) ^ p) ^ (1 / p) =
                  eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
                    (volume.restrict (Metric.ball (0 : E) 1)) := by
              rw [← ENNReal.rpow_mul, mul_comm, one_div, inv_mul_cancel₀ hp0.ne',
                ENNReal.rpow_one]
            rw [hPowCancel]
  · have htop : eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) = ∞ := not_lt_top_iff.mp hf
    rw [htop, ENNReal.mul_top]
    · exact le_top
    · positivity

omit [NeZero d] in
theorem eLpNorm_component_le
    {p : ℝ} {F : E → E} {i : Fin d} {μ : Measure E} :
    eLpNorm (fun x => F x i) (ENNReal.ofReal p) μ ≤ eLpNorm F (ENNReal.ofReal p) μ := by
  by_cases hF : AEStronglyMeasurable F μ
  · refine eLpNorm_mono
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp_aestronglyMeasurable hF) ?_
    intro x
    simpa using (PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (x := F x) (i := i))
  · rw [eLpNorm_of_not_aestronglyMeasurable hF]
    exact le_top

omit [NeZero d] in
private theorem gradVec_eLpNorm_le_sum_local
    {μ : Measure E} {p : ℝ} {φ : E → ℝ} {G : E → E}
    (hp : 1 ≤ p)
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hG_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) μ) :
    eLpNorm
      (fun x =>
        WithLp.toLp 2 (fun i => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) - G x)
      (ENNReal.ofReal p) μ
      ≤
    ∑ i : Fin d,
      eLpNorm
        (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) - G x i)
        (ENNReal.ofReal p) μ := by
  let δ : Fin d → E → ℝ :=
    fun i x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) - G x i
  have hδ_aesm : ∀ i : Fin d, AEStronglyMeasurable (δ i) μ := by
    intro i
    have hpartial_meas :
        Measurable (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
      exact ((hφ_smooth.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const).measurable
    exact hpartial_meas.aestronglyMeasurable.sub (hG_comp_aesm i)
  have hδnorm_eq :
      ∀ i : Fin d,
        eLpNorm (fun x => ‖δ i x‖) (ENNReal.ofReal p) μ =
          eLpNorm (δ i) (ENNReal.ofReal p) μ := by
    intro i
    exact eLpNorm_norm (δ i) (hδ_aesm i)
  have hPointwise :
      ∀ᵐ x ∂μ,
        ‖WithLp.toLp 2 (fun i => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) - G x‖ ≤
          ∑ i : Fin d, ‖δ i x‖ := by
    filter_upwards with x
    have hsplit :
        WithLp.toLp 2 (fun i => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) - G x
          =
        ∑ i : Fin d,
          EuclideanSpace.single i (δ i x) := by
      ext i
      simp [δ, Finset.sum_apply]
    calc
      ‖WithLp.toLp 2 (fun i => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) - G x‖
          =
        ‖∑ i : Fin d, EuclideanSpace.single i (δ i x)‖ := by
          rw [hsplit]
      _ ≤ ∑ i : Fin d, ‖EuclideanSpace.single i (δ i x)‖ := by
          exact norm_sum_le _ _
      _ = ∑ i : Fin d, ‖δ i x‖ := by
          simp
  calc
    eLpNorm
        (fun x =>
          WithLp.toLp 2 (fun i => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) - G x)
        (ENNReal.ofReal p) μ
        ≤
      eLpNorm
        (fun x => ∑ i : Fin d, ‖δ i x‖)
        (ENNReal.ofReal p) μ := by
          have hδ_pi : AEStronglyMeasurable (fun x => fun i => δ i x) μ := by
            exact (aemeasurable_pi_iff.mpr fun i => (hδ_aesm i).aemeasurable).aestronglyMeasurable
          have hδ_vec : AEMeasurable
              (fun x => WithLp.toLp 2 (fun i => δ i x)) μ :=
            (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp_aemeasurable
              hδ_pi.aemeasurable
          exact eLpNorm_mono_ae_real (by
            apply AEMeasurable.aestronglyMeasurable
            refine hδ_vec.congr ?_
            filter_upwards with x
            ext i
            simp [δ]) hPointwise
    _ ≤ ∑ i : Fin d,
          eLpNorm (fun x => ‖δ i x‖) (ENNReal.ofReal p) μ := by
        have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
          rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)]
        convert eLpNorm_sum_le (s := Finset.univ) (f := fun i => fun x => ‖δ i x‖)
          hp_enn using 1
        congr 1
        ext x
        simp [Finset.sum_apply]
    _ = ∑ i : Fin d,
          eLpNorm (δ i) (ENNReal.ofReal p) μ := by
        congr 1
        ext i
        exact hδnorm_eq i
    _ = _ := by
        simp [δ]

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/BallExtension/RoughInput.lean ======
