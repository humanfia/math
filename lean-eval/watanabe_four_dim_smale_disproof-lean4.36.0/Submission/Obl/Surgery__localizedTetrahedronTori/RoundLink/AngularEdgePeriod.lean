-- Adapted from LOT o012/x0027, fe75cf2, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/AngularEdgePeriod.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink.EdgeLink
import Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink.EdgePeriod

/-!
# Integral of the prescribed angular form on a round linked pair

Use positive meridian phase θ and sphere coordinates (s,φ), where
s is one minus the first coordinate on the unit two-sphere. The poles
are null sets of the parameter integral. Computing the actual differential
and four-volume gives the one-dimensional sections in EdgePeriod.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink

open Real Set MeasureTheory Matrix
open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskAngular
open scoped Interval ContDiff

noncomputable section

abbrev LinkCoordinates := Fin 3 → ℝ

def latitudeRadius (s : ℝ) : ℝ := √(s * (2-s))

def linkParameters (x : LinkCoordinates) : LinkPair :=
  (WithLp.toLp 2 ![cos (x 0), sin (x 0)], WithLp.toLp 2 ![1-x 1,
    latitudeRadius (x 1) * cos (x 2), latitudeRadius (x 1) * sin (x 2)])

def parametrizedChord : LinkCoordinates → E := linkChord 1 ∘ linkParameters

theorem linkParameters_mem {x : LinkCoordinates} (hs : x 1 ∈ Icc 0 2) :
    linkParameters x ∈ linkDomain := by
  have hρ : latitudeRadius (x 1) ^ 2 = x 1 * (2-x 1) := Real.sq_sqrt
    (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
  have hunit {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (h : ∑ i, ‖v i‖ ^ 2 = 1) :
      v ∈ Metric.sphere 0 1 := by
    have he := (EuclideanSpace.norm_sq_eq v).trans h
    change dist v 0 = 1
    rw [dist_zero_right]
    nlinarith [norm_nonneg v]
  constructor
  · apply hunit
    simp [linkParameters, Fin.sum_univ_succ, Real.norm_eq_abs]
  · apply hunit
    simp [linkParameters, Fin.sum_univ_succ, Real.norm_eq_abs]
    linear_combination latitudeRadius (x 1)^2 * (Real.cos_sq_add_sin_sq (x 2)) + hρ

private def co (i : Fin 3) : LinkCoordinates →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def chordMatrix (x : LinkCoordinates) : Matrix (Fin 4) (Fin 3) ℝ :=
  let s := x 1
  let θ := x 0
  let φ := x 2
  let ρ := latitudeRadius s
  let d := (1-s)/ρ
  ![![-sin θ,1,0], ![0,-d*cos φ,ρ*sin φ], ![0,-d*sin φ,-ρ*cos φ], ![cos θ,0,0] ]

theorem latitudeRadius_deriv {s : ℝ} (hs : s ∈ Ioo 0 2) :
    HasDerivAt latitudeRadius ((1-s)/latitudeRadius s) s := by
  have hpos := mul_pos hs.1 (sub_pos.mpr hs.2)
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp s
    ((hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 2))
  apply h.congr_deriv
  dsimp [latitudeRadius]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  ring

theorem smoothAt_linkParameters {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    ContDiffAt ℝ ∞ linkParameters x := by
  have hpos : 0 < x 1 * (2-x 1) := mul_pos hs.1 (sub_pos.mpr hs.2)
  have hρ : ContDiffAt ℝ ∞ (fun y : LinkCoordinates ↦ latitudeRadius (y 1)) x := by
    unfold latitudeRadius
    fun_prop (disch := exact hpos.ne')
  apply ContDiffAt.prodMk
  · apply (contDiffAt_piLp 2).2
    intro k
    fin_cases k <;> simp <;> fun_prop
  · apply (contDiffAt_piLp 2).2
    intro k
    fin_cases k <;> simp <;> fun_prop

theorem differentiableAt_linkParameters {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    DifferentiableAt ℝ linkParameters x := (smoothAt_linkParameters hs).differentiableAt (by simp)

private theorem differential_columns {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) (i : Fin 4) (j : Fin 3) :
    (fderiv ℝ parametrizedChord x (Pi.basisFun ℝ (Fin 3) j)) i = chordMatrix x i j := by
  let θ := x 0
  let s := x 1
  let φ := x 2
  let ρ := latitudeRadius s
  let d := (1-s)/ρ
  let A : Fin 4 → LinkCoordinates →L[ℝ] ℝ :=
    ![(-sin θ) • co 0 - (-co 1),
      -(ρ • ((-sin φ) • co 2) + cos φ • (d • co 1)),
      -(ρ • (cos φ • co 2) + sin φ • (d • co 1)), cos θ • co 0]
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap
  have hρ : HasFDerivAt (fun y : LinkCoordinates ↦ latitudeRadius (y 1)) (d • co 1) x :=
    (latitudeRadius_deriv hs).comp_hasFDerivAt (f := fun y : LinkCoordinates ↦ y 1) x (co 1).hasFDerivAt
  have hsin (m : Fin 3) : HasFDerivAt (fun y : LinkCoordinates ↦ sin (y m)) (cos (x m) • co m) x :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt x (co m).hasFDerivAt
  have hcos (m : Fin 3) : HasFDerivAt (fun y : LinkCoordinates ↦ cos (y m)) ((-sin (x m)) • co m) x :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt x (co m).hasFDerivAt
  let f : LinkCoordinates → Fin 4 → ℝ := fun y ↦ ![1 + cos (y 0) - (1-y 1),
    -(latitudeRadius (y 1)*cos (y 2)), -(latitudeRadius (y 1)*sin (y 2)), sin (y 0)]
  have hf : HasFDerivAt f (ContinuousLinearMap.pi A) x := by
    apply hasFDerivAt_pi.mpr
    intro k
    fin_cases k
    · exact ((hcos 0).const_add 1).sub ((co 1).hasFDerivAt.const_sub 1)
    · exact (hρ.mul (hcos 2)).neg
    · exact (hρ.mul (hsin 2)).neg
    · exact hsin 0
  have he : parametrizedChord = L ∘ f := by
    funext y
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [parametrizedChord, linkChord, meridianPoint, spherePoint, linkParameters, f, L]
  rw [he, (L.hasFDerivAt.comp x hf).fderiv]
  change (A i) (Pi.basisFun ℝ (Fin 3) j) = _
  fin_cases i <;> fin_cases j <;> simp [A, co, chordMatrix, θ, s, φ, ρ, d, Pi.basisFun_apply, mul_comm]

private theorem chord_norm_sq {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    ‖parametrizedChord x‖ ^ 2 = 1 + 2 * x 1 * (1 + cos (x 0)) := by
  have hρ : latitudeRadius (x 1) ^ 2 = x 1 * (2-x 1) :=
    Real.sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, parametrizedChord, linkChord, meridianPoint, spherePoint, linkParameters,
    Real.norm_eq_abs]
  linear_combination (Real.sin_sq_add_cos_sq (x 0)) +
    latitudeRadius (x 1)^2 * (Real.sin_sq_add_cos_sq (x 2)) + hρ

private def targetColumns (x : LinkCoordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ Matrix.vecCons (parametrizedChord x i) (fun k ↦ chordMatrix x i k) j

private theorem tangent_volume {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    fourVolume.curryLeft (parametrizedChord x)
      (fun j ↦ fderiv ℝ parametrizedChord x (Pi.basisFun ℝ (Fin 3) j)) =
      1 - x 1 * (1 + cos (x 0)) := by
  have hρ : latitudeRadius (x 1) ^ 2 = x 1 * (2-x 1) :=
    Real.sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  have hpos : 0 < latitudeRadius (x 1) := Real.sqrt_pos.mpr (mul_pos hs.1 (sub_pos.mpr hs.2))
  change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    (Matrix.vecCons (parametrizedChord x) (fun j ↦ fderiv ℝ parametrizedChord x (Pi.basisFun ℝ (Fin 3) j))) = _
  rw [Module.Basis.det_apply]
  have he : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
      (Matrix.vecCons (parametrizedChord x) (fun j ↦ fderiv ℝ parametrizedChord x (Pi.basisFun ℝ (Fin 3) j))) =
      targetColumns x := by
    ext i j
    cases j using Fin.cases with
    | zero => simp [Module.Basis.toMatrix_apply, targetColumns]
    | succ j =>
      simpa [Module.Basis.toMatrix_apply, targetColumns] using differential_columns hs i j
  rw [he, Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix_apply, targetColumns,
    chordMatrix, parametrizedChord, linkChord, meridianPoint, spherePoint, linkParameters]
  field_simp [hpos.ne']
  ring_nf
  have hθ : sin (x 0)^2 = 1 - cos (x 0)^2 := by linarith [Real.sin_sq_add_cos_sq (x 0)]
  have hφ : sin (x 2)^2 = 1 - cos (x 2)^2 := by linarith [Real.sin_sq_add_cos_sq (x 2)]
  simp only [hθ,hφ,hρ]
  ring

/-- Latitude and azimuth on the two-sphere, combined with the positively oriented
meridian angle, give the signed sectional density of the frozen angular three-form. -/
theorem round_chord_density {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    pull parametrizedChord normalizedAngular x (Pi.basisFun ℝ (Fin 3)) =
      (2 * π ^ 2)⁻¹ * edgeSection (x 1) (x 0) := by
  have hn : parametrizedChord x ≠ 0 :=
    linkChord_ne_zero (by norm_num) (by norm_num) (linkParameters_mem (Ioo_subset_Icc_self hs))
  delta pull
  rw [normalizedAngular, angular_eq hn]
  change (2*π^2)⁻¹ * (‖parametrizedChord x‖⁻¹ ^ 4 * fourVolume.curryLeft (parametrizedChord x)
    (fun j ↦ fderiv ℝ parametrizedChord x (Pi.basisFun ℝ (Fin 3) j))) = _
  rw [tangent_volume hs]
  change _ = (2*π^2)⁻¹ * ((1-x 1*(1+cos (x 0))) / (1+2*x 1*(1+cos (x 0)))^2)
  rw [← chord_norm_sq hs]
  simp only [div_eq_mul_inv, ← pow_mul, ← inv_pow]
  ring

/-- The edge weight on the unit-radius round meridian and two-sphere is exactly +1
for the prescribed angular form on all directions. -/
theorem angular_round_link_integral :
    (∫ s in (0 : ℝ)..2, ∫ θ in (0 : ℝ)..2*π, ∫ φ in (0 : ℝ)..2*π,
      pull parametrizedChord normalizedAngular ![θ,s,φ] (Pi.basisFun ℝ (Fin 3))) = 1 := by
  rw [← round_meridian_period]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 2] with s hs₂ hs
  rw [Set.uIoc_of_le (by norm_num)] at hs
  have hs' : s ∈ Ioo 0 2 := ⟨hs.1, lt_of_le_of_ne hs.2 hs₂⟩
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have he (φ : ℝ) : pull parametrizedChord normalizedAngular ![θ,s,φ] (Pi.basisFun ℝ (Fin 3)) =
      (2 * π^2)⁻¹ * edgeSection s θ := round_chord_density (x := ![θ,s,φ]) hs'
  simp_rw [he]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

end

end Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink
