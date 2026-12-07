-- Adapted from LOT o012/x0027, fe75cf2, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/EdgeLink.lean.
import Submission.Lib.TetrahedronIntegral
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The elementary sphere-circle link on an edge

A radius-`r` meridian about the north pole of a round two-sphere gives the
edge direction parallel to the fourth coordinate at exactly one pair. The
ambient angular three-form evaluated on the boundary-oriented product frame
at that pair is positive.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink

open NormedSpace Submission.Lib.TetrahedronIntegral Submission.Lib.DiskAngular
open scoped ContDiff

noncomputable section

abbrev LinkPlane := EuclideanSpace ℝ (Fin 2)
abbrev LinkSpace := EuclideanSpace ℝ (Fin 3)
abbrev LinkPair := LinkPlane × LinkSpace

/-- Unit circle and unit two-sphere, with the circle listed first. -/
def linkDomain : Set LinkPair :=
  Metric.sphere (0 : LinkPlane) 1 ×ˢ Metric.sphere (0 : LinkSpace) 1

def meridianPoint (r : ℝ) (u : LinkPlane) : E :=
  WithLp.toLp 2 ![1 + r * u 0, 0, 0, r * u 1]

def spherePoint (v : LinkSpace) : E := WithLp.toLp 2 ![v 0,v 1,v 2,0]

def linkChord (r : ℝ) (p : LinkPair) : E := meridianPoint r p.1 - spherePoint p.2

theorem smooth_spherePoint : ContDiff ℝ ∞ spherePoint := by
  apply (contDiff_piLp 2).mpr
  intro k
  fin_cases k <;> simp [spherePoint] <;> fun_prop

theorem smooth_meridianPoint : ContDiff ℝ ∞ (meridianPoint 1) := by
  apply (contDiff_piLp 2).mpr
  intro k
  fin_cases k <;> simp [meridianPoint] <;> fun_prop

theorem smooth_linkChord : ContDiff ℝ ∞ (linkChord 1) :=
  (smooth_meridianPoint.comp contDiff_fst).sub (smooth_spherePoint.comp contDiff_snd)

def linkPairNorth : LinkPair :=
  (WithLp.toLp 2 ![0,1], WithLp.toLp 2 ![1,0,0])

def fourthAxis : E := WithLp.toLp 2 ![0,0,0,1]

theorem unit_equations {p : LinkPair} (h : p ∈ linkDomain) :
    p.1 0 ^ 2 + p.1 1 ^ 2 = 1 ∧ p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 = 1 := by
  obtain ⟨hu,hv⟩ := h
  change dist p.1 0 = 1 at hu
  change dist p.2 0 = 1 at hv
  rw [dist_zero_right] at hu hv
  have hc := (EuclideanSpace.norm_sq_eq p.1).symm.trans (by rw [hu, one_pow])
  have hs := (EuclideanSpace.norm_sq_eq p.2).symm.trans (by rw [hv, one_pow])
  simpa [Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc] using And.intro hc hs

theorem linkPairNorth_mem : linkPairNorth ∈ linkDomain := by
  have h {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ∑ i, ‖v i‖ ^ 2 = 1) : ‖v‖ = 1 := by
    have := (EuclideanSpace.norm_sq_eq v).trans hv
    nlinarith [norm_nonneg v]
  constructor
  · change dist linkPairNorth.1 0 = 1
    rw [dist_zero_right]
    apply h
    norm_num [linkPairNorth, Fin.sum_univ_succ]
  · change dist linkPairNorth.2 0 = 1
    rw [dist_zero_right]
    apply h
    norm_num [linkPairNorth, Fin.sum_univ_succ]

private theorem unique_projected {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 2)
    {p : LinkPair} (hp : p ∈ linkDomain)
    (h₀ : 1 + r * p.1 0 = p.2 0) (h₁ : p.2 1 = 0) (h₂ : p.2 2 = 0) :
    p.1 0 = 0 ∧ p.2 0 = 1 ∧ (p.1 1 = 1 ∨ p.1 1 = -1) := by
  obtain ⟨hu,hv⟩ := unit_equations hp
  rw [h₁,h₂] at hv
  have hb : -1 ≤ p.1 0 := by nlinarith [sq_nonneg (p.1 1)]
  have hpos : -1 < p.2 0 := by nlinarith [mul_nonneg hr₀.le (show 0 ≤ p.1 0 + 1 by linarith)]
  have hv₀ : p.2 0 = 1 := by
    rcases sq_eq_one_iff.mp (by linarith : p.2 0 ^ 2 = 1) with h|h
    · exact h
    · linarith
  have hu₀ : p.1 0 = 0 := (mul_eq_zero.mp (by linarith : r * p.1 0 = 0)).resolve_left hr₀.ne'
  rw [hu₀] at hu
  exact ⟨hu₀,hv₀,sq_eq_one_iff.mp (by linarith)⟩

/-- The sphere and its small meridian are disjoint. -/
theorem linkChord_ne_zero {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 2) {p : LinkPair}
    (hp : p ∈ linkDomain) : linkChord r p ≠ 0 := by
  intro h
  have he (i : Fin 4) := congrArg (fun x : E ↦ x i) h
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  simp [linkChord, meridianPoint, spherePoint] at h0 h1 h2 h3
  obtain ⟨_,_,hu|hu⟩ := unique_projected hr₀ hr₁ hp (sub_eq_zero.mp h0) h1 h2 <;>
    simp [hu, hr₀.ne'] at h3

theorem linkChord_north (r : ℝ) : linkChord r linkPairNorth = r • fourthAxis := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [linkChord, meridianPoint, spherePoint, linkPairNorth, fourthAxis]

theorem norm_fourthAxis : ‖fourthAxis‖ = 1 := by
  have h : ‖fourthAxis‖ ^ 2 = 1 := (EuclideanSpace.norm_sq_eq _).trans
    (by norm_num [fourthAxis, Fin.sum_univ_succ])
  nlinarith [norm_nonneg fourthAxis]

/-- The meridian pair is the only preimage of the positive fourth direction. -/
theorem link_fiber_fourthAxis {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 2)
    {p : LinkPair} (hp : p ∈ linkDomain) :
    normalize (linkChord r p) = fourthAxis ↔ p = linkPairNorth := by
  constructor
  · intro h
    have H := (norm_smul_normalize (linkChord r p)).symm.trans
      (congrArg (‖linkChord r p‖ • ·) h)
    have he (i : Fin 4) := congrArg (fun x : E ↦ x i) H
    have h0 := he 0
    have h1 := he 1
    have h2 := he 2
    have h3 := he 3
    simp [linkChord, meridianPoint, spherePoint, fourthAxis] at h0 h1 h2
    change r * p.1 1 - 0 = ‖linkChord r p‖ * 1 at h3
    obtain ⟨ha,hb,hc|hc⟩ := unique_projected hr₀ hr₁ hp (sub_eq_zero.mp h0) h1 h2
    · exact Prod.ext (PiLp.ext (by intro i; fin_cases i <;> simp [linkPairNorth,ha,hc]))
        (PiLp.ext (by intro i; fin_cases i <;> simp [linkPairNorth,hb,h1,h2]))
    · rw [hc] at h3
      linarith [norm_nonneg (linkChord r p)]
  · rintro rfl
    rw [linkChord_north, normalize_smul_of_pos hr₀, NormedSpace.normalize, norm_fourthAxis, inv_one, one_smul]

/-- The circle tangent at its top, followed by the two sphere tangents at its north pole.
Placing the outward normal before either set gives its ambient orientation. -/
def linkTangent : Fin 3 → LinkPair :=
  ![(WithLp.toLp 2 ![-1,0], 0),
    (0, WithLp.toLp 2 ![0,1,0]),
    (0, WithLp.toLp 2 ![0,0,1])]

private def circleProjection (j : Fin 2) : LinkPair →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ LinkPlane LinkSpace)

private def sphereProjection (j : Fin 3) : LinkPair →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ LinkPlane LinkSpace)

private def chordDerivative (r : ℝ) : LinkPair →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![r • circleProjection 0 - sphereProjection 0,
      -sphereProjection 1, -sphereProjection 2, r • circleProjection 1])

private theorem chord_hasFDerivAt (r : ℝ) (p : LinkPair) :
    HasFDerivAt (linkChord r) (chordDerivative r) p := by
  let b : E := WithLp.toLp 2 ![1,0,0,0]
  have he : linkChord r = fun y ↦ b + chordDerivative r y := by
    funext y
    apply PiLp.ext
    intro j
    fin_cases j <;>
      simp [linkChord, meridianPoint, spherePoint, b, chordDerivative, circleProjection,
        sphereProjection, sub_eq_add_neg, add_assoc]
  rw [he]
  exact (chordDerivative r).hasFDerivAt.const_add b

private theorem chord_volume (r : ℝ) :
    fourVolume.curryLeft (linkChord r linkPairNorth)
      (fun j ↦ chordDerivative r (linkTangent j)) = r ^ 2 := by
  change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    (Matrix.vecCons (linkChord r linkPairNorth) (fun j ↦ chordDerivative r (linkTangent j))) = r ^ 2
  rw [Module.Basis.det_apply, Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_succ, Module.Basis.toMatrix_apply, Matrix.det_fin_three,
    Fin.succAbove, Matrix.submatrix_apply, chordDerivative, circleProjection, sphereProjection,
    linkTangent, linkChord, meridianPoint, spherePoint, linkPairNorth]
  ring

/-- At the single north-direction preimage, the pullback on the oriented product
tangent frame has coefficient `(2π² r²)⁻¹`. In particular this preimage is positive and regular. -/
theorem link_angular_value {r : ℝ} (hr : 0 < r) :
    pull (linkChord r) normalizedAngular linkPairNorth linkTangent =
      (2 * Real.pi ^ 2 * r ^ 2)⁻¹ := by
  have hn : ‖linkChord r linkPairNorth‖ = r := by
    rw [linkChord_north, norm_smul, norm_fourthAxis, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hne : linkChord r linkPairNorth ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_eq hr hn.symm)
  delta pull
  rw [(chord_hasFDerivAt _ _).fderiv, normalizedAngular, angular_eq hne, hn]
  change (2 * Real.pi ^ 2)⁻¹ * (r⁻¹ ^ 4 * fourVolume.curryLeft (linkChord r linkPairNorth)
    (fun j ↦ chordDerivative r (linkTangent j))) = _
  rw [chord_volume]
  field_simp

theorem link_angular_positive {r : ℝ} (hr : 0 < r) :
    0 < pull (linkChord r) normalizedAngular linkPairNorth linkTangent := by
  rw [link_angular_value hr]
  positivity

end

end Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink
