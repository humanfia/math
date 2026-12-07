-- Adapted from LOT o012/x0027, fe75cf2, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/IntrinsicLink.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink.LinkPrimitive

/-!
# The regular primitive on the entire circle-sphere pair

The circle phase differential and the rotation covector in the last two
sphere coordinates are polynomial in ambient coordinates. They express the
link primitive without an azimuth angle or division by the radius of a
parallel, including at either pole.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink

open Real Set Matrix
open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskAngular
open scoped ContDiff

noncomputable section

private def circleCovector (i : Fin 2) : LinkPair →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

private def sphereCovector (i : Fin 3) : LinkPair →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

private def pairMinor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : X →L[ℝ] ℝ) : X [⋀^Fin 2]→L[ℝ] ℝ :=
  (coordinateDet 2).compContinuousLinearMap (ContinuousLinearMap.pi ![a,b])

private theorem pairMinor_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : X →L[ℝ] ℝ) (w : Fin 2 → X) :
    pairMinor a b w = a (w 0)*b (w 1) - b (w 0)*a (w 1) := by
  change (Matrix.of (fun i j : Fin 2 ↦ (![a,b] j) (w i))).det = _
  rw [Matrix.det_fin_two]
  rfl

private def phaseCovector (p : LinkPair) : LinkPair →L[ℝ] ℝ :=
  p.1 0 • circleCovector 1 - p.1 1 • circleCovector 0

private def rotationCovector (p : LinkPair) : LinkPair →L[ℝ] ℝ :=
  p.2 1 • sphereCovector 2 - p.2 2 • sphereCovector 1

def linkSphereArea (p : LinkPair) : LinkPair [⋀^Fin 2]→L[ℝ] ℝ :=
  p.2 0 • pairMinor (sphereCovector 1) (sphereCovector 2) +
    p.2 1 • pairMinor (sphereCovector 2) (sphereCovector 0) +
    p.2 2 • pairMinor (sphereCovector 0) (sphereCovector 1)

def roundLinkPrimitive (p : LinkPair) : LinkPair [⋀^Fin 2]→L[ℝ] ℝ :=
  (2*π^2)⁻¹ • (phasePrimitive (1-p.2 0) (p.1 0) (p.1 1) • linkSphereArea p -
    polePrimitive (1-p.2 0) • pairMinor (phaseCovector p) (rotationCovector p))

private abbrev coord (i : Fin 3) : LinkCoordinates →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem projected_derivative {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2)
    (C : LinkPair →L[ℝ] ℝ) {D : LinkCoordinates →L[ℝ] ℝ}
    (h : HasFDerivAt (fun y ↦ C (linkParameters y)) D x) (v : LinkCoordinates) :
    C (fderiv ℝ linkParameters x v) = D v :=
  DFunLike.congr_fun ((C.hasFDerivAt.comp x (differentiableAt_linkParameters hs).hasFDerivAt).unique h) v

private theorem param_components {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) (v : LinkCoordinates) :
    let w := fderiv ℝ linkParameters x v
    let ρ := latitudeRadius (x 1)
    let d := (1-x 1)/ρ
    circleCovector 0 w = -sin (x 0)*v 0 ∧ circleCovector 1 w = cos (x 0)*v 0 ∧
    sphereCovector 0 w = -v 1 ∧ sphereCovector 1 w = cos (x 2)*(d*v 1) - sin (x 2)*(ρ*v 2) ∧
    sphereCovector 2 w = sin (x 2)*(d*v 1) + cos (x 2)*(ρ*v 2) := by
  let ρ := latitudeRadius (x 1)
  let d := (1-x 1)/ρ
  have hρ : HasFDerivAt (fun y : LinkCoordinates ↦ latitudeRadius (y 1)) (d • coord 1) x :=
    (latitudeRadius_deriv hs).comp_hasFDerivAt (f := fun y : LinkCoordinates ↦ y 1) x (coord 1).hasFDerivAt
  have hc (i : Fin 3) : HasFDerivAt (fun y : LinkCoordinates ↦ cos (y i)) ((-sin (x i)) • coord i) x :=
    (hasDerivAt_cos _).comp_hasFDerivAt x (coord i).hasFDerivAt
  have hsin (i : Fin 3) : HasFDerivAt (fun y : LinkCoordinates ↦ sin (y i)) (cos (x i) • coord i) x :=
    (hasDerivAt_sin _).comp_hasFDerivAt x (coord i).hasFDerivAt
  refine ⟨projected_derivative hs (circleCovector 0) (hc 0) v,
    projected_derivative hs (circleCovector 1) (hsin 0) v,
    projected_derivative hs (sphereCovector 0) ((coord 1).hasFDerivAt.const_sub 1) v, ?_, ?_⟩
  · rw [projected_derivative hs (sphereCovector 1) (hρ.mul (hc 2)) v]
    change ρ * (-sin (x 2)*v 2) + cos (x 2)*(d*v 1) = _
    ring
  · rw [projected_derivative hs (sphereCovector 2) (hρ.mul (hsin 2)) v]
    change ρ * (cos (x 2)*v 2) + sin (x 2)*(d*v 1) = _
    ring

private theorem phase_on_tangent {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) (v : LinkCoordinates) :
    phaseCovector (linkParameters x) (fderiv ℝ linkParameters x v) = v 0 := by
  obtain ⟨hc, hsin, _⟩ := param_components hs v
  simp only [phaseCovector, sub_apply, smul_apply,
    hc,hsin, smul_eq_mul]
  change cos (x 0) * (cos (x 0)*v 0) - sin (x 0) * (-sin (x 0)*v 0) = v 0
  linear_combination v 0 * cos_sq_add_sin_sq (x 0)

private theorem rotation_on_tangent {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) (v : LinkCoordinates) :
    rotationCovector (linkParameters x) (fderiv ℝ linkParameters x v) = latitudeRadius (x 1)^2*v 2 := by
  obtain ⟨_, _, _, h₁, h₂⟩ := param_components hs v
  simp only [rotationCovector, sub_apply, smul_apply,
    h₁,h₂, smul_eq_mul]
  change (latitudeRadius (x 1)*cos (x 2)) * _ - (latitudeRadius (x 1)*sin (x 2)) * _ = _
  linear_combination latitudeRadius (x 1)^2 * v 2 * cos_sq_add_sin_sq (x 2)

theorem sphereArea_on_tangent {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2)
    (v : Fin 2 → LinkCoordinates) :
    linkSphereArea (linkParameters x) (fun j ↦ fderiv ℝ linkParameters x (v j)) =
      v 0 1 * v 1 2 - v 0 2 * v 1 1 := by
  obtain ⟨_,_,hf₀,hf₁,hf₂⟩ := param_components hs (v 0)
  obtain ⟨_,_,hg₀,hg₁,hg₂⟩ := param_components hs (v 1)
  simp only [linkSphereArea, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    pairMinor_apply, hf₀,hf₁,hf₂,hg₀,hg₁,hg₂, smul_eq_mul]
  let s := x 1
  let ρ := latitudeRadius s
  let d := (1-s)/ρ
  let c := cos (x 2)
  let u := sin (x 2)
  let a := v 0 1
  let b := v 0 2
  let e := v 1 1
  let f := v 1 2
  have hr : ρ^2 = s*(2-s) := sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  have hpos : 0 < ρ := sqrt_pos.mpr (mul_pos hs.1 (sub_pos.mpr hs.2))
  change (1-s)*((c*(d*a)-u*(ρ*b))*(u*(d*e)+c*(ρ*f)) -
      (u*(d*a)+c*(ρ*b))*(c*(d*e)-u*(ρ*f))) +
    ρ*c*((u*(d*a)+c*(ρ*b))*(-e) - (-a)*(u*(d*e)+c*(ρ*f))) +
    ρ*u*((-a)*(c*(d*e)-u*(ρ*f)) - (c*(d*a)-u*(ρ*b))*(-e)) = a*f-b*e
  calc
    _ = ((1-s)^2+ρ^2)*(c^2+u^2)*(a*f-b*e) := by dsimp [d]; field_simp [hpos.ne']; ring
    _ = _ := by rw [hr, show c^2+u^2=1 from cos_sq_add_sin_sq _]; ring

private theorem normalPlane_zero (v : Fin 2 → LinkCoordinates) :
    normalPlane 0 v = v 0 1*v 1 2 - v 0 2*v 1 1 := by
  change (Matrix.of (Matrix.vecCons (Pi.basisFun ℝ (Fin 3) 0) v)).det = _
  simp [Matrix.det_fin_three, Pi.basisFun_apply]

private theorem normalPlane_one (v : Fin 2 → LinkCoordinates) :
    normalPlane 1 v = -(v 0 0*v 1 2 - v 0 2*v 1 0) := by
  change (Matrix.of (Matrix.vecCons (Pi.basisFun ℝ (Fin 3) 1) v)).det = _
  simp [Matrix.det_fin_three, Pi.basisFun_apply]
  ring

theorem roundLinkPrimitive_chart {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    (roundLinkPrimitive (linkParameters x)).compContinuousLinearMap (fderiv ℝ linkParameters x) =
      chartLinkPrimitive x := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp only [Function.comp_def, roundLinkPrimitive, chartLinkPrimitive, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul,
    sphereArea_on_tangent hs, pairMinor_apply, phase_on_tangent hs, rotation_on_tangent hs,
    normalPlane_zero, normalPlane_one]
  have hr : latitudeRadius (x 1)^2 = x 1*(2-x 1) := sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  simp [linkParameters, phaseCoefficient, latitudeCoefficient, hr]
  ring

private theorem phase_rotation_minor (p : LinkPair) :
    pairMinor (phaseCovector p) (rotationCovector p) =
      (p.1 0*p.2 1) • pairMinor (circleCovector 1) (sphereCovector 2) -
      (p.1 0*p.2 2) • pairMinor (circleCovector 1) (sphereCovector 1) -
      (p.1 1*p.2 1) • pairMinor (circleCovector 0) (sphereCovector 2) +
      (p.1 1*p.2 2) • pairMinor (circleCovector 0) (sphereCovector 1) := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, pairMinor_apply, phaseCovector, rotationCovector,
    smul_apply, sub_apply, smul_eq_mul]
  ring

/-- On regular parallels this is their squared radius times dφ ∧ dθ.
Its polynomial ambient definition includes both poles. -/
def azimuthPlane (p : LinkPair) := -pairMinor (phaseCovector p) (rotationCovector p)

theorem azimuthPlane_smooth : ContDiff ℝ ∞ azimuthPlane := by
  unfold azimuthPlane
  simp_rw [phase_rotation_minor]
  fun_prop

theorem azimuthPlane_chart {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    (azimuthPlane (linkParameters x)).compContinuousLinearMap (fderiv ℝ linkParameters x) =
      (x 1 * (2-x 1)) • normalPlane 1 := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,azimuthPlane,
    ContinuousAlternatingMap.neg_apply,ContinuousAlternatingMap.smul_apply,Function.comp_apply,
    pairMinor_apply,phase_on_tangent hs,rotation_on_tangent hs,normalPlane_one,smul_eq_mul]
  have hr : latitudeRadius (x 1)^2 = x 1*(2-x 1) := sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  rw [hr]
  ring

/-- The formula is smooth in ambient coordinates at every point of the
circle times the two-sphere, including both sphere poles. -/
theorem roundLinkPrimitive_smooth {p : LinkPair} (h : p ∈ linkDomain) :
    ContDiffAt ℝ ∞ roundLinkPrimitive p := by
  have bound {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} (hn : q ∈ Metric.sphere 0 1) (i : Fin n) :
      -1 ≤ q i ∧ q i ≤ 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hn
    apply abs_le.mp
    exact (PiLp.norm_apply_le q i).trans hn.le
  have hp := phasePrimitive_smooth (z := (1-p.2 0,p.1 0,p.1 1))
    (sub_nonneg.mpr (bound h.2 0).2) (bound h.1 0).1
  have ha := hp.comp (f := fun y : LinkPair ↦ (1-y.2 0,y.1 0,y.1 1)) p (by fun_prop)
  have hb := (polePrimitive_smooth (sub_nonneg.mpr (bound h.2 0).2)).comp
    (f := fun y : LinkPair ↦ 1-y.2 0) p (by fun_prop)
  have hS : ContDiff ℝ ∞ linkSphereArea := by unfold linkSphereArea; fun_prop
  have hM : ContDiff ℝ ∞ (fun y : LinkPair ↦ pairMinor (phaseCovector y) (rotationCovector y)) := by
    simp_rw [phase_rotation_minor]
    fun_prop
  exact (contDiffAt_const (c := (2*π^2)⁻¹)).smul ((ha.smul hS.contDiffAt).sub (hb.smul hM.contDiffAt))

private def mixedVolume (p : LinkPair) (i j : Fin 3) :=
  (coordinateDet 3).compContinuousLinearMap
    (ContinuousLinearMap.pi ![phaseCovector p,sphereCovector i,sphereCovector j])

/-- The normalized circle one-form times the normalized sphere two-form.
The normalization is (2π)⁻¹ times (4π)⁻¹. -/
def linkProductForm (p : LinkPair) :=
  (8*π^2)⁻¹ • (p.2 0 • mixedVolume p 1 2 + p.2 1 • mixedVolume p 2 0 +
    p.2 2 • mixedVolume p 0 1)

theorem linkProductForm_smooth : ContDiff ℝ ∞ linkProductForm := by
  let fixed (k : Fin 2) (i j : Fin 3) := (coordinateDet 3).compContinuousLinearMap
    (ContinuousLinearMap.pi ![circleCovector k,sphereCovector i,sphereCovector j])
  have hm (i j : Fin 3) (p : LinkPair) : mixedVolume p i j =
      p.1 0 • fixed 1 i j - p.1 1 • fixed 0 i j := by
    ext w
    simp only [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    change (Matrix.of (fun l k : Fin 3 ↦ (![phaseCovector p,sphereCovector i,sphereCovector j] k) (w l))).det =
      p.1 0 * (Matrix.of (fun l k : Fin 3 ↦ (![circleCovector 1,sphereCovector i,sphereCovector j] k) (w l))).det -
      p.1 1 * (Matrix.of (fun l k : Fin 3 ↦ (![circleCovector 0,sphereCovector i,sphereCovector j] k) (w l))).det
    simp [Matrix.det_fin_three,phaseCovector]
    ring
  unfold linkProductForm
  simp_rw [hm]
  fun_prop

private theorem linkProductForm_apply (p : LinkPair) (w : Fin 3 → LinkPair) :
    linkProductForm p w = (8*π^2)⁻¹ * (
      phaseCovector p (w 0) * linkSphereArea p ![w 1,w 2] -
      phaseCovector p (w 1) * linkSphereArea p ![w 0,w 2] +
      phaseCovector p (w 2) * linkSphereArea p ![w 0,w 1]) := by
  have hum (i j : Fin 3) : mixedVolume p i j w =
    (Matrix.of (fun l k : Fin 3 ↦ (![phaseCovector p,sphereCovector i,sphereCovector j] k) (w l))).det := rfl
  simp [linkProductForm, linkSphereArea, hum, Matrix.det_fin_three, pairMinor_apply]
  ring

/-- The unit-period angular covector of a point of the circle. -/
def circleRow (u : LinkPlane) : LinkPlane →L[ℝ] ℝ :=
  (2*π)⁻¹ • (u 0 • EuclideanSpace.proj 1 - u 1 • EuclideanSpace.proj 0)

/-- Two pointwise covectors whose exterior product is normalized sphere
area. The choice of pivot is immaterial to their exterior product. -/
def sphereRows (v : LinkSpace) : Fin 2 → LinkSpace →L[ℝ] ℝ :=
  let e := fun i : Fin 3 ↦ (EuclideanSpace.proj i : LinkSpace →L[ℝ] ℝ)
  if v 0 ≠ 0 then ![e 1 - (v 1/v 0) • e 0, (4*π)⁻¹ • (v 0 • e 2 - v 2 • e 0)]
  else if v 1 ≠ 0 then ![e 2 - (v 2/v 1) • e 1, (4*π)⁻¹ • (v 1 • e 0)]
  else ![e 0, (4*π)⁻¹ • (v 2 • e 1)]

theorem sphereRows_area (p : LinkPair) (a b : LinkPair) :
    sphereRows p.2 0 a.2 * sphereRows p.2 1 b.2 - sphereRows p.2 1 a.2 * sphereRows p.2 0 b.2 =
      (4*π)⁻¹ * linkSphereArea p ![a,b] := by
  by_cases h : p.2 0 = 0
  · by_cases k : p.2 1 = 0 <;> simp [sphereRows,h,k,linkSphereArea,pairMinor_apply,sphereCovector]
    all_goals field_simp
    ring
  · simp [sphereRows,h,linkSphereArea,pairMinor_apply,sphereCovector]
    field_simp
    ring

def linkRows (p : LinkPair) : LinkPair →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![(circleRow p.1).comp (ContinuousLinearMap.fst ℝ _ _),
    (sphereRows p.2 0).comp (ContinuousLinearMap.snd ℝ _ _),
    (sphereRows p.2 1).comp (ContinuousLinearMap.snd ℝ _ _)]

/-- A circle covector at one endpoint and two sphere covectors at the
other give the exact normalized three-form, including at the poles. -/
theorem linkProductForm_rows (p : LinkPair) :
    linkProductForm p = (coordinateDet 3).compContinuousLinearMap (linkRows p) := by
  ext w
  rw [linkProductForm_apply]
  have hc (v : LinkPair) : phaseCovector p v = (2*π) * circleRow p.1 v.1 := by
    simp [phaseCovector,circleRow,circleCovector]
    field_simp
  have ha (a b : LinkPair) := sphereRows_area p a b
  change _ = (Matrix.of (fun i j ↦ linkRows p (w i) j)).det
  rw [Matrix.det_fin_three]
  have h₀ (v : LinkPair) : linkRows p v 0 = circleRow p.1 v.1 := rfl
  have h₁ (v : LinkPair) : linkRows p v 1 = sphereRows p.2 0 v.2 := rfl
  have h₂ (v : LinkPair) : linkRows p v 2 = sphereRows p.2 1 v.2 := rfl
  simp only [Matrix.of_apply,h₀,h₁,h₂,hc]
  linear_combination (norm := (field_simp; ring))
    -(circleRow p.1 (w 0).1) * ha (w 1) (w 2) + (circleRow p.1 (w 1).1) * ha (w 0) (w 2) -
    (circleRow p.1 (w 2).1) * ha (w 0) (w 1)

theorem linkProductForm_chart {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    pull linkParameters linkProductForm x (Pi.basisFun ℝ (Fin 3)) = (8*π^2)⁻¹ := by
  let D := fderiv ℝ linkParameters x
  let b := Pi.basisFun ℝ (Fin 3)
  have hA (i j : Fin 3) : linkSphereArea (linkParameters x) ![D (b i), D (b j)] =
      b i 1*b j 2 - b i 2*b j 1 := by
    have he : ![D (b i),D (b j)] = fun k ↦ D (![b i,b j] k) := by funext k; fin_cases k <;> rfl
    rw [he, sphereArea_on_tangent hs]
    rfl
  change linkProductForm (linkParameters x) (fun i ↦ D (b i)) = _
  rw [linkProductForm_apply]
  simp only [hA, show ∀ i : Fin 3, phaseCovector (linkParameters x) (D (b i)) = b i 0
    from fun i ↦ phase_on_tangent hs (b i)]
  simp [b, Pi.basisFun_apply]

/-- In the regular coordinates, the difference between the actual round
edge form and the factored form is the pullback of the differential of a
single two-form smooth at every point of the link. -/
theorem link_form_difference {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    pull linkParameters (extDeriv roundLinkPrimitive) x =
      pull parametrizedChord normalizedAngular x - pull linkParameters linkProductForm x := by
  let b := Pi.basisFun ℝ (Fin 3)
  let α := pull linkParameters (extDeriv roundLinkPrimitive) x
  let β := pull parametrizedChord normalizedAngular x - pull linkParameters linkProductForm x
  have he : (fun y ↦ (roundLinkPrimitive (linkParameters y)).compContinuousLinearMap
      (fderiv ℝ linkParameters y)) =ᶠ[nhds x] chartLinkPrimitive := by
    filter_upwards [(isOpen_Ioo.preimage (continuous_apply (1 : Fin 3))).mem_nhds hs] with y hy
    exact roundLinkPrimitive_chart hy
  have hp := extDeriv_pullback (roundLinkPrimitive_smooth (linkParameters_mem (Ioo_subset_Icc_self hs))
    |>.differentiableAt (by simp)) (smoothAt_linkParameters hs) (by simp)
  have hb : α b = β b := by
    change (pull linkParameters (extDeriv roundLinkPrimitive) x) b = _
    rw [pull, ← hp, he.extDeriv_eq]
    change extDeriv chartLinkPrimitive x b = pull parametrizedChord normalizedAngular x b -
      pull linkParameters linkProductForm x b
    rw [linkProductForm_chart hs]
    exact chartLinkPrimitive_deriv hs
  ext v
  change α.toAlternatingMap v = β.toAlternatingMap v
  rw [α.toAlternatingMap.eq_smul_basis_det b, β.toAlternatingMap.eq_smul_basis_det b]
  change α b • b.det v = β b • b.det v
  rw [hb]

end

end Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink
