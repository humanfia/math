import Submission.BoundaryLocalBicollar
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Topology

noncomputable section

namespace HalfPlaneConormal

/-- The inward normal and positive tangent coordinate vectors in the standard plane. -/
def inwardVector : ℝ × ℝ := (1, 0)

def tangentVector : ℝ × ℝ := (0, 1)

variable (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
  (he : ContDiffOn ℝ 1 e e.source)
  (heInv : ContDiffOn ℝ 1 e.symm e.target)
  (himage : e.IsImage ComplexCoordinateDisk.coordinateHalfPlane
    ComplexCoordinateDisk.coordinateHalfPlane)
  {z : ℝ × ℝ} (hzSource : z ∈ e.source)
  (hzBoundary : z ∈ coordinateBoundaryLine)

private theorem mdifferentiable (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ContDiffOn ℝ 1 e e.source)
    (heInv : ContDiffOn ℝ 1 e.symm e.target) :
    e.MDifferentiable (modelWithCornersSelf ℝ (ℝ × ℝ))
      (modelWithCornersSelf ℝ (ℝ × ℝ)) :=
  ⟨he.contMDiffOn.mdifferentiableOn one_ne_zero,
    heInv.contMDiffOn.mdifferentiableOn one_ne_zero⟩

private theorem hasFDerivAt (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ContDiffOn ℝ 1 e e.source) {z : ℝ × ℝ} (hzSource : z ∈ e.source) :
    HasFDerivAt e (fderiv ℝ e z) z :=
  (he.contDiffAt (e.open_source.mem_nhds hzSource)).differentiableAt_one.hasFDerivAt

private theorem line_hasDerivAt (v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z

include hzSource in
private theorem eventually_source (v : ℝ × ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ e.source := by
  apply (line_hasDerivAt (z := z) v).continuousAt.eventually
  simpa using e.open_source.mem_nhds hzSource

include he himage hzSource hzBoundary

/-- A half-plane-preserving C¹ change of coordinates has zero normal derivative along the
boundary tangent direction. -/
theorem fderiv_tangent_fst_eq_zero :
    ((fderiv ℝ e z) tangentVector).1 = 0 := by
  let phi : ℝ → ℝ := fun t => (e (z + t • tangentVector)).1
  have hline : HasDerivAt (fun t : ℝ => e (z + t • tangentVector))
      ((fderiv ℝ e z) tangentVector) 0 :=
    (hasFDerivAt e he hzSource).comp_hasDerivAt_of_eq
      0 (line_hasDerivAt (z := z) tangentVector) (by simp)
  have hphi : HasDerivAt phi ((fderiv ℝ e z tangentVector).1) 0 := by
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
  have heq : phi =ᶠ[𝓝 0] (fun _ : ℝ => 0) := by
    filter_upwards [eventually_source e hzSource tangentVector] with t htSource
    have htBoundary : z + t • tangentVector ∈ coordinateBoundaryLine := by
      change (z + t • tangentVector).1 = 0
      simpa [coordinateBoundaryLine, tangentVector] using hzBoundary
    have htImage : e (z + t • tangentVector) ∈ coordinateBoundaryLine := by
      rw [← frontier_coordinateHalfPlane]
      apply (himage.frontier.apply_mem_iff htSource).mpr
      rwa [frontier_coordinateHalfPlane]
    exact htImage
  have hzero : HasDerivAt phi 0 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).congr_of_eventuallyEq heq
  exact hphi.unique hzero

omit he himage hzSource hzBoundary

include himage hzSource hzBoundary in
private theorem phi_isLocalMinOn_Ici :
    IsLocalMinOn
      (fun t : ℝ => (e (z + t • inwardVector)).1) (Ici 0) 0 := by
  rw [IsLocalMinOn, IsMinFilter]
  filter_upwards [
    (eventually_source e hzSource inwardVector).filter_mono inf_le_left,
    self_mem_nhdsWithin] with t htSource htNonneg
  have hzImageBoundary : e z ∈ coordinateBoundaryLine := by
    rw [← frontier_coordinateHalfPlane]
    apply (himage.frontier.apply_mem_iff hzSource).mpr
    rwa [frontier_coordinateHalfPlane]
  have htHalfPlane : z + t • inwardVector ∈
      ComplexCoordinateDisk.coordinateHalfPlane := by
    have hzFirst : z.1 = 0 := hzBoundary
    change 0 ≤ (z + t • inwardVector).1
    simpa [inwardVector, hzFirst] using htNonneg
  have htImage : e (z + t • inwardVector) ∈
      ComplexCoordinateDisk.coordinateHalfPlane :=
    (himage.apply_mem_iff htSource).mpr htHalfPlane
  have hzFirst : (e z).1 = 0 := hzImageBoundary
  change 0 ≤ (e (z + t • inwardVector)).1 at htImage
  simpa [hzFirst] using htImage

private theorem one_mem_posTangentConeAt_Ici :
    (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
  rw [one_mem_posTangentConeAt_iff_mem_closure]
  have hinter : Ioi (0 : ℝ) ∩ Ici 0 = Ioi 0 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ici]
    exact and_iff_left_of_imp le_of_lt
  rw [hinter, closure_Ioi]
  exact le_refl (0 : ℝ)

include he himage hzSource hzBoundary

private theorem fderiv_inward_fst_nonneg :
    0 ≤ ((fderiv ℝ e z) inwardVector).1 := by
  let phi : ℝ → ℝ := fun t => (e (z + t • inwardVector)).1
  have hline : HasDerivAt (fun t : ℝ => e (z + t • inwardVector))
      ((fderiv ℝ e z) inwardVector) 0 :=
    (hasFDerivAt e he hzSource).comp_hasDerivAt_of_eq
      0 (line_hasDerivAt (z := z) inwardVector) (by simp)
  have hphi : HasDerivAt phi ((fderiv ℝ e z inwardVector).1) 0 := by
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
  simpa using
    (phi_isLocalMinOn_Ici e himage hzSource hzBoundary).hasFDerivWithinAt_nonneg
      hphi.hasFDerivAt.hasFDerivWithinAt (one_mem_posTangentConeAt_Ici)

omit he himage hzSource hzBoundary

include he heInv himage hzSource hzBoundary

private theorem fderiv_inward_fst_ne_zero :
    ((fderiv ℝ e z) inwardVector).1 ≠ 0 := by
  intro hnormal
  have htangent := fderiv_tangent_fst_eq_zero e he himage hzSource hzBoundary
  have hsurj : Function.Surjective (fderiv ℝ e z) := by
    have hm := (mdifferentiable e he heInv).mfderiv_surjective hzSource
    rw [mfderiv_eq_fderiv] at hm
    exact hm
  obtain ⟨v, hv⟩ := hsurj inwardVector
  have hvdecomp : v = v.1 • inwardVector + v.2 • tangentVector := by
    ext <;> simp [inwardVector, tangentVector]
  have hfirst : ((fderiv ℝ e z) v).1 = 0 := by
    rw [hvdecomp, map_add, map_smul, map_smul]
    simp only [Prod.smul_fst, Prod.fst_add, hnormal, htangent, smul_zero, add_zero]
  rw [hv] at hfirst
  exact one_ne_zero hfirst

omit he heInv himage hzSource hzBoundary

include he heInv himage hzSource hzBoundary

/-- A C¹ coordinate transition which preserves the standard half-plane has strictly positive
normal derivative.  This is the compatibility fact needed to convexly patch local transverse
fields. -/
theorem fderiv_inward_fst_pos :
    0 < ((fderiv ℝ e z) inwardVector).1 :=
  lt_of_le_of_ne (fderiv_inward_fst_nonneg e he himage hzSource hzBoundary)
    (Ne.symm (fderiv_inward_fst_ne_zero e he heInv himage hzSource hzBoundary))

omit he heInv himage hzSource hzBoundary

include he himage hzSource hzBoundary

/-- The first component of the derivative of a half-plane-preserving coordinate change depends
only on the incoming normal component. -/
theorem fderiv_apply_fst_eq (v : ℝ × ℝ) :
    ((fderiv ℝ e z) v).1 =
      v.1 * ((fderiv ℝ e z) inwardVector).1 := by
  have hv : v = v.1 • inwardVector + v.2 • tangentVector := by
    ext <;> simp [inwardVector, tangentVector]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  simp only [Prod.fst_add, Prod.smul_fst,
    fderiv_tangent_fst_eq_zero e he himage hzSource hzBoundary,
    smul_eq_mul, mul_zero, add_zero]

omit he himage hzSource hzBoundary

include he heInv himage hzSource hzBoundary

/-- Every vector which points into the source half-plane is sent to a vector pointing into the
target half-plane. -/
theorem fderiv_apply_fst_pos {v : ℝ × ℝ} (hv : 0 < v.1) :
    0 < ((fderiv ℝ e z) v).1 := by
  rw [fderiv_apply_fst_eq e he himage hzSource hzBoundary]
  exact mul_pos hv (fderiv_inward_fst_pos e he heInv himage hzSource hzBoundary)

omit he heInv himage hzSource hzBoundary

end HalfPlaneConormal

end

end Submission
