-- Adapted from o003/x0014, 9c5a29f, Submission/Obl/Disk__nontrivialFundamentalGroup/FamilyExtension.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilySlices
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PrescribedEnds

/-!
# Propagators over smooth framed homotopies, with prescribed ends

The interpolated angular variation defines a closed family with normalized
traces on all sides. Its restrictions at the two endpoints supply initial
end propagators. The compactly supported cylinder corrections then impose
any two specified end propagators.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyExtension

open Set
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyInterpolation
open scoped ContDiff

noncomputable section

def castPropagator {p q : SmoothLoop} (h : p = q) (u : Propagator p) : Propagator q := h ▸ u

theorem cast_form {p q : SmoothLoop} (h : p = q) (u : Propagator p) :
    (castPropagator h u).form = u.form := by cases h; rfl

variable {p q : SmoothLoop} (H : ClutchingCylinder.SmoothFamily p q)

def overFamily (u : Propagator (H.slice 0)) : ClutchingCylinder.Extension H
    (castPropagator H.start (FamilySlices.propagator H u 0))
    (castPropagator H.finish (FamilySlices.propagator H u 1)) where
  form := form H u
  smooth := by
    intro a _ z hq hr hu
    exact (regular_form H u (z := (a,z)) ⟨hq,hr,norm_ne_zero_iff.mp (hu ▸ one_ne_zero)⟩).1
  closed := fun _ _ hq hd ↦ (FamilyPairs.pair_regular H u hq hd).2
  symmetric := fun _ _ hq hd ↦ FamilyPairs.symmetric H u hq hd
  collision := fun _ _ hq hu ↦ FamilyCollision.collision H u hq hu
  exterior := by
    obtain ⟨R,hR,he⟩ := FamilyBoundary.exterior H u
    exact ⟨R,hR,fun z _ hq hd hmax ↦ he z hq hd hmax⟩
  bottom := FamilyBoundary.side H u 0
  top := FamilyBoundary.side H u 1
  left := FamilyBoundary.side H u 2
  right := FamilyBoundary.side H u 3
  start := by
    intro z hq hd
    rw [cast_form]
    exact (FamilySlices.slice_pair 0 _ hd).symm
  finish := by
    intro z hq hd
    rw [cast_form]
    exact (FamilySlices.slice_pair 1 _ hd).symm

/-- Every smooth homotopy of framed clutching loops supports a closed
propagator with the given collision, seam, exterior and end data. -/
def extend (u : Propagator p) (v : Propagator q) : ClutchingCylinder.Extension H u v :=
  PrescribedEnds.replaceEnds (overFamily H (castPropagator H.start.symm u)) u v

theorem exists_extension (u : Propagator p) (v : Propagator q) :
    Nonempty (ClutchingCylinder.Extension H u v) := ⟨extend H u v⟩

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyExtension
