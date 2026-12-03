import Submission.Obl.hs304_concrete_character_measures.NeighborhoodGhostIdeal
import Submission.Obl.hs304_concrete_character_measures.Evaluated.IdempotentDifference
import Submission.Obl.hs304_compact_character_class_covariance.NativeNilpotent
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_character_class_covariance

namespace Evaluated.Algebra

/-- Same-image corrections of two idempotents differ nilpotently whenever
every sandwich of the original difference is nilpotent. -/
theorem projections_sub_isNilpotent_of_sandwiches {R : Type*} [Ring R]
    (e f q r : R) (hq : q * q = q) (hr : r * r = r)
    (hqe : q * e = e) (heq : e * q = q) (hrf : r * f = f) (hfr : f * r = r)
    (hn : ∀ a b : R, IsNilpotent (a * (e - f) * b)) : IsNilpotent (q - r) := by
  apply idempotents_sub_isNilpotent_of_cross q r hq hr
  · have hx : (1 - q) * (e - f) * r = q * r - r := by
      calc
        _ = e * r - f * r - (q * e) * r + q * (f * r) := by noncomm_ring
        _ = _ := by rw [hqe, hfr]; noncomm_ring
    exact hx ▸ hn (1 - q) r
  · have hy : (1 - r) * (f - e) * q = r * q - q := by
      calc
        _ = f * q - e * q - (r * f) * q + r * (e * q) := by noncomm_ring
        _ = _ := by rw [hrf, heq]; noncomm_ring
    rw [← hy]
    have hneg : (1 - r) * (f - e) * q = -((1 - r) * (e - f) * q) := by noncomm_ring
    rw [hneg]
    exact (hn (1 - r) q).neg

end Evaluated.Algebra

noncomputable section

local instance weakNeighborhoodTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hs : (supportIn T X U).IsTriangulated]
    (A : TestCategory X.top)

include hT in
/-- Corrected quotient projections can be compared directly from the
original locally ghost error, without transporting an evaluation quotient. -/
theorem quotient_projections_sub_isNilpotent
    (e f q r : End (Q.projection.functor.obj A))
    (hq : q * q = q) (hr : r * r = r)
    (hqe : q * e = e) (heq : e * q = q) (hrf : r * f = f) (hfr : f * r = r)
    (hef : HasGhostNeighborhood T X U Q A (e - f)) : IsNilpotent (q - r) := by
  apply Evaluated.Algebra.projections_sub_isNilpotent_of_sandwiches e f q r hq hr
    hqe heq hrf hfr
  intro a b
  simpa only [End.mul_def, Category.assoc] using hef.sandwich_isNilpotent hT b a

include hT in
/-- Actual integral projector classes agree for same-image corrections of
original quotient projectors whose difference is locally cohomologically zero. -/
theorem nativeProjectorClass_eq_of_corrected_ghost_difference
    [Linear ℚ (QuotientCategory T X U)]
    (B : (T.duality X).Form) {Γ : Type*}
    (P P' : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm Q.duality (Q.projection.toDualityFunctor.mapForm B)) Γ)
    (E : Set Γ) (e f : End (Q.projection.functor.obj B.obj))
    (hqe : e ≫ P.projector E = e)
    (heq : P.projector E ≫ e = P.projector E)
    (hrf : f ≫ P'.projector E = f)
    (hfr : P'.projector E ≫ f = P'.projector E)
    (hef : HasGhostNeighborhood T X U Q B.obj (e - f)) :
    nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm B) P E =
      nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm B) P' E := by
  let q : End (Q.projection.functor.obj B.obj) := P.projector E
  let r : End (Q.projection.functor.obj B.obj) := P'.projector E
  apply nativeProjectorClass_eq_of_nilpotent_difference Q.duality
    (Q.projection.toDualityFunctor.mapForm B) P P' E
  exact quotient_projections_sub_isNilpotent T hT X U Q B.obj e f
    q r
    (P.idempotent E) (P'.idempotent E) hqe heq hrf hfr hef

end
end Submission.Obl.hs304_concrete_character_measures
