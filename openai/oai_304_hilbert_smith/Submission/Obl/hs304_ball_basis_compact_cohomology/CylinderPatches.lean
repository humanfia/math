import Submission.Obl.hs304_ball_basis_compact_cohomology.CylinderHemisphere

set_option autoImplicit false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

abbrev sphereObject (n : ℕ) : TopCat.{0} :=
  TopCat.of ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

abbrev cylinderObject (n : ℕ) : TopCat.{0} := TopCat.of (sphereObject n × unitInterval)

def endpointMap (n : ℕ) : sphereObject n ⟶ cylinderObject n :=
  TopCat.ofHom ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩

def closedEnd (S : Type*) [TopologicalSpace S] : Set (S × unitInterval) := {z | z.2 = 1}

theorem closedEnd_isClosed (S : Type*) [TopologicalSpace S] : IsClosed (closedEnd S) :=
  isClosed_singleton.preimage continuous_snd

def cylinderPatch {S : Type*} [TopologicalSpace S] (A : Set S) : Set (S × unitInterval) :=
  Prod.fst ⁻¹' A

/-- A closed support times the interval has its usual product topology. -/
def cylinderPatchHomeomorph {S : Type*} [TopologicalSpace S] (A : Set S) :
    A × unitInterval ≃ₜ cylinderPatch A where
  toFun z := ⟨(z.1.val, z.2), z.1.property⟩
  invFun z := (⟨z.val.1, z.property⟩, z.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The endpoint of a support cylinder is canonically the support itself. -/
def cylinderPatchEndHomeomorph {S : Type*} [TopologicalSpace S] (A : Set S) :
    A ≃ₜ ↥(cylinderPatch A ∩ closedEnd S) where
  toFun z := ⟨(z.val, 1), z.property, rfl⟩
  invFun z := ⟨z.val.1, z.property.1⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl z.property.2.symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def upperPatch (n : ℕ) : Set (cylinderObject (n + 1)) := cylinderPatch (Hemispheres.upper n)
def lowerPatch (n : ℕ) : Set (cylinderObject (n + 1)) := cylinderPatch (Hemispheres.lower n)

theorem upperPatch_isClosed (n : ℕ) : IsClosed (upperPatch n) :=
  (Hemispheres.upper_closed n).preimage continuous_fst

theorem lowerPatch_isClosed (n : ℕ) : IsClosed (lowerPatch n) :=
  (Hemispheres.lower_closed n).preimage continuous_fst

theorem cylinderPatch_cover (n : ℕ) : upperPatch n ∪ lowerPatch n = Set.univ := by
  change Prod.fst ⁻¹' Hemispheres.upper n ∪ Prod.fst ⁻¹' Hemispheres.lower n = Set.univ
  rw [← Set.preimage_union, Hemispheres.cover, Set.preimage_univ]

def upperPatchModel (n : ℕ) :
    (TestSpace.closedBall n).top × unitInterval ≃ₜ upperPatch n :=
  ((Hemispheres.upperHomeomorph n).prodCongr (Homeomorph.refl unitInterval)).trans
    (cylinderPatchHomeomorph (Hemispheres.upper n))

def lowerPatchModel (n : ℕ) :
    (TestSpace.closedBall n).top × unitInterval ≃ₜ lowerPatch n :=
  ((Hemispheres.lowerHomeomorph n).prodCongr (Homeomorph.refl unitInterval)).trans
    (cylinderPatchHomeomorph (Hemispheres.lower n))

def upperEndModel (n : ℕ) :
    (TestSpace.closedBall n).top ≃ₜ ↥(upperPatch n ∩ closedEnd (sphereObject (n + 1))) :=
  (Hemispheres.upperHomeomorph n).trans (cylinderPatchEndHomeomorph (Hemispheres.upper n))

def lowerEndModel (n : ℕ) :
    (TestSpace.closedBall n).top ≃ₜ ↥(lowerPatch n ∩ closedEnd (sphereObject (n + 1))) :=
  (Hemispheres.lowerHomeomorph n).trans (cylinderPatchEndHomeomorph (Hemispheres.lower n))

/-- The patch intersection is the cylinder of the previous sphere. -/
def equatorPatchModel (n : ℕ) : cylinderObject n ≃ₜ ↥(upperPatch n ∩ lowerPatch n) :=
  ((Hemispheres.equatorHomeomorph n).prodCongr (Homeomorph.refl unitInterval)).trans
    (cylinderPatchHomeomorph (Hemispheres.upper n ∩ Hemispheres.lower n))

def equatorEndModel (n : ℕ) : sphereObject n ≃ₜ ↥(
    (upperPatch n ∩ closedEnd (sphereObject (n + 1))) ∩
      (lowerPatch n ∩ closedEnd (sphereObject (n + 1)))) :=
  (Hemispheres.equatorHomeomorph n).trans
    ((cylinderPatchEndHomeomorph (Hemispheres.upper n ∩ Hemispheres.lower n)).trans
      (Homeomorph.setCongr (by
        ext z
        change ((z.1 ∈ Hemispheres.upper n ∧ z.1 ∈ Hemispheres.lower n) ∧ z.2 = 1) ↔
          ((z.1 ∈ Hemispheres.upper n ∧ z.2 = 1) ∧
            (z.1 ∈ Hemispheres.lower n ∧ z.2 = 1))
        tauto)))

theorem equatorModels_endpoint (n : ℕ) (z : sphereObject n) :
    (equatorPatchModel n (endpointMap n z)).val = (equatorEndModel n z).val := rfl

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder
