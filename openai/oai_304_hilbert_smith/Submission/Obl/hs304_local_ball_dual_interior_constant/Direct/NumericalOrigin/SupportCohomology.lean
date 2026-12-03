-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/SupportCohomology.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/SupportCohomology.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.SupportedSections
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.HomologyCoordinate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {X : TopCat.{0}}

/-- The actual module complex obtained by applying point-supported sections degreewise. -/
def pointSupportComplex (I : CochainComplex (RealSheaf X) ℤ) (z : X) :
    CochainComplex (ModuleCat.{0} ℝ) ℤ :=
  ((pointSupportFunctor z).mapHomologicalComplex (ComplexShape.up ℤ)).obj I

lemma pointSupportComplex_d_val (I : CochainComplex (RealSheaf X) ℤ) (z : X)
    (p q : ℤ) (s : (pointSupportComplex I z).X p) :
    ((pointSupportComplex I z).d p q s).val = (I.d p q).hom.app (op ⊤) s.val := rfl

/-- Cocycles written as raw global sections with their support and differential conditions. -/
def pointSupportCocycles (I : CochainComplex (RealSheaf X) ℤ) (z : X) (r : ℤ) :
    Submodule ℝ ((I.X r).obj.obj (op ⊤)) :=
  pointSupportedSections z (I.X r) ⊓ ((I.d r (r + 1)).hom.app (op ⊤)).hom.ker

/-- The concrete cocycle subtype agrees linearly with the kernel in the supported complex. -/
def pointSupportCycleEquiv (I : CochainComplex (RealSheaf X) ℤ) (z : X) (r : ℤ) :
    LinearMap.ker ((pointSupportComplex I z).d r (r + 1)).hom ≃ₗ[ℝ]
      pointSupportCocycles I z r where
  toFun s := ⟨s.val.val, s.val.property, congrArg Subtype.val s.property⟩
  invFun s := ⟨⟨s.val, s.property.1⟩, Subtype.ext s.property.2⟩
  left_inv s := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv s := by apply Subtype.ext; rfl
  map_add' s t := by apply Subtype.ext; rfl
  map_smul' c s := by apply Subtype.ext; rfl

/-- A raw supported top-cocycle coordinate computes the actual supported cohomology line. -/
def pointSupportHomologyEquivOfCoordinate
    (I : CochainComplex (RealSheaf X) ℤ) (z : X) (r : ℤ)
    (coord : pointSupportCocycles I z r →ₗ[ℝ] ℝ)
    (hsurj : Function.Surjective coord)
    (hker : ∀ s : pointSupportCocycles I z r,
      coord s = 0 ↔ ∃ t : (I.X (r - 1)).obj.obj (op ⊤),
        t ∈ pointSupportedSections z (I.X (r - 1)) ∧
          (I.d (r - 1) r).hom.app (op ⊤) t = s.val) :
    (pointSupportComplex I z).homology r ≃ₗ[ℝ] ℝ := by
  let e := pointSupportCycleEquiv I z r
  apply homologyEquivOfCoordinate (pointSupportComplex I z) r
    (coord.comp e.toLinearMap) (hsurj.comp e.surjective)
  intro s
  change coord (e s) = 0 ↔ _
  rw [hker]
  constructor
  · rintro ⟨t, ht, hdt⟩
    exact ⟨⟨t, ht⟩, Subtype.ext hdt⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.val, t.property, congrArg Subtype.val ht⟩

/-- Raw supported primitives give vanishing of the actual supported cohomology module. -/
theorem pointSupportHomology_isZero_of_primitives
    (I : CochainComplex (RealSheaf X) ℤ) (z : X) (r : ℤ)
    (h : ∀ s : (I.X r).obj.obj (op ⊤),
      s ∈ pointSupportedSections z (I.X r) → (I.d r (r + 1)).hom.app (op ⊤) s = 0 →
      ∃ t : (I.X (r - 1)).obj.obj (op ⊤),
        t ∈ pointSupportedSections z (I.X (r - 1)) ∧
          (I.d (r - 1) r).hom.app (op ⊤) t = s) :
    IsZero ((pointSupportComplex I z).homology r) := by
  apply homology_isZero_of_primitives
  intro s hs
  obtain ⟨t, ht, hdt⟩ := h s.val s.property (congrArg Subtype.val hs)
  exact ⟨⟨t, ht⟩, Subtype.ext hdt⟩

end
end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
