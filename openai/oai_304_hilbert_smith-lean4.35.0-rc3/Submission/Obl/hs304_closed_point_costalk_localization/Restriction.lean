import Submission.Lib.HS304DerivedSheaves.DerivedPullback
import Submission.Obl.hs304_closed_point_costalk_localization.PointKernel
import Submission.Obl.hs304_closed_point_costalk_localization.TriangleHom

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_closed_point_costalk_localization

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Classical Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance restrictionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The literal inclusion occurring in the frozen restriction hypothesis. -/
abbrev punctureInclusion (X : TopCat.{0}) (z : X) :
    TopCat.of {x : X // x ≠ z} ⟶ X :=
  TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap {x : X // x ≠ z} X)

lemma punctureOpenEmbedding (X : TopCat.{0}) [T1Space X] (z : X) :
    IsOpenEmbedding (punctureInclusion X z) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal

/-- The localization short exact sequence. -/
abbrev pointSequence (X : TopCat.{0}) (z : X) : ShortComplex (RealSheaf X) :=
  ShortComplex.mk (kernel.ι (pointQuotient X z)) (pointQuotient X z)
    (kernel.condition _)

lemma pointSequence_shortExact (X : TopCat.{0}) [T1Space X] (z : X) :
    (pointSequence X z).ShortExact where
  exact := ShortComplex.exact_kernel _
  epi_g := pointQuotient_epi X z

/-- The actual bounded-below derived localization triangle. -/
abbrev pointTriangle (X : TopCat.{0}) [T1Space X] (z : X) : Triangle (Ambient X) :=
  Poly.singleTrianglePlus (pointSequence_shortExact X z)

lemma pointTriangle_distinguished (X : TopCat.{0}) [T1Space X] (z : X) :
    pointTriangle X z ∈ distTriang (Ambient X) :=
  Poly.singleTrianglePlus_distinguished (pointSequence_shortExact X z)

/-- The first object has zero stalks outside the punctured space. -/
lemma pointKernel_supported (X : TopCat.{0}) [T1Space X] (z : X) :
    SupportedIn X (pointTriangle X z).obj₁ (Set.range (punctureInclusion X z)) := by
  intro x hx r
  have h : x = z := by
    by_contra h
    exact hx ⟨⟨x, h⟩, rfl⟩
  subst x
  exact single_stalk_zero _ z (pointKernel_stalk_zero X z) r

/-- The first arrow becomes an isomorphism on the punctured space. -/
lemma pointKernel_restriction_iso (X : TopCat.{0}) [T1Space X] (z : X) :
    IsIso ((derivedRestriction (punctureInclusion X z) (punctureOpenEmbedding X z)).map
      (pointTriangle X z).mor₁) := by
  apply (isIso_derivedRestriction_map_iff _ _ _ (pointTriangle_distinguished X z)).2
  intro y r
  exact single_stalk_zero _ y.val (skyscraper_stalk_zero z y.val y.property _) r

/-- The canonical derived inverse image agrees with the sectionwise open restriction. -/
def punctureRestrictionIso (X : TopCat.{0}) [T1Space X] (z : X) :
    Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) (punctureInclusion X z) ≅
      derivedRestriction (punctureInclusion X z) (punctureOpenEmbedding X z) :=
  Submission.Lib.HS304DerivedSheaves.derivedPlusNatIso
    ((punctureOpenEmbedding X z).sheafPullbackIso (ModuleCat ℝ))

/-- Literal restriction surjectivity supplies the arrow needed in the Hom sequence. -/
lemma pointKernel_precomp_surjective (X : TopCat.{0}) [T1Space X] (z : X) (B : Ambient X)
    (h : Function.Surjective
      ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
        (punctureInclusion X z)).map : (realConstantComplex X ⟶ B) → _)) :
    Function.Surjective (fun f : realConstantComplex X ⟶ B =>
      (pointTriangle X z).mor₁ ≫ f) := by
  have := pointKernel_restriction_iso X z
  apply precomp_surjective_of_restriction
    (derivedRestriction (punctureInclusion X z) (punctureOpenEmbedding X z))
  · exact derivedRestriction_map_bijective _ _ _ B _ (fun _ h => h)
      (pointKernel_supported X z)
  · exact map_surjective_of_natIso (punctureRestrictionIso X z) h

/-- Localization vanishing, before the harmless point-coefficient identification. -/
lemma pointTriangle_hom_subsingleton (X : TopCat.{0}) [T1Space X] (z : X) (t : ℤ)
    (hzero : Subsingleton (realConstantComplex X ⟶ (realConstantComplex X)⟦t⟧))
    (hsurj : Function.Surjective
      ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
        (punctureInclusion X z)).map :
          (realConstantComplex X ⟶ (realConstantComplex X)⟦t - 1⟧) → _)) :
    Subsingleton ((pointTriangle X z).obj₃ ⟶ (realConstantComplex X)⟦t⟧) :=
  triangleHom_subsingleton_shift (pointTriangle X z) (pointTriangle_distinguished X z)
    (realConstantComplex X) t hzero (pointKernel_precomp_surjective X z _ hsurj)

end
end Submission.Obl.hs304_closed_point_costalk_localization
