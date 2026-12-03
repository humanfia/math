import Submission.Obl.hs304_compact_character_class_covariance.CanonicalPushedGerm
import Submission.Obl.hs304_compact_character_class_covariance.PushedProjectors
import Submission.Obl.hs304_compact_character_class_covariance.NativeSphereOpenScalar
import Submission.Obl.hs304_compact_character_class_covariance.CovarianceAssembly

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_proper_germ_quotient_identity
open Intermediates

noncomputable section

local instance finalCovarianceDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance finalCovarianceTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance finalCovarianceLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Canonical model transport and global sphere-push rigidity identify
the actual native quotient spectral classes under compact pushforward. -/
theorem quotientProjectorCovariance {j : ℕ} (T : Geometry j) :
    CovarianceAssembly.QuotientProjectorCovariance T := by
  intro p hp C hmet X Y t g S S' U V hb hUV Q R G H K
  letI := Q.supportTriangulated
  letI := R.supportTriangulated
  intro E
  let Z := TestSpace.sphere (2 * j + 3)
  let f := C.testMap X.space t
  let v := Classical.choice (T.compositionComparison Z X.space Y.space f g)
  let A := totalForm T C X.space t
  let A' := totalForm T C Y.space (g.comp t)
  let P := G.mapProjectors Q (t C.infinity) hb A S.projectors
  let P' := H.mapProjectors R ((g.comp t) C.infinity) (hUV hb) A' S'.projectors
  let Ppush := compositeQuotientProjectors T Z X.space Y.space f g U V Q R K v (spherePlane T) P
  change K.classMap (nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A) P E) =
    nativeProjectorClass R.duality (R.projection.toDualityFunctor.mapForm A') P' E
  have hm := compositeQuotientProjectors_class T Z X.space Y.space f g U V Q R K v (spherePlane T) P E
  change K.classMap (nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A) P E) =
    nativeProjectorClass R.duality (R.projection.toDualityFunctor.mapForm A') Ppush E at hm
  rw [hm]
  let b := (g.comp t) C.infinity
  let N := puncture Y.space b
  let i := punctureInclusion Y.space b
  let hi := punctureInclusion_open Y.space b
  have hcover : (V : Set Y.space.top)ᶜ ⊆ Set.range i := by
    intro y hy
    refine ⟨⟨y, ?_⟩, rfl⟩
    show y ≠ b
    intro h
    exact hy (h ▸ hUV hb)
  apply nativeProjectorClass_eq_of_neighborhood_representatives T (germLocalization j T)
    Y.space V R N i hi hcover A' Ppush P' E
    (chartTwistedProjector T C X.space Y.space t g v S' E) (S'.projectors.projector E)
  · have hrep := chartPushedProjector_germRep T C X Y t g S S' U V hb hUV Q R G K v E
    change GermRep T Y.space (openTestSpace Y.space V) (openTestInclusion Y.space V) N i hi
      R.projection.functor (Ppush.projector E) _
    rw [compositeQuotientProjectors_projector T Z X.space Y.space f g U V Q R K v (spherePlane T) P E]
    exact hrep
  · exact germHom_germRep T (germLocalization j T) Y.space V R H b (hUV hb)
      A'.obj A'.obj (S'.projectors.projector E)
  · intro q
    dsimp only [chartTwistedProjector, chartCompositionDefect]
    exact nativeSpherePush_germ_homology_conjugation_eq T Y.space
      (C.testMap Y.space (g.comp t)) N i hi
      (nativeCompositionDefect T Z X.space Y.space f g v.iso)
      (spherePlane T).obj (S'.projectors.projector E) q

theorem compactCovariance {j : ℕ} (T : Geometry j) (L : LocalizationSystem T) :
    CompactCovariance T L :=
  CovarianceAssembly.compactCovariance_of_quotientProjectorCovariance T L (quotientProjectorCovariance T)

end
end Submission.Obl.hs304_compact_character_class_covariance
