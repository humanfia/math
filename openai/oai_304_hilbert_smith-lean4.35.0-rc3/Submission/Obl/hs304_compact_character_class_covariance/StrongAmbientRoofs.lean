import Submission.Obl.hs304_compact_character_class_covariance.GermAmbientPin
import Submission.Obl.hs304_compact_character_class_covariance.QuotientProjectorComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance strongAmbientRoofDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance strongAmbientRoofTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance strongAmbientRoofLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Retain the actual quotient arrow, compact support denominator and
ambient double-restriction equation in one roof. -/
theorem germHom_strongAmbientRoof {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hsQ : (supportIn T X U).IsTriangulated] (G : Q.Germs)
    (b : X.top) (hb : b ∈ U) (A B : TestCategory X.top)
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) :
    ∃ (V : TestSpace) (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l),
      (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l) ∧
      ∃ (M : TestCategory X.top) (s : M ⟶ A) (t : M ⟶ B),
        (supportIn T X U).trW s ∧
        IsIso ((derivedRestriction (TopCat.ofHom l) hl).map
          ((derivedRestriction (TopCat.ofHom (punctureInclusion X b))
            (punctureInclusion_open X b)).map s.hom)) ∧
        (derivedRestriction (TopCat.ofHom l) hl).map
            ((derivedRestriction (TopCat.ofHom (punctureInclusion X b))
              (punctureInclusion_open X b)).map t.hom) =
          (derivedRestriction (TopCat.ofHom l) hl).map
              ((derivedRestriction (TopCat.ofHom (punctureInclusion X b))
                (punctureInclusion_open X b)).map s.hom) ≫
            (derivedRestriction (TopCat.ofHom l) hl).map
              (germAmbient T X (puncture X b) (punctureInclusion X b)
                (punctureInclusion_open X b) f) ∧
        Q.projection.functor.map s ≫ G.hom b hb A B f = Q.projection.functor.map t := by
  obtain ⟨V, l, hl, hV, M, s, t, hs, hd, ht, hq⟩ :=
    germHom_strongRoof T hT X U Q G b hb A B f
  let e := doubleGermAmbientIso T X (puncture X b) V
    (punctureInclusion X b) (punctureInclusion_open X b) l hl
  let I := localInclusion (T.localData V)
  let L := (T.localTheory.restrict (puncture X b) V l hl).functor
  haveI := hd
  have hd' := (NatIso.isIso_map_iff e s).mp
    (show IsIso (I.map (L.map ((coreRestriction T X b).map s))) by infer_instance)
  have hI := congrArg I.map ht
  rw [I.map_comp] at hI
  have hA := natIso_transport_roof e s t (I.map (L.map f)) hI
  change (derivedRestriction (TopCat.ofHom l) hl).map
      ((derivedRestriction (TopCat.ofHom (punctureInclusion X b))
        (punctureInclusion_open X b)).map t.hom) =
    (derivedRestriction (TopCat.ofHom l) hl).map
      ((derivedRestriction (TopCat.ofHom (punctureInclusion X b))
        (punctureInclusion_open X b)).map s.hom) ≫
      (e.inv.app A ≫ I.map (L.map f) ≫ e.hom.app B) at hA
  rw [doubleGermAmbientIso_map T X (puncture X b) V
    (punctureInclusion X b) (punctureInclusion_open X b) l hl f] at hA
  exact ⟨V, l, hl, hV, M, s, t, hs, hd', hA, hq⟩

end
end Submission.Obl.hs304_compact_character_class_covariance
