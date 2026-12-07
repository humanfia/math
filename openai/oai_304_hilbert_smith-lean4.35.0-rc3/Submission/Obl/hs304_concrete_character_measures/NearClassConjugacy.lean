import Submission.Obl.hs304_concrete_character_measures.LocalizedNearIsometry
import Submission.Obl.hs304_concrete_character_measures.NeighborhoodIndependence
import Submission.Obl.hs304_concrete_character_measures.Assembly

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance nearClassDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y
local instance nearClassTests (Y : TopCat.{0}) : (testObjects Y).IsTriangulated :=
  testObjects_triangulated Y
local instance nearClassLocal {Y : TestSpace} (M : LocalCategoryData Y) :
    M.objects.IsTriangulated := M.triangulated
local instance nearClassElementary {D : Type*} [Category* D] [Preadditive D]
    [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (d : Submission.Lib.HS304SheafWitt.Duality D) :
    (elementaryDuality d).functor.Additive := d.additive

section General

variable {j : ℕ} (T : Geometry j) (L : LocalizationSystem T) (X : CompactTest)
  (b : X.space.top) (A : (T.duality X.space).Form) {Γ : Type*}
  (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
    (elementaryForm (T.localTheory.duality (puncture X.space b))
      (restrictedForm T X.space b A)) Γ)

/-- An intertwining native coefficient isomorphism needs to preserve the
pairing only near the closed complement to identify the integral classes. -/
theorem neighborhoodProjectorClass_conjugate_of_agreeNear
    (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (U : Opens X.space.top) (hb : b ∈ U) (hc : ContractibleSpace U)
    (u : (restrictedForm T X.space b A).obj ≅ (restrictedForm T X.space b A).obj)
    (hnear : AgreeNear T X.space U b
      (u.hom ≫ (restrictedForm T X.space b A).pairing.hom ≫
        (T.localTheory.duality (puncture X.space b)).map u.hom)
      (restrictedForm T X.space b A).pairing.hom)
    (E F : Set Γ) (hcomm : P.projector E ≫ u.hom = u.hom ≫ P.projector F) :
    neighborhoodProjectorClass T L X b A P E U hb hc =
      neighborhoodProjectorClass T L X b A P F U hb hc := by
  let Q := L.localize X U ⟨b, hb⟩ hc
  letI := Q.supportTriangulated
  let G := L.germs X U ⟨b, hb⟩ hc
  let B := Q.projection.toDualityFunctor.mapForm A
  let Pq := G.mapProjectors Q b hb A P
  obtain ⟨g, hg⟩ := localizedGermIsometryOfAgreeNear T Q hG G b hb A u hnear
  have hq : G.hom b hb A.obj A.obj (P.projector E) ≫ G.hom b hb A.obj A.obj u.hom =
      G.hom b hb A.obj A.obj u.hom ≫ G.hom b hb A.obj A.obj (P.projector F) :=
    (G.composition b hb A.obj A.obj A.obj (P.projector E) u.hom).symm.trans
      ((congrArg (G.hom b hb A.obj A.obj) hcomm).trans
        (G.composition b hb A.obj A.obj A.obj u.hom (P.projector F)))
  have hpg : Pq.projector E ≫ g.iso.hom = g.iso.hom ≫ Pq.projector F := by
    change G.hom b hb A.obj A.obj (P.projector E) ≫ g.iso.hom =
      g.iso.hom ≫ G.hom b hb A.obj A.obj (P.projector F)
    rw [hg]
    exact hq
  change Q.equivalence.symm (nativeProjectorClass Q.duality B Pq E) =
    Q.equivalence.symm (nativeProjectorClass Q.duality B Pq F)
  apply congrArg Q.equivalence.symm
  rw [nativeProjectorClass_eq_map_measure, nativeProjectorClass_eq_map_measure]
  exact congrArg (ConcreteBridge.formToConcreteWitt Q.duality)
    (Pq.measure_eq_of_conjugate g E F hpg)

end General

/-- The frozen integral character class has the same conjugacy consequence
from preservation near any one contractible neighborhood of infinity. -/
theorem liftedClass_conjugate_of_agreeNear {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (L : LocalizationSystem T) (C : Chart j p) (X : CompactTest)
    (t : C(C.Orbit, X.space.top)) (S : SpectralData T C X.space t)
    (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (U : Opens X.space.top) (hb : t C.infinity ∈ U) (hc : ContractibleSpace U)
    (u : (spectralForm T C X.space t).obj ≅ (spectralForm T C X.space t).obj)
    (hnear : AgreeNear T X.space U (t C.infinity)
      (u.hom ≫ (spectralForm T C X.space t).pairing.hom ≫
        (T.localTheory.duality (puncture X.space (t C.infinity))).map u.hom)
      (spectralForm T C X.space t).pairing.hom)
    (E F : Set (CommGroup.primaryComponent Circle p))
    (hcomm : S.projectors.projector E ≫ u.hom = u.hom ≫ S.projectors.projector F) :
    liftedClass T L C X t S E = liftedClass T L C X t S F := by
  rw [liftedClass_eq_neighborhoodProjectorClass T L X C t S E U hb hc,
    liftedClass_eq_neighborhoodProjectorClass T L X C t S F U hb hc]
  exact neighborhoodProjectorClass_conjugate_of_agreeNear T L X (t C.infinity)
    (totalForm T C X.space t) S.projectors hG U hb hc u hnear E F hcomm

end
end Submission.Obl.hs304_concrete_character_measures
