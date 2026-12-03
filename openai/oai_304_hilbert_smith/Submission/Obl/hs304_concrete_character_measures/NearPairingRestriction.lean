import Submission.Obl.hs304_concrete_character_measures.NativeGerms
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt

noncomputable section

local instance nearPairingDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nearPairingLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Preservation of the mapped form on ONE neighborhood of the closed
complement gives the exact native pairing relation used by germ descent.
No degree-zero or derived local-faithfulness assumption is needed. -/
theorem agreeNear_pairing_of_restricted_preservation {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top) (b : X.top)
    (V : TestSpace) (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l)
    (hcover : (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l))
    (A : (T.localTheory.duality (puncture X b)).Form) (u : A.obj ⟶ A.obj)
    (hu : let R := T.localTheory.restrict (puncture X b) V l hl
      let B := R.toDualityFunctor.mapForm A
      R.functor.map u ≫ B.pairing.hom ≫
        (T.localTheory.duality V).map (R.functor.map u) = B.pairing.hom) :
    AgreeNear T X U b (u ≫ A.pairing.hom ≫
      (T.localTheory.duality (puncture X b)).map u) A.pairing.hom := by
  refine ⟨V, l, hl, hcover, ?_⟩
  let R := T.localTheory.restrict (puncture X b) V l hl
  apply (cancel_mono (R.toDualityFunctor.compare A.obj).hom).mp
  calc
    _ = R.functor.map u ≫
        (R.functor.map A.pairing.hom ≫ (R.toDualityFunctor.compare A.obj).hom) ≫
          (T.localTheory.duality V).map (R.functor.map u) := by
      simp only [Functor.map_comp, Category.assoc]
      rw [R.toDualityFunctor.naturality u]
    _ = _ := hu

/-- Equality to the restriction of a genuine native isometry on that one
neighborhood suffices for the same exact germ pairing relation. -/
theorem agreeNear_pairing_of_restricted_isometry {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top) (b : X.top)
    (V : TestSpace) (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l)
    (hcover : (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l))
    (A : (T.localTheory.duality (puncture X b)).Form) (u : A.obj ⟶ A.obj)
    (v : A.Isometry A)
    (hu : (T.localTheory.restrict (puncture X b) V l hl).functor.map u =
      (T.localTheory.restrict (puncture X b) V l hl).functor.map v.iso.hom) :
    AgreeNear T X U b (u ≫ A.pairing.hom ≫
      (T.localTheory.duality (puncture X b)).map u) A.pairing.hom := by
  apply agreeNear_pairing_of_restricted_preservation T X U b V l hl hcover A u
  dsimp only
  rw [hu]
  exact (nativeMapIsometry
    (T.localTheory.restrict (puncture X b) V l hl).toDualityFunctor v).preserves

end
end Submission.Obl.hs304_concrete_character_measures
