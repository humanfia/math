import Submission.Obl.hs304_compact_character_class_covariance.QuotientPush
import Submission.Obl.hs304_compact_character_class_covariance.NeighborhoodGhosts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_proper_germ_quotient_identity
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance pushRoofDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pushRoofTests (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance pushRoofLocal {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j) (X Y : TestSpace) (g : C(X.top, Y.top))
  (U : Opens X.top) (V : Opens Y.top) (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V)
  [hsQ : (supportIn T X U).IsTriangulated] [hsR : (supportIn T Y V).IsTriangulated]
  (K : Intermediates.QuotientPush T X Y g U V Q R)

/-- The actual quotient arrow obtained by the given push and its projection comparison. -/
def quotientPushMap {A B : TestCategory X.top}
    (q : Q.projection.functor.obj A ⟶ Q.projection.functor.obj B) :
    R.projection.functor.obj ((T.push X Y g).functor.obj A) ⟶
      R.projection.functor.obj ((T.push X Y g).functor.obj B) :=
  (K.comparison.iso.app A).inv ≫ K.exactFunctor.functor.map q ≫ (K.comparison.iso.app B).hom

/-- The same actual core numerator and denominator are pushed. Naturality
alone pins the quotient arrow; no normalization of the comparison is needed. -/
theorem quotientPushMap_roof_square {A B M : TestCategory X.top}
    (s : M ⟶ A) (t : M ⟶ B)
    (q : Q.projection.functor.obj A ⟶ Q.projection.functor.obj B)
    (hq : Q.projection.functor.map s ≫ q = Q.projection.functor.map t) :
    R.projection.functor.map ((T.push X Y g).functor.map s) ≫
        quotientPushMap T X Y g U V Q R K q =
      R.projection.functor.map ((T.push X Y g).functor.map t) := by
  let F := K.exactFunctor.functor
  let σ := K.comparison.iso
  have hsn := σ.inv.naturality s
  change R.projection.functor.map ((T.push X Y g).functor.map s) ≫ (σ.app A).inv =
    (σ.app M).inv ≫ F.map (Q.projection.functor.map s) at hsn
  have htn := σ.hom.naturality t
  change F.map (Q.projection.functor.map t) ≫ (σ.app B).hom =
    (σ.app M).hom ≫ R.projection.functor.map ((T.push X Y g).functor.map t) at htn
  dsimp only [quotientPushMap]
  rw [reassoc_of% hsn, ← F.map_comp_assoc, hq, htn, Iso.inv_hom_id_assoc]

/-- A pushed core roof gives a genuine target neighborhood representative,
including after transport by a global core isomorphism of its endpoint. -/
theorem quotientPushMap_germRep_of_roof
    (hUV : Set.MapsTo g U V) {A M : TestCategory X.top}
    (s t : M ⟶ A) (hs : (supportIn T X U).trW s)
    (q : End (Q.projection.functor.obj A))
    (hq : Q.projection.functor.map s ≫ q = Q.projection.functor.map t)
    (B : TestCategory Y.top) (u : (T.push X Y g).functor.obj A ≅ B)
    (N : TestSpace) (k : C(N.top, Y.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (V : Set Y.top)ᶜ ⊆ Set.range k)
    (a : End (((T.inclusionDuality Y).functor ⋙
      (T.localTheory.restrict Y N k hk).functor).obj B))
    (hd : IsIso (((T.inclusionDuality Y).functor ⋙
      (T.localTheory.restrict Y N k hk).functor).map
        ((T.push X Y g).functor.map s ≫ u.hom)))
    (ha : ((T.inclusionDuality Y).functor ⋙ (T.localTheory.restrict Y N k hk).functor).map
        ((T.push X Y g).functor.map t ≫ u.hom) =
      ((T.inclusionDuality Y).functor ⋙ (T.localTheory.restrict Y N k hk).functor).map
        ((T.push X Y g).functor.map s ≫ u.hom) ≫ a) :
    GermRep T Y (openTestSpace Y V) (openTestInclusion Y V) N k hk R.projection.functor
      (R.projection.functor.map u.inv ≫ quotientPushMap T X Y g U V Q R K q ≫
        R.projection.functor.map u.hom) a := by
  let P := (T.push X Y g).functor
  let J := R.projection.functor
  let S := (T.inclusionDuality Y).functor ⋙ (T.localTheory.restrict Y N k hk).functor
  let L := (T.localTheory.restrict N N (ContinuousMap.id N.top) Topology.IsOpenEmbedding.id).functor
  let d := P.map s ≫ u.hom
  let e := P.map t ≫ u.hom
  change S.map e = S.map d ≫ a at ha
  letI := projection_isLocalization T Y V R
  haveI : IsIso (J.map (P.map s)) := Localization.inverts J (supportIn T Y V).trW _
    (push_trW T X Y g U V hUV s hs)
  haveI : IsIso (J.map d) := by
    dsimp only [d]
    rw [J.map_comp]
    infer_instance
  haveI : IsIso (S.map d) := hd
  have hpush := quotientPushMap_roof_square T X Y g U V Q R K s t q hq
  have hroof : J.map d ≫ (J.map u.inv ≫ quotientPushMap T X Y g U V Q R K q ≫ J.map u.hom) =
      J.map e := by
    dsimp only [d, e]
    rw [J.map_comp, J.map_comp]
    simp only [Category.assoc]
    rw [← J.map_comp_assoc u.hom u.inv, u.hom_inv_id, J.map_id, Category.id_comp]
    simpa only [J, P, Category.assoc] using
      congrArg (fun z => z ≫ J.map u.hom) hpush
  refine ⟨N, ContinuousMap.id N.top, Topology.IsOpenEmbedding.id, ?_, P.obj M,
    d, e, inferInstance, ?_, ?_, hroof⟩
  · simpa only [ContinuousMap.comp_id, range_openTestInclusion] using hN
  · change IsIso (L.map (S.map d))
    infer_instance
  · change L.map (S.map e) = L.map (S.map d) ≫ L.map a
    rw [← L.map_comp, ← ha]

/-- The pushed roof may satisfy its local equation only after shrinking
inside the chosen target puncture. The quotient arrow is unchanged. -/
theorem quotientPushMap_germRep_of_refined_roof
    (hUV : Set.MapsTo g U V) {A M : TestCategory X.top}
    (s t : M ⟶ A) (hs : (supportIn T X U).trW s)
    (q : End (Q.projection.functor.obj A))
    (hq : Q.projection.functor.map s ≫ q = Q.projection.functor.map t)
    (B : TestCategory Y.top) (u : (T.push X Y g).functor.obj A ≅ B)
    (N : TestSpace) (k : C(N.top, Y.top)) (hk : Topology.IsOpenEmbedding k)
    (W : TestSpace) (l : C(W.top, N.top)) (hl : Topology.IsOpenEmbedding l)
    (hW : (V : Set Y.top)ᶜ ⊆ Set.range (k.comp l))
    (a : End (((T.inclusionDuality Y).functor ⋙
      (T.localTheory.restrict Y N k hk).functor).obj B))
    (hd : IsIso ((T.localTheory.restrict N W l hl).functor.map
      (((T.inclusionDuality Y).functor ⋙ (T.localTheory.restrict Y N k hk).functor).map
        ((T.push X Y g).functor.map s ≫ u.hom))))
    (ha : (T.localTheory.restrict N W l hl).functor.map
        (((T.inclusionDuality Y).functor ⋙ (T.localTheory.restrict Y N k hk).functor).map
          ((T.push X Y g).functor.map t ≫ u.hom)) =
      (T.localTheory.restrict N W l hl).functor.map
        (((T.inclusionDuality Y).functor ⋙ (T.localTheory.restrict Y N k hk).functor).map
          ((T.push X Y g).functor.map s ≫ u.hom)) ≫
        (T.localTheory.restrict N W l hl).functor.map a) :
    GermRep T Y (openTestSpace Y V) (openTestInclusion Y V) N k hk R.projection.functor
      (R.projection.functor.map u.inv ≫ quotientPushMap T X Y g U V Q R K q ≫
        R.projection.functor.map u.hom) a := by
  let P := (T.push X Y g).functor
  let J := R.projection.functor
  let S := (T.inclusionDuality Y).functor ⋙ (T.localTheory.restrict Y N k hk).functor
  let L := (T.localTheory.restrict N W l hl).functor
  let d := P.map s ≫ u.hom
  let e := P.map t ≫ u.hom
  letI := projection_isLocalization T Y V R
  haveI : IsIso (J.map (P.map s)) := Localization.inverts J (supportIn T Y V).trW _
    (push_trW T X Y g U V hUV s hs)
  haveI : IsIso (J.map d) := by
    dsimp only [d]
    rw [J.map_comp]
    infer_instance
  have hpush := quotientPushMap_roof_square T X Y g U V Q R K s t q hq
  have hroof : J.map d ≫ (J.map u.inv ≫ quotientPushMap T X Y g U V Q R K q ≫ J.map u.hom) =
      J.map e := by
    dsimp only [d, e]
    rw [J.map_comp, J.map_comp]
    simp only [Category.assoc]
    rw [← J.map_comp_assoc u.hom u.inv, u.hom_inv_id, J.map_id, Category.id_comp]
    simpa only [J, P, Category.assoc] using
      congrArg (fun z => z ≫ J.map u.hom) hpush
  refine ⟨W, l, hl, ?_, P.obj M, d, e, inferInstance, hd, ha, hroof⟩
  simpa only [range_openTestInclusion] using hW

end
end Submission.Obl.hs304_compact_character_class_covariance
