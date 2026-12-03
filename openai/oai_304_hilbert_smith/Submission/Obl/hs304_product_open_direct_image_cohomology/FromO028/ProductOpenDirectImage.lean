-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/ProductOpenDirectImage.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.OpenDerivedConstantImage
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.OpenContractibleBasis
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.TrivializedDerivedFormula
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SimplicialDerivedFiniteness

/-! The exact product-open direct-image consequence used by the sphere argument. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Convexity
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304SimplicialLocalProducts
open SingularProduct SimplicialDerived

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance productOpenDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

theorem product_open_direct_image_cohomology :
    ∀ (d N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (_hK : Set.Finite K.faces)
      (f : C(↥K.space, (TestSpace.sphere d).top))
      (W : Opens (TestSpace.sphere d).top) (m : ℕ)
      (L : PreAbstractSimplicialComplex (Fin m))
      (e : {x : ↥K.space // f x ∈ W} ≃ₜ (↥W × ↥(realization L))),
      (∀ x : {x : ↥K.space // f x ∈ W},
        ((e x).1 : (TestSpace.sphere d).top) = f x.val) →
      ∀ r : ℤ, Nonempty
        (((W.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℝ)).obj
          (cohomologySheaf (TestSpace.sphere d).top
            ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))) r)) ≅
          (constantSheaf (Opens.grothendieckTopology ↥W) (ModuleCat.{0} ℝ)).obj
            (if 0 ≤ r then
              (Submission.Lib.HS304Transgression.CupProduct.cochainComplex ℝ
                (TopCat.toSSet.obj (TopCat.of ↥(realization L)))).homology r.toNat
            else ModuleCat.of ℝ (Fin 0 → ℝ))) := by
  intro d N K hK f W m L e he r
  let F := TopCat.of (realization L)
  let B := TopCat.of W
  change Nonempty
    ((topologicalRestriction ℝ W).obj
      (cohomologySheaf (TestSpace.sphere d).top
        ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))) r) ≅
      constantModuleSheaf ℝ
        (if 0 ≤ r then
          (Submission.Lib.HS304Transgression.CupProduct.cochainComplex ℝ
            (TopCat.toSSet.obj F)).homology r.toNat
        else ModuleCat.of ℝ (Fin 0 → ℝ)) B)
  let q := restrictedProjection (TopCat.ofHom f) W
  let e' : TopCat.of ((Opens.map (TopCat.ofHom f)).obj W) ≃ₜ F × B :=
    e.trans (Homeomorph.prodComm _ _)
  have he' : ∀ x, (e' x).2 = q x := fun x => Subtype.ext (he x)
  have : TopologicalSpace.MetrizableSpace (StdSimplex ℝ (Fin m)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).metrizableSpace
  have : TopologicalSpace.MetrizableSpace F := inferInstanceAs
    (TopologicalSpace.MetrizableSpace (realization L))
  have : TopologicalSpace.MetrizableSpace (TestSpace.sphere d).top :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
  have : TopologicalSpace.MetrizableSpace B :=
    (show Topology.IsEmbedding (Subtype.val : W → (TestSpace.sphere d).top) from
      .subtypeVal).metrizableSpace
  have hF : HasContractibleOpenBasis F := realization_hasContractibleOpenBasis L
  have hB : HasContractibleOpenBasis B := hasContractibleOpenBasis_open
    (sphere_hasContractibleOpenBasis : HasContractibleOpenBasis (TestSpace.sphere d).top) W
  let et := trivializedConstantDirectImageIso ℝ
    (X := TopCat.of ((Opens.map (TopCat.ofHom f)).obj W)) F B q e' he'
  let er := constantImageOpenCohomologyIso (TopCat.ofHom f) W r ≪≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf B) r).mapIso et
  cases r with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_eq_left,
      Int.toNat_natCast] at er ⊢
    exact ⟨er ≪≫ derivedProductCohomologyIso ℝ F B hF hB n⟩
  | negSucc n =>
    rw [ite_eq_right (show ¬ (0 : ℤ) ≤ Int.negSucc n by omega)]
    have hz := IsZero.of_iso
      (derivedProductCohomology_negative ℝ F B hF hB (Int.negSucc n) (by omega)) er
    have hcoeff : IsZero (ModuleCat.of ℝ (Fin 0 → ℝ)) :=
      ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have hz' := (constantSheaf (Opens.grothendieckTopology B) (ModuleCat.{0} ℝ)).map_isZero hcoeff
    exact ⟨hz.iso hz'⟩

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
