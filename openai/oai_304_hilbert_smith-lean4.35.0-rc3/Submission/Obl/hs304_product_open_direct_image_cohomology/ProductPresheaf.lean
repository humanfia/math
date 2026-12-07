import Submission.Lib.HS304TestTopology.ContractibleBasis
import Submission.Lib.HS304Transgression.CochainComparison
import Submission.Obl.hs304_relative_dress_fiber_model.HomologyTools
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.ConstantSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_product_open_direct_image_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304TestTopology Submission.Lib.HS304Transgression

noncomputable section

/-- Products of base opens with a fixed fibre. -/
def productOpensToTop (V F : TopCat.{0}) : Opens V ⥤ TopCat.{0} where
  obj U := TopCat.of (U × F)
  map i := TopCat.ofHom ⟨fun p => (i p.1, p.2),
    ((Opens.isOpenEmbedding_of_le i.le).continuous.comp continuous_fst).prodMk continuous_snd⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A contravariant topological invariant on the products of base opens. -/
def productInvariantPresheaf (R : Type) [Ring R] (V F : TopCat.{0})
    (H : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} R) : V.Presheaf (ModuleCat.{0} R) :=
  (productOpensToTop V F).op ⋙ H

/-- Pullback by fibre projection gives the comparison from constant coefficients. -/
def constantProductInvariantMap (R : Type) [Ring R] (V F : TopCat.{0})
    (H : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} R) :
    (Functor.const (Opens V)ᵒᵖ).obj (H.obj (op F)) ⟶ productInvariantPresheaf R V F H where
  app U := H.map (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(U.unop × F, F))).op
  naturality U P i := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    symm
    change H.map (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(U.unop × F, F))).op ≫
      H.map ((productOpensToTop V F).map i.unop).op = _
    rw [← H.map_comp]
    rfl

/-- Contractible neighbourhoods detect local injectivity of the product comparison. -/
theorem constantProductInvariantMap_locallyInjective (R : Type) [Ring R]
    (V F : TopCat.{0}) (H : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} R)
    (hV : HasContractibleOpenBasis V)
    (hH : ∀ U : Opens V, ContractibleSpace U →
      IsIso ((constantProductInvariantMap R V F H).app (op U))) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology V)
      (constantProductInvariantMap R V F H) where
  equalizerSieve_mem {U} a b hab := by
    intro x hx
    change H.obj (op F) at a b
    obtain ⟨S, hSo, hxS, hSU, hSc⟩ := hV x U.unop U.unop.isOpen hx
    let S' : Opens V := ⟨S, hSo⟩
    haveI := hH S' hSc
    have hi : Function.Injective ((constantProductInvariantMap R V F H).app (op S')) :=
      (ConcreteCategory.isIso_iff_bijective _).mp inferInstance |>.1
    have heq : a = b := hi (by
      have h := congrArg ((productInvariantPresheaf R V F H).map (homOfLE (show S' ≤ U.unop from hSU)).op) hab
      have hn : (constantProductInvariantMap R V F H).app U ≫
          (productInvariantPresheaf R V F H).map
            (homOfLE (show S' ≤ U.unop from hSU)).op =
            (constantProductInvariantMap R V F H).app (op S') := by
        change H.map (TopCat.ofHom
          (⟨Prod.snd, continuous_snd⟩ : C(U.unop × F, F))).op ≫
            H.map ((productOpensToTop V F).map
              (homOfLE (show S' ≤ U.unop from hSU))).op = _
        rw [← H.map_comp]
        rfl
      change ((constantProductInvariantMap R V F H).app U ≫
          (productInvariantPresheaf R V F H).map
            (homOfLE (show S' ≤ U.unop from hSU)).op) a =
        ((constantProductInvariantMap R V F H).app U ≫
          (productInvariantPresheaf R V F H).map
            (homOfLE (show S' ≤ U.unop from hSU)).op) b at h
      rw [hn] at h
      exact h)
    exact ⟨U.unop, 𝟙 _, heq, hx⟩

/-- Every local invariant class comes from constant fibre coefficients after
shrinking to a contractible base neighbourhood. -/
theorem constantProductInvariantMap_locallySurjective (R : Type) [Ring R]
    (V F : TopCat.{0}) (H : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} R)
    (hV : HasContractibleOpenBasis V)
    (hH : ∀ U : Opens V, ContractibleSpace U →
      IsIso ((constantProductInvariantMap R V F H).app (op U))) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology V)
      (constantProductInvariantMap R V F H) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U s x hx
  obtain ⟨S, hSo, hxS, hSU, hSc⟩ := hV x U U.isOpen hx
  let S' : Opens V := ⟨S, hSo⟩
  haveI := hH S' hSc
  obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective
    ((constantProductInvariantMap R V F H).app (op S'))).mp inferInstance).2
      ((productInvariantPresheaf R V F H).map (homOfLE (show S' ≤ U from hSU)).op s)
  exact ⟨S', hSU, ⟨a, ha⟩, hxS⟩

/-- Sheafification of a product invariant is the actual constant sheaf when
projections over contractible base opens induce isomorphisms. -/
def productInvariantSheafIso (R : Type) [Ring R]
    (V F : TopCat.{0}) (H : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} R)
    (hV : HasContractibleOpenBasis V)
    (hH : ∀ U : Opens V, ContractibleSpace U →
      IsIso ((constantProductInvariantMap R V F H).app (op U))) :
    (presheafToSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} R)).obj
      (productInvariantPresheaf R V F H) ≅
      (constantSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} R)).obj (H.obj (op F)) := by
  letI := constantProductInvariantMap_locallyInjective R V F H hV hH
  letI := constantProductInvariantMap_locallySurjective R V F H hV hH
  haveI : IsIso ((presheafToSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} R)).map
      (constantProductInvariantMap R V F H)) :=
    ((Opens.grothendieckTopology V).W_iff _).mp
      ((Opens.grothendieckTopology V).W_of_isLocallyBijective _)
  exact (asIso ((presheafToSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} R)).map
    (constantProductInvariantMap R V F H))).symm

/-- The fibre projection is a homotopy equivalence over a contractible base. -/
def contractibleProductProjectionEquiv (U F : Type) [TopologicalSpace U]
    [TopologicalSpace F] [ContractibleSpace U] : ContinuousMap.HomotopyEquiv (U × F) F :=
  ((Classical.choice (ContractibleSpace.hequiv_unit U)).prodCongr
    (ContinuousMap.HomotopyEquiv.refl F)).trans
      (Homeomorph.uniqueProd Unit F).toHomotopyEquiv

/-- Singular cohomology is unchanged by projection from a contractible base product. -/
theorem constantProductSingularMap_isIso (R : Type) [Field R]
    (V F : TopCat.{0}) (n : ℕ) (U : Opens V) (hU : ContractibleSpace U) :
    IsIso ((constantProductInvariantMap R V F
      (FieldCohomology.singularCohomologyFunctor R n)).app (op U)) := by
  haveI := hU
  let p : TopCat.of (U × F) ⟶ F := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  change IsIso ((FieldCohomology.singularCohomologyFunctor R n).map p.op)
  apply (FieldCohomology.singularCohomology_map_isIso_iff R p n).mpr
  let e := contractibleProductProjectionEquiv U F
  have he : TopCat.ofHom e.toFun = p := by ext x; rfl
  rw [← he]
  exact Submission.Obl.hs304_relative_dress_fiber_model.singularHomology_isIso_of_homotopyEquiv
    (ModuleCat.of R R) n e

/-- The cohomology functor's coefficient agrees with the frozen literal cochain coefficient. -/
def singularCohomologyCoefficientIso (R : Type) [Field R] (F : TopCat.{0}) (n : ℕ) :
    (FieldCohomology.singularCohomologyFunctor R n).obj (op F) ≅
      (CupProduct.cochainComplex R (TopCat.toSSet.obj F)).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℕ) n).mapIso
    (CupProduct.cochainComplexIso R (TopCat.toSSet.obj F))

/-- Sheafified singular cohomology of a product is constant on a base with a
contractible open neighbourhood basis, with the precise cochain coefficient. -/
def productSingularCohomologySheafIso (R : Type) [Field R]
    (V F : TopCat.{0}) (hV : HasContractibleOpenBasis V) (n : ℕ) :
    (presheafToSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} R)).obj
      (productInvariantPresheaf R V F (FieldCohomology.singularCohomologyFunctor R n)) ≅
      (constantSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} R)).obj
        ((CupProduct.cochainComplex R (TopCat.toSSet.obj F)).homology n) :=
  productInvariantSheafIso R V F (FieldCohomology.singularCohomologyFunctor R n) hV
      (constantProductSingularMap_isIso R V F n) ≪≫
    (constantSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} R)).mapIso
      (singularCohomologyCoefficientIso R F n)

end

end Submission.Obl.hs304_product_open_direct_image_cohomology
