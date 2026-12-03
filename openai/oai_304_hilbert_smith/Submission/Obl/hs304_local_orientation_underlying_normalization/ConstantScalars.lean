import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_orientation_underlying_normalization

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SheafCharacters

noncomputable section

local instance scalarDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance scalarSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X
local instance scalarAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance scalarLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- A natural map from the constant rank-one presheaf is determined by a
single coefficient when the space is preconnected. -/
theorem constantPresheaf_map_scalar (X : TopCat.{0}) [PreconnectedSpace X]
    (a : (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ) ⟶
      locallyConstantModulePresheaf ℝ X) :
    ∃ c : ℝ, a = c • constantToLocallyConstant ℝ X := by
  classical
  have : PreconnectedSpace (⊤ : Opens X) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ
  obtain ⟨c, hc⟩ := (a.app (op ⊤) (1 : ℝ)).exists_eq_const
  refine ⟨c, ?_⟩
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ℝ at r
  apply LocallyConstant.ext
  intro x
  have hn := a.naturality (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  have hn' := congrArg (fun f => f r) hn
  change (show LocallyConstant U.unop ℝ from a.app U r) x = c * r
  have ht : a.app (op ⊤) r = r • a.app (op ⊤) (1 : ℝ) := by
    simpa using (a.app (op ⊤)).hom.map_smul r (1 : ℝ)
  have hx : (show LocallyConstant U.unop ℝ from a.app U r) x =
      (show LocallyConstant (⊤ : Opens X) ℝ from a.app (op ⊤) r) ⟨x.val, trivial⟩ := by
    exact (congrArg (fun s : LocallyConstant U.unop ℝ => s x) hn')
  rw [hx, ht, hc]
  change r * c = c * r
  exact mul_comm r c

/-- Morphisms from the real constant sheaf to its locally constant model
are uniform scalar multiples of the canonical comparison. -/
theorem realConstant_toLocallyConstant_scalar (X : TopCat.{0}) [PreconnectedSpace X]
    (f : realConstant X ⟶ locallyConstantModuleSheaf ℝ X) :
    ∃ c : ℝ, f = c • (constantSheafLocallyConstantIso ℝ X).hom := by
  let P := (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ)
  obtain ⟨c, hc⟩ := constantPresheaf_map_scalar X
    (toSheafify (Opens.grothendieckTopology X) P ≫ f.hom)
  refine ⟨c, ?_⟩
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology X) _ _
    (locallyConstantModuleSheaf ℝ X).property
  change toSheafify (Opens.grothendieckTopology X) P ≫ f.hom =
    toSheafify (Opens.grothendieckTopology X) P ≫
      (c • (constantSheafLocallyConstantIso ℝ X).hom.hom)
  rw [Linear.comp_smul]
  change _ = c • (toSheafify (Opens.grothendieckTopology X) P ≫
    sheafifyLift (Opens.grothendieckTopology X)
      (constantToLocallyConstant ℝ X) (locallyConstantModuleSheaf ℝ X).property)
  rw [toSheafify_sheafifyLift]
  exact hc

/-- On a preconnected space, every endomorphism of the real constant sheaf
is a scalar. -/
theorem realConstant_end_scalar (X : TopCat.{0}) [PreconnectedSpace X]
    (f : realConstant X ⟶ realConstant X) :
    ∃ c : ℝ, f = c • 𝟙 (realConstant X) := by
  obtain ⟨c, hc⟩ := realConstant_toLocallyConstant_scalar X
    (f ≫ (constantSheafLocallyConstantIso ℝ X).hom)
  refine ⟨c, ?_⟩
  apply (cancel_mono (constantSheafLocallyConstantIso ℝ X).hom).mp
  simpa using hc

/-- The degree-zero real constant complex has only scalar endomorphisms. -/
theorem realConstantComplex_end_scalar (X : TopCat.{0}) [PreconnectedSpace X]
    (f : realConstantComplex X ⟶ realConstantComplex X) :
    ∃ c : ℝ, f = c • 𝟙 (realConstantComplex X) := by
  obtain ⟨a, ha⟩ := (DerivedCategory.singleFunctor (RealSheaf X) 0).map_surjective f.hom
  obtain ⟨c, hc⟩ := realConstant_end_scalar X a
  refine ⟨c, ?_⟩
  apply (DerivedCategory.Plus.ι (C := RealSheaf X)).map_injective
  change f.hom = c • 𝟙 ((DerivedCategory.singleFunctor (RealSheaf X) 0).obj (realConstant X))
  rw [← ha, hc, Functor.map_smul, CategoryTheory.Functor.map_id]

/-- On a nonempty space the real constant sheaf is nonzero. -/
theorem realConstant_id_ne_zero (X : TopCat.{0}) [Nonempty X] :
    (𝟙 (realConstant X) : realConstant X ⟶ realConstant X) ≠ 0 := by
  classical
  intro h
  let e : realConstant X ≅ locallyConstantModuleSheaf ℝ X :=
    constantSheafLocallyConstantIso ℝ X
  have hh : (𝟙 (locallyConstantModuleSheaf ℝ X) :
      locallyConstantModuleSheaf ℝ X ⟶ locallyConstantModuleSheaf ℝ X) = 0 := by
    have hh := congrArg (fun f => e.inv ≫ f ≫ e.hom) h
    change e.inv ≫ (𝟙 (realConstant X)) ≫ e.hom = e.inv ≫ 0 ≫ e.hom at hh
    simpa only [Category.id_comp, Iso.inv_hom_id, comp_zero, zero_comp] using hh
  let x : X := Classical.choice inferInstance
  have he := congrArg (fun f : locallyConstantModuleSheaf ℝ X ⟶
      locallyConstantModuleSheaf ℝ X =>
        (show LocallyConstant (⊤ : Opens X) ℝ from
          f.hom.app (op ⊤) (LocallyConstant.const _ (1 : ℝ))) ⟨x, trivial⟩) hh
  change (1 : ℝ) = 0 at he
  exact one_ne_zero he

/-- Placing the real constant sheaf in degree zero preserves nonzeroness. -/
theorem realConstantComplex_id_ne_zero (X : TopCat.{0}) [Nonempty X] :
    (𝟙 (realConstantComplex X) : realConstantComplex X ⟶ realConstantComplex X) ≠ 0 := by
  intro h
  apply realConstant_id_ne_zero X
  apply (DerivedCategory.singleFunctor (RealSheaf X) 0).map_injective
  have hh := congrArg (fun f : realConstantComplex X ⟶ realConstantComplex X => f.hom) h
  change (𝟙 ((DerivedCategory.singleFunctor (RealSheaf X) 0).obj (realConstant X)) :
    (DerivedCategory.singleFunctor (RealSheaf X) 0).obj (realConstant X) ⟶ _) = 0 at hh
  simpa only [CategoryTheory.Functor.map_id, Functor.map_zero] using hh

/-- Scalar rigidity transfers to any local object identified with the actual
real constant complex. -/
theorem localConstant_end_scalar {X : TestSpace} [PreconnectedSpace X.top]
    (L : LocalCategoryData X) (A : LocalCategory L)
    (e : (localInclusion L).obj A ≅ realConstantComplex X.top) (f : A ⟶ A) :
    ∃ c : ℝ, f = c • 𝟙 A := by
  change A.obj ≅ realConstantComplex X.top at e
  obtain ⟨c, hc⟩ := realConstantComplex_end_scalar X.top (e.inv ≫ f.hom ≫ e.hom)
  refine ⟨c, ?_⟩
  apply (localInclusion L).map_injective
  change f.hom = c • 𝟙 A.obj
  have hh := congrArg (fun a => e.hom ≫ a ≫ e.inv) hc
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id, Linear.comp_smul, Linear.smul_comp, Category.id_comp] using hh

/-- A local constant line on a nonempty space is nonzero. -/
theorem localConstant_id_ne_zero {X : TestSpace} [Nonempty X.top]
    (L : LocalCategoryData X) (A : LocalCategory L)
    (e : (localInclusion L).obj A ≅ realConstantComplex X.top) :
    (𝟙 A : A ⟶ A) ≠ 0 := by
  intro h
  apply realConstantComplex_id_ne_zero X.top
  have hh := congrArg (fun a : A ⟶ A => e.inv ≫ a.hom ≫ e.hom) h
  simpa using hh

/-- The scalar of a local constant-line endomorphism is unique. -/
theorem localConstant_end_scalar_unique {X : TestSpace} [ConnectedSpace X.top]
    (L : LocalCategoryData X) (A : LocalCategory L)
    (e : (localInclusion L).obj A ≅ realConstantComplex X.top) (f : A ⟶ A) :
    ∃! c : ℝ, f = c • 𝟙 A := by
  obtain ⟨c, hc⟩ := localConstant_end_scalar L A e f
  refine ⟨c, hc, ?_⟩
  intro d hd
  exact smul_left_injective ℝ (localConstant_id_ne_zero L A e) (hd.symm.trans hc)

/-- An automorphism of a connected nonempty local constant line has a
nonzero scalar. -/
theorem localConstant_iso_scalar {X : TestSpace} [ConnectedSpace X.top]
    (L : LocalCategoryData X) (A : LocalCategory L)
    (e : (localInclusion L).obj A ≅ realConstantComplex X.top) (f : A ≅ A) :
    ∃ c : ℝ, c ≠ 0 ∧ f.hom = c • 𝟙 A := by
  obtain ⟨c, hc⟩ := localConstant_end_scalar L A e f.hom
  refine ⟨c, ?_, hc⟩
  intro hz
  have hf : f.hom = 0 := by simpa [hz] using hc
  apply localConstant_id_ne_zero L A e
  have hh := f.hom_inv_id
  rw [hf, zero_comp] at hh
  exact hh.symm

/-- Isomorphisms from a local constant line differ by a nonzero real scalar. -/
theorem localConstant_iso_eq_smul {X : TestSpace} [ConnectedSpace X.top]
    (L : LocalCategoryData X) (A B : LocalCategory L)
    (e : (localInclusion L).obj A ≅ realConstantComplex X.top) (p q : A ≅ B) :
    ∃ c : ℝ, c ≠ 0 ∧ p.hom = c • q.hom := by
  obtain ⟨c, hc, h⟩ := localConstant_iso_scalar L A e (p ≪≫ q.symm)
  refine ⟨c, hc, ?_⟩
  have hh := congrArg (fun f => f ≫ q.hom) h
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Linear.smul_comp, Category.id_comp] using hh

end
end Submission.Obl.hs304_local_orientation_underlying_normalization
