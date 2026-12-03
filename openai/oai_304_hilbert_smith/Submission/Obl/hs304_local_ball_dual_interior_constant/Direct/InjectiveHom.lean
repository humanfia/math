-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/InjectiveHom.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.InjectiveDetection
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Cohomology of a single complex, with the comparison through the quotient explicit. -/
def injectiveSingleCohomologyIso (q : ℤ) (I : C) :
    (DerivedCategory.homologyFunctor C q).obj
      ((DerivedCategory.singleFunctor C q).obj I) ≅ I :=
  (DerivedCategory.homologyFunctorFactors C q).app
      ((CochainComplex.singleFunctor C q).obj I) ≪≫
    singleObjHomologySelfIso (ComplexShape.up ℤ) q I

/-- The map from a derived morphism into a single object to its cohomology map. -/
def derivedInjectiveHomMap (A : DerivedCategory C) (q : ℤ) (I : C) :
    (A ⟶ (DerivedCategory.singleFunctor C q).obj I) →+
      ((DerivedCategory.homologyFunctor C q).obj A ⟶ I) where
  toFun f := (DerivedCategory.homologyFunctor C q).map f ≫
    (injectiveSingleCohomologyIso q I).hom
  map_zero' := by simp
  map_add' f g := by simp [Preadditive.add_comp]

theorem derivedInjectiveHomMap_zero (A : DerivedCategory C) (q : ℤ) (I : C)
    [Injective I] (a : A ⟶ (DerivedCategory.singleFunctor C q).obj I)
    (ha : derivedInjectiveHomMap A q I a = 0) : a = 0 := by
  have hHa : (DerivedCategory.homologyFunctor C q).map a = 0 := by
    apply (cancel_mono (injectiveSingleCohomologyIso q I).hom).mp
    simpa only [derivedInjectiveHomMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      zero_comp] using ha
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) A
  obtain ⟨K', s, hs, g, hg⟩ := DerivedCategory.right_fac (e.hom ≫ a)
  have hQg : (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map g) = 0 := by
    have h : DerivedCategory.Q.map g = DerivedCategory.Q.map s ≫ e.hom ≫ a := by
      rw [hg, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    rw [h, Functor.map_comp, Functor.map_comp, hHa, comp_zero, comp_zero]
  have hmap : homologyMap g q = 0 := by
    apply (cancel_epi ((DerivedCategory.homologyFunctorFactors C q).hom.app K')).mp
    simpa only [Functor.comp_map, homologyFunctor_map, hQg, zero_comp, comp_zero] using
      ((DerivedCategory.homologyFunctorFactors C q).hom.naturality g).symm
  have hQ : DerivedCategory.Q.map g = 0 := by
    simpa only [Functor.map_zero] using DerivedCategory.Q_map_eq_of_homotopy C
      (nullhomotopy_to_injective_single_of_homologyMap_zero K' q I g hmap)
  apply (cancel_epi e.hom).mp
  simp only [hg, hQ, comp_zero]

theorem derivedInjectiveHomMap_injective (A : DerivedCategory C) (q : ℤ) (I : C)
    [Injective I] : Function.Injective (derivedInjectiveHomMap A q I) := by
  intro f g h
  apply sub_eq_zero.mp
  apply derivedInjectiveHomMap_zero A q I
  rw [map_sub, h, sub_self]

theorem derivedInjectiveHomMap_surjective (A : DerivedCategory C) (q : ℤ) (I : C)
    [Injective I] : Function.Surjective (derivedInjectiveHomMap A q I) := by
  intro a
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) A
  let b : K.homology q ⟶ I :=
    (DerivedCategory.homologyFunctorFactors C q).inv.app K ≫
      (DerivedCategory.homologyFunctor C q).map e.hom ≫ a
  obtain ⟨f, hf⟩ := homology_to_injective_lifts K q I b
  refine ⟨e.inv ≫ DerivedCategory.Q.map f, ?_⟩
  change (DerivedCategory.homologyFunctor C q).map (e.inv ≫ DerivedCategory.Q.map f) ≫
      (injectiveSingleCohomologyIso q I).hom = a
  dsimp only [injectiveSingleCohomologyIso, Iso.trans_hom]
  rw [Functor.map_comp, Category.assoc, ← Category.assoc
    ((DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map f))]
  have hn := (DerivedCategory.homologyFunctorFactors C q).hom.naturality f
  dsimp only [Functor.comp_map, homologyFunctor_map] at hn
  erw [hn]
  simp only [homologyFunctor_map, Category.assoc]
  erw [hf]
  dsimp only [b]
  simp only [← Category.assoc, Iso.hom_inv_id_app]
  change (((DerivedCategory.homologyFunctor C q).map e.inv ≫ 𝟙 _) ≫
      (DerivedCategory.homologyFunctor C q).map e.hom) ≫ a = a
  rw [Category.comp_id, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- Maps to an injective in degree `q` are exactly maps from the `q`th cohomology object. -/
def derivedInjectiveHomEquiv (A : DerivedCategory C) (q : ℤ) (I : C) [Injective I] :
    (A ⟶ (DerivedCategory.singleFunctor C q).obj I) ≃+
      ((DerivedCategory.homologyFunctor C q).obj A ⟶ I) :=
  AddEquiv.ofBijective (derivedInjectiveHomMap A q I)
    ⟨derivedInjectiveHomMap_injective A q I, derivedInjectiveHomMap_surjective A q I⟩

section Linear

variable (R : Type*) [Ring R] [CategoryTheory.Linear R C]

local instance injectiveHomShortComplexLinear (i : ℤ) :
    Functor.Linear R (shortComplexFunctor C (ComplexShape.up ℤ) i) where
  map_smul f r := by ext <;> rfl

local instance injectiveHomComplexCohomologyLinear (i : ℤ) :
    Functor.Linear R (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i) :=
  Functor.linear_of_iso R (homologyFunctorIso C (ComplexShape.up ℤ) i).symm

local instance injectiveHomDerivedCohomologyLinear (i : ℤ) :
    Functor.Linear R (DerivedCategory.homologyFunctor C i) := by
  letI : Localization.Lifting (DerivedCategory.Q (C := C))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i)
      (DerivedCategory.homologyFunctor C i) :=
    ⟨DerivedCategory.homologyFunctorFactors C i⟩
  exact (Localization.functor_linear_iff DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) R
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i)
    (DerivedCategory.homologyFunctor C i)).mp inferInstance

/-- The derived Hom/cohomology identification preserves all coefficient scalars. -/
def derivedInjectiveHomLinearEquiv (A : DerivedCategory C) (q : ℤ) (I : C) [Injective I] :
    (A ⟶ (DerivedCategory.singleFunctor C q).obj I) ≃ₗ[R]
      ((DerivedCategory.homologyFunctor C q).obj A ⟶ I) where
  toAddEquiv := derivedInjectiveHomEquiv A q I
  map_smul' r f := by
    change (DerivedCategory.homologyFunctor C q).map (r • f) ≫ _ = _
    rw [Functor.map_smul, Linear.smul_comp]
    rfl

/-- The same linear identification inside the actual bounded-below derived category. -/
def plusInjectiveHomLinearEquiv (A : DerivedCategory.Plus C) (q : ℤ) (I : C)
    [Injective I] :
    (A ⟶ (DerivedCategory.Plus.singleFunctor C q).obj I) ≃ₗ[R]
      ((DerivedCategory.Plus.homologyFunctor C q).obj A ⟶ I) := by
  let u := (DerivedCategory.Plus.singleFunctorιIso C q).app I
  let f : (A ⟶ (DerivedCategory.Plus.singleFunctor C q).obj I) →ₗ[R]
      (DerivedCategory.Plus.ι.obj A ⟶ (DerivedCategory.singleFunctor C q).obj I) :=
    { toFun a := DerivedCategory.Plus.ι.map a ≫ u.hom
      map_add' a b := by
        change (a.hom + b.hom) ≫ u.hom = a.hom ≫ u.hom + b.hom ≫ u.hom
        simp only [Preadditive.add_comp]
      map_smul' r a := by
        change (r • a.hom) ≫ u.hom = r • (a.hom ≫ u.hom)
        simp only [Linear.smul_comp] }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply DerivedCategory.Plus.ι.map_injective
      apply (cancel_mono u.hom).mp
      exact h
    · intro a
      refine ⟨DerivedCategory.Plus.ι.preimage (a ≫ u.inv), ?_⟩
      change DerivedCategory.Plus.ι.map (DerivedCategory.Plus.ι.preimage
        (a ≫ u.inv)) ≫ u.hom = a
      rw [Functor.map_preimage]
      simp
  exact (LinearEquiv.ofBijective f hf).trans
    (derivedInjectiveHomLinearEquiv R (DerivedCategory.Plus.ι.obj A) q I)

end Linear

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
