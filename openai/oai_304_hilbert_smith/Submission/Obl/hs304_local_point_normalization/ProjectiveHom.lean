import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-! Morphisms from a projective single compute actual derived cohomology.
The cochain constructions are the projective counterparts of the injective
constructions in accepted o203, `InjectiveDetection.lean` (session x0659). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

variable {C : Type*} [Category* C] [Abelian C]

/-- A map from a projective to cohomology lifts to an actual cochain map. -/
theorem projective_to_homology_lifts (P : C) [Projective P]
    (K : CochainComplex C ℤ) (q : ℤ) (a : P ⟶ K.homology q) :
    ∃ f : (CochainComplex.singleFunctor C q).obj P ⟶ K,
      (singleObjHomologySelfIso (ComplexShape.up ℤ) q P).inv ≫ homologyMap f q = a := by
  let b : P ⟶ K.cycles q := Projective.factorThru a (K.homologyπ q)
  let f : (CochainComplex.singleFunctor C q).obj P ⟶ K :=
    mkHomFromSingle (b ≫ K.iCycles q) (by intros; simp)
  refine ⟨f, ?_⟩
  apply (cancel_mono (K.homologyι q)).mp
  rw [Category.assoc, homologyι_naturality,
    singleObjHomologySelfIso_inv_homologyι_assoc]
  rw [singleObjOpcyclesSelfIso_hom, Category.assoc, p_opcyclesMap]
  dsimp only [f]
  rw [mkHomFromSingle_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← homology_π_ι, ← Category.assoc]
  exact congrArg (fun t => t ≫ K.homologyι q) (Projective.factorThru_comp a (K.homologyπ q))

/-- A map from a projective single with zero cohomology map is null homotopic. -/
def nullhomotopy_from_projective_single_of_homologyMap_zero
    (P : C) [Projective P] (K : CochainComplex C ℤ) (q : ℤ)
    (g : (CochainComplex.singleFunctor C q).obj P ⟶ K)
    (hg : homologyMap g q = 0) : Homotopy g 0 := by
  let S := ShortComplex.mk (K.d (q - 1) q) (K.pOpcycles q) (K.d_pOpcycles (q - 1) q)
  have hS : S.Exact := S.exact_of_g_is_cokernel (K.opcyclesIsCokernel (q - 1) q (by simp))
  let a := (singleObjXSelf (ComplexShape.up ℤ) q P).inv ≫ g.f q
  have ha : a ≫ S.g = 0 := by
    change ((singleObjXSelf (ComplexShape.up ℤ) q P).inv ≫ g.f q) ≫ K.pOpcycles q = 0
    rw [Category.assoc]
    rw [← p_opcyclesMap, ← Category.assoc, ← singleObjOpcyclesSelfIso_hom,
      ← singleObjHomologySelfIso_inv_homologyι, Category.assoc,
      ← homologyι_naturality, hg]
    simp
  let b := hS.liftFromProjective a ha
  have hb : b ≫ K.d (q - 1) q = a := hS.liftFromProjective_comp a ha
  let h : ∀ i t : ℤ, (ComplexShape.up ℤ).Rel t i →
      (((CochainComplex.singleFunctor C q).obj P).X i ⟶ K.X t) := fun i t ht =>
    if he : i = q then
      eqToHom (congrArg ((CochainComplex.singleFunctor C q).obj P).X he) ≫
        (singleObjXSelf (ComplexShape.up ℤ) q P).hom ≫ b ≫
        eqToHom (congrArg K.X (show q - 1 = t by
          have ht' : t + 1 = q := by simpa [he] using ht
          omega))
    else 0
  have he : Homotopy.nullHomotopicMap' h = g := by
    apply from_single_hom_ext
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (q - 1) q by simp)
      (show (ComplexShape.up ℤ).Rel q (q + 1) by simp)]
    simp only [single_obj_d, zero_comp, zero_add]
    simp only [h, dite_eq_left rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [Category.assoc, hb]
    simp [a]
  exact he ▸ Homotopy.nullHomotopy' h

variable [HasDerivedCategory C]

local instance projectiveShortComplexLinear (R : Type*) [Ring R] [Linear R C] (q : ℤ) :
    (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) q).Linear R where
  map_smul f r := by ext <;> rfl

local instance projectiveComplexHomologyLinear (R : Type*) [Ring R] [Linear R C] (q : ℤ) :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) q).Linear R := by
  change (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) q ⋙
    ShortComplex.homologyFunctor C).Linear R
  infer_instance

/-- The cohomology functor on the derived category is linear. -/
local instance projectiveHomHomologyLinear (R : Type*) [Ring R] [Linear R C] (q : ℤ) :
    (DerivedCategory.homologyFunctor C q).Linear R := by
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) q)
      (DerivedCategory.homologyFunctor C q) :=
    ⟨DerivedCategory.homologyFunctorFactors C q⟩
  exact (Localization.functor_linear_iff DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) R
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) q)
    (DerivedCategory.homologyFunctor C q)).mp inferInstance

/-- The canonical cohomology map on morphisms from a projective single. -/
def projectiveHomologyMap (R : Type*) [Ring R] [Linear R C]
    (P : C) (A : DerivedCategory C) (q : ℤ) :
    ((DerivedCategory.singleFunctor C q).obj P ⟶ A) →ₗ[R]
      (P ⟶ (DerivedCategory.homologyFunctor C q).obj A) where
  toFun f := (DerivedCategory.singleFunctorCompHomologyFunctorIso C q).inv.app P ≫
    (DerivedCategory.homologyFunctor C q).map f
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Cohomology is faithful on maps from a projective single. -/
theorem projectiveHomologyMap_injective (R : Type*) [Ring R] [Linear R C]
    (P : C) [Projective P] (A : DerivedCategory C) (q : ℤ) :
    Function.Injective (projectiveHomologyMap R P A q) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  -- Reduce to a zero morphism, then to a cochain representative using a left fraction.
  intro f hf
  have hfH : (DerivedCategory.homologyFunctor C q).map f = 0 := by
    apply (cancel_epi ((DerivedCategory.singleFunctorCompHomologyFunctorIso C q).inv.app P)).mp
    change _ ≫ _ = 0 at hf
    simpa only [comp_zero] using hf
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) A
  obtain ⟨K', g, s, hs, hg⟩ := DerivedCategory.left_fac (f ≫ e.inv)
  have hQgH : (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map g) = 0 := by
    have heq : DerivedCategory.Q.map g = f ≫ e.inv ≫ DerivedCategory.Q.map s := by
      rw [← Category.assoc, hg]
      simp
    simp only [heq, Functor.map_comp, hfH, zero_comp]
  have hmap : homologyMap g q = 0 := by
    apply (cancel_epi ((DerivedCategory.homologyFunctorFactors C q).hom.app _)).mp
    simpa only [Functor.comp_map, hQgH, zero_comp, homologyFunctor_map, comp_zero] using
      ((DerivedCategory.homologyFunctorFactors C q).hom.naturality g).symm
  have hQg : DerivedCategory.Q.map g = 0 := by
    simpa only [Functor.map_zero] using DerivedCategory.Q_map_eq_of_homotopy C
      (nullhomotopy_from_projective_single_of_homologyMap_zero P K' q g hmap)
  apply (cancel_mono e.inv).mp
  simp only [hg, hQg, zero_comp]

/-- Every morphism from a projective to derived cohomology comes from a derived map. -/
theorem projectiveHomologyMap_surjective (R : Type*) [Ring R] [Linear R C]
    (P : C) [Projective P] (A : DerivedCategory C) (q : ℤ) :
    Function.Surjective (projectiveHomologyMap R P A q) := by
  intro a
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) A
  let v : K.homology q ≅ (DerivedCategory.homologyFunctor C q).obj A :=
    ((DerivedCategory.homologyFunctorFactors C q).app K).symm ≪≫
      (DerivedCategory.homologyFunctor C q).mapIso e
  obtain ⟨f, hf⟩ := projective_to_homology_lifts P K q (a ≫ v.inv)
  refine ⟨DerivedCategory.Q.map f ≫ e.hom, ?_⟩
  have hc : (DerivedCategory.singleFunctorCompHomologyFunctorIso C q).inv.app P =
      (singleObjHomologySelfIso (ComplexShape.up ℤ) q P).inv ≫
        (DerivedCategory.homologyFunctorFactors C q).inv.app
          ((CochainComplex.singleFunctor C q).obj P) := by
    simp [DerivedCategory.singleFunctorCompHomologyFunctorIso,
      DerivedCategory.singleFunctorsPostcompQIso]
  change (DerivedCategory.singleFunctorCompHomologyFunctorIso C q).inv.app P ≫
    (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map f ≫ e.hom) = a
  rw [hc, Functor.map_comp, Category.assoc]
  erw [← (DerivedCategory.homologyFunctorFactors C q).inv.naturality_assoc f]
  change (singleObjHomologySelfIso (ComplexShape.up ℤ) q P).inv ≫
    homologyMap f q ≫ v.hom = a
  rw [← Category.assoc, hf]
  simp

/-- Maps from a projective single are the actual maps to cohomology, linearly. -/
def projectiveHomologyLinearEquiv (R : Type*) [Ring R] [Linear R C]
    (P : C) [Projective P] (A : DerivedCategory C) (q : ℤ) :
    ((DerivedCategory.singleFunctor C q).obj P ⟶ A) ≃ₗ[R]
      (P ⟶ (DerivedCategory.homologyFunctor C q).obj A) :=
  LinearEquiv.ofBijective (projectiveHomologyMap R P A q)
    ⟨projectiveHomologyMap_injective R P A q, projectiveHomologyMap_surjective R P A q⟩

/-- The same computation in the fixed bounded-below derived category. -/
def plusProjectiveHomologyLinearEquiv (R : Type*) [Ring R] [Linear R C]
    (P : C) [Projective P] (A : DerivedCategory.Plus C) (q : ℤ) :
    ((DerivedCategory.Plus.singleFunctor C q).obj P ⟶ A) ≃ₗ[R]
      (P ⟶ (DerivedCategory.Plus.homologyFunctor C q).obj A) :=
  InducedCategory.homLinearEquiv.trans
    ((Linear.homCongr R ((DerivedCategory.Plus.singleFunctorιIso C q).app P)
      (Iso.refl _)).trans
        (projectiveHomologyLinearEquiv R P (DerivedCategory.Plus.ι.obj A) q))

end
end Submission.Obl.hs304_local_point_normalization
