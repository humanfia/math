import Submission.Obl.hs304_local_point_ball_models.InjectiveHom
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

variable {C : Type*} [Category* C] [Abelian C]

/-- A morphism from a projective into cohomology lifts to an actual cochain map. -/
theorem projective_to_homology_lifts (K : CochainComplex C ℤ) (q : ℤ)
    (P : C) [Projective P] (a : P ⟶ K.homology q) :
    ∃ f : (CochainComplex.singleFunctor C q).obj P ⟶ K,
      (singleObjHomologySelfIso (ComplexShape.up ℤ) q P).inv ≫ homologyMap f q = a := by
  let b : P ⟶ K.cycles q := Projective.factorThru a (K.homologyπ q)
  let f : (CochainComplex.singleFunctor C q).obj P ⟶ K :=
    mkHomFromSingle (b ≫ K.iCycles q) (by intros; simp)
  have hc : cyclesMap f q = (singleObjCyclesSelfIso (ComplexShape.up ℤ) q P).hom ≫ b := by
    apply (cancel_mono (K.iCycles q)).mp
    rw [cyclesMap_i]
    dsimp only [f]
    rw [mkHomFromSingle_f, ← Category.assoc, ← singleObjCyclesSelfIso_hom]
    simp only [Category.assoc]
  refine ⟨f, ?_⟩
  apply (cancel_epi (singleObjHomologySelfIso (ComplexShape.up ℤ) q P).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  apply (cancel_epi (((CochainComplex.singleFunctor C q).obj P).homologyπ q)).mp
  rw [homologyπ_naturality, homologyπ_singleObjHomologySelfIso_hom_assoc, hc,
    Category.assoc]
  exact congrArg (fun t => (singleObjCyclesSelfIso (ComplexShape.up ℤ) q P).hom ≫ t)
    (Projective.factorThru_comp a (K.homologyπ q))

/-- A cochain map from a projective single is null homotopic when its cohomology map is zero. -/
def nullhomotopy_from_projective_single_of_homologyMap_zero
    (K : CochainComplex C ℤ) (q : ℤ) (P : C) [Projective P]
    (f : (CochainComplex.singleFunctor C q).obj P ⟶ K)
    (hf : homologyMap f q = 0) : Homotopy f 0 := by
  let S := ShortComplex.mk (K.d (q - 1) q) (K.pOpcycles q) (K.d_pOpcycles (q - 1) q)
  have hS : S.Exact := S.exact_of_g_is_cokernel (K.opcyclesIsCokernel (q - 1) q (by simp))
  let a : P ⟶ K.X q := (singleObjXSelf (ComplexShape.up ℤ) q P).inv ≫ f.f q
  have ha : a ≫ S.g = 0 := by
    change ((singleObjXSelf (ComplexShape.up ℤ) q P).inv ≫ f.f q) ≫ K.pOpcycles q = 0
    rw [Category.assoc, ← p_opcyclesMap, ← Category.assoc,
      ← singleObjOpcyclesSelfIso_hom, ← singleObjHomologySelfIso_inv_homologyι,
      Category.assoc, ← homologyι_naturality, hf]
    simp
  let b := hS.liftFromProjective a ha
  have hb : b ≫ K.d (q - 1) q = a := hS.liftFromProjective_comp a ha
  let h : ∀ i t : ℤ, (ComplexShape.up ℤ).Rel t i →
      (((CochainComplex.singleFunctor C q).obj P).X i ⟶ K.X t) := fun i t ht =>
    if he : i = q then
      eqToHom (congrArg ((CochainComplex.singleFunctor C q).obj P).X he) ≫
        (singleObjXSelf (ComplexShape.up ℤ) q P).hom ≫ b ≫
        eqToHom (congrArg K.X (show q - 1 = t by
          have hti : t + 1 = i := by simpa using ht
          omega))
    else 0
  have he : Homotopy.nullHomotopicMap' h = f := by
    apply from_single_hom_ext
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (q - 1) q by simp)
      (show (ComplexShape.up ℤ).Rel q (q + 1) by simp)]
    simp only [single_obj_d, zero_comp, zero_add]
    simp only [h, dite_eq_left rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [Category.assoc, hb]
    simp [a]
  exact he ▸ Homotopy.nullHomotopy' h

variable [HasDerivedCategory C]

/-- A derived map from a projective single acts on the corresponding cohomology object. -/
def derivedProjectiveHomMap (A : DerivedCategory C) (q : ℤ) (P : C) :
    ((DerivedCategory.singleFunctor C q).obj P ⟶ A) →+
      (P ⟶ (DerivedCategory.homologyFunctor C q).obj A) where
  toFun f := (injectiveSingleCohomologyIso q P).inv ≫
    (DerivedCategory.homologyFunctor C q).map f
  map_zero' := by simp
  map_add' f g := by simp [Preadditive.comp_add]

theorem derivedProjectiveHomMap_zero (A : DerivedCategory C) (q : ℤ) (P : C)
    [Projective P] (a : (DerivedCategory.singleFunctor C q).obj P ⟶ A)
    (ha : derivedProjectiveHomMap A q P a = 0) : a = 0 := by
  have hHa : (DerivedCategory.homologyFunctor C q).map a = 0 := by
    apply (cancel_epi (injectiveSingleCohomologyIso q P).inv).mp
    simpa only [derivedProjectiveHomMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      comp_zero] using ha
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) A
  obtain ⟨K', g, s, hs, hg⟩ := DerivedCategory.left_fac (a ≫ e.inv)
  have hQg : (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map g) = 0 := by
    have h : DerivedCategory.Q.map g = a ≫ e.inv ≫ DerivedCategory.Q.map s := by
      rw [← Category.assoc, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [h, Functor.map_comp, Functor.map_comp, hHa, zero_comp]
  have hmap : homologyMap g q = 0 := by
    apply (cancel_epi ((DerivedCategory.homologyFunctorFactors C q).hom.app
      ((CochainComplex.singleFunctor C q).obj P))).mp
    simpa only [Functor.comp_map, homologyFunctor_map, hQg, zero_comp, comp_zero] using
      ((DerivedCategory.homologyFunctorFactors C q).hom.naturality g).symm
  have hQ : DerivedCategory.Q.map g = 0 := by
    simpa only [Functor.map_zero] using DerivedCategory.Q_map_eq_of_homotopy C
      (nullhomotopy_from_projective_single_of_homologyMap_zero K' q P g hmap)
  apply (cancel_mono e.inv).mp
  simp only [hg, hQ, zero_comp]

theorem derivedProjectiveHomMap_injective (A : DerivedCategory C) (q : ℤ) (P : C)
    [Projective P] : Function.Injective (derivedProjectiveHomMap A q P) := by
  intro f g h
  apply sub_eq_zero.mp
  apply derivedProjectiveHomMap_zero A q P
  rw [map_sub, h, sub_self]

theorem derivedProjectiveHomMap_surjective (A : DerivedCategory C) (q : ℤ) (P : C)
    [Projective P] : Function.Surjective (derivedProjectiveHomMap A q P) := by
  intro a
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) A
  let b : P ⟶ K.homology q := a ≫ (DerivedCategory.homologyFunctor C q).map e.inv ≫
    (DerivedCategory.homologyFunctorFactors C q).hom.app K
  obtain ⟨f, hf⟩ := projective_to_homology_lifts K q P b
  have hmain : (injectiveSingleCohomologyIso q P).inv ≫
      (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map f) =
        b ≫ (DerivedCategory.homologyFunctorFactors C q).inv.app K := by
    dsimp only [injectiveSingleCohomologyIso, Iso.trans_inv]
    rw [Category.assoc]
    have hn := (DerivedCategory.homologyFunctorFactors C q).inv.naturality f
    dsimp only [Functor.comp_map, homologyFunctor_map] at hn
    erw [← hn]
    rw [← Category.assoc]
    erw [hf]
  refine ⟨DerivedCategory.Q.map f ≫ e.hom, ?_⟩
  change (injectiveSingleCohomologyIso q P).inv ≫
    (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map f ≫ e.hom) = a
  rw [Functor.map_comp, ← Category.assoc, hmain]
  dsimp only [b]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  change a ≫ (DerivedCategory.homologyFunctor C q).map e.inv ≫
    (DerivedCategory.homologyFunctor C q).map e.hom = a
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Maps from a projective in degree `q` are exactly maps to the `q`th cohomology. -/
def derivedProjectiveHomEquiv (A : DerivedCategory C) (q : ℤ) (P : C) [Projective P] :
    ((DerivedCategory.singleFunctor C q).obj P ⟶ A) ≃+
      (P ⟶ (DerivedCategory.homologyFunctor C q).obj A) :=
  AddEquiv.ofBijective (derivedProjectiveHomMap A q P)
    ⟨derivedProjectiveHomMap_injective A q P, derivedProjectiveHomMap_surjective A q P⟩

section Linear

variable (R : Type*) [Ring R] [CategoryTheory.Linear R C]

/-- The projective Hom/cohomology identification preserves coefficient scalars. -/
def derivedProjectiveHomLinearEquiv (A : DerivedCategory C) (q : ℤ) (P : C)
    [Projective P] :
    ((DerivedCategory.singleFunctor C q).obj P ⟶ A) ≃ₗ[R]
      (P ⟶ (DerivedCategory.homologyFunctor C q).obj A) where
  toAddEquiv := derivedProjectiveHomEquiv A q P
  map_smul' r f := by
    letI := injectiveHomDerivedCohomologyLinear (C := C) R q
    change _ ≫ (DerivedCategory.homologyFunctor C q).map (r • f) = _
    rw [Functor.map_smul, Linear.comp_smul]
    rfl

/-- The same projective identification in the actual bounded-below derived category. -/
def plusProjectiveHomLinearEquiv (A : DerivedCategory.Plus C) (q : ℤ) (P : C)
    [Projective P] :
    ((DerivedCategory.Plus.singleFunctor C q).obj P ⟶ A) ≃ₗ[R]
      (P ⟶ (DerivedCategory.Plus.homologyFunctor C q).obj A) := by
  let u := (DerivedCategory.Plus.singleFunctorιIso C q).app P
  let f : ((DerivedCategory.Plus.singleFunctor C q).obj P ⟶ A) →ₗ[R]
      ((DerivedCategory.singleFunctor C q).obj P ⟶ DerivedCategory.Plus.ι.obj A) :=
    { toFun a := u.inv ≫ DerivedCategory.Plus.ι.map a
      map_add' a b := by
        change u.inv ≫ (a.hom + b.hom) = u.inv ≫ a.hom + u.inv ≫ b.hom
        simp only [Preadditive.comp_add]
      map_smul' r a := by
        change u.inv ≫ (r • a.hom) = r • (u.inv ≫ a.hom)
        simp only [Linear.comp_smul] }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply DerivedCategory.Plus.ι.map_injective
      apply (cancel_epi u.inv).mp
      exact h
    · intro a
      refine ⟨DerivedCategory.Plus.ι.preimage (u.hom ≫ a), ?_⟩
      change u.inv ≫ DerivedCategory.Plus.ι.map (DerivedCategory.Plus.ι.preimage
        (u.hom ≫ a)) = a
      rw [Functor.map_preimage]
      simp
  exact (LinearEquiv.ofBijective f hf).trans
    (derivedProjectiveHomLinearEquiv R (DerivedCategory.Plus.ι.obj A) q P)

end Linear

end

end Submission.Obl.hs304_local_point_ball_models
