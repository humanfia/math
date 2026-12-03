-- Adapted from: here:o181, session x0659, commit e2ea532.
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_dual_stalk_costalk_zero

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

variable {C : Type*} [Category* C] [Abelian C]

/-- A map on one cohomology object into an injective extends to a cochain map. -/
theorem homology_to_injective_lifts (K : CochainComplex C ℤ) (q : ℤ)
    (I : C) [Injective I] (a : K.homology q ⟶ I) :
    ∃ f : K ⟶ (CochainComplex.singleFunctor C q).obj I,
      homologyMap f q ≫ (singleObjHomologySelfIso (ComplexShape.up ℤ) q I).hom = a := by
  let b : K.opcycles q ⟶ I := Injective.factorThru a (K.homologyι q)
  let f : K ⟶ (CochainComplex.singleFunctor C q).obj I :=
    mkHomToSingle (K.pOpcycles q ≫ b) (by intros; simp)
  refine ⟨f, ?_⟩
  apply (cancel_epi (K.homologyπ q)).mp
  rw [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom]
  rw [singleObjCyclesSelfIso_hom, ← Category.assoc, cyclesMap_i, Category.assoc]
  dsimp only [f]
  rw [mkHomToSingle_f]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← homology_π_ι_assoc]
  exact congrArg (fun t => K.homologyπ q ≫ t)
    (Injective.comp_factorThru a (K.homologyι q))

/-- A cochain map to an injective single is null homotopic if its cohomology map is zero. -/
def nullhomotopy_to_injective_single_of_homologyMap_zero
    (K : CochainComplex C ℤ) (q : ℤ) (I : C) [Injective I]
    (g : K ⟶ (CochainComplex.singleFunctor C q).obj I)
    (hg : homologyMap g q = 0) : Homotopy g 0 := by
  let S := ShortComplex.mk (K.iCycles q) (K.d q (q + 1)) (K.iCycles_d q (q + 1))
  have hS : S.Exact := S.exact_of_f_is_kernel (K.cyclesIsKernel q (q + 1) (by simp))
  let a := g.f q ≫ (singleObjXSelf (ComplexShape.up ℤ) q I).hom
  have ha : S.f ≫ a = 0 := by
    change K.iCycles q ≫ (g.f q ≫ _) = 0
    rw [← Category.assoc, ← cyclesMap_i, Category.assoc,
      ← singleObjCyclesSelfIso_hom, ← homologyπ_singleObjHomologySelfIso_hom,
      ← Category.assoc, ← homologyπ_naturality, hg]
    simp
  let b := hS.descToInjective a ha
  have hb : K.d q (q + 1) ≫ b = a := hS.comp_descToInjective a ha
  let h : ∀ i t : ℤ, (ComplexShape.up ℤ).Rel t i →
      (K.X i ⟶ ((CochainComplex.singleFunctor C q).obj I).X t) := fun i t ht =>
    if he : t = q then
      eqToHom (congrArg K.X (show i = q + 1 by simpa [he] using ht.symm)) ≫ b ≫
        (singleObjXSelf (ComplexShape.up ℤ) q I).inv ≫
        eqToHom (congrArg ((CochainComplex.singleFunctor C q).obj I).X he.symm)
    else 0
  have he : Homotopy.nullHomotopicMap' h = g := by
    apply to_single_hom_ext
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (q - 1) q by simp)
      (show (ComplexShape.up ℤ).Rel q (q + 1) by simp)]
    simp only [single_obj_d, comp_zero, add_zero]
    simp only [h, dite_eq_left rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, hb]
    simp [a]
  exact he ▸ Homotopy.nullHomotopy' h

/-- Exactness in one degree makes every map to an injective in that degree null homotopic. -/
def exactAt_nullhomotopy_to_injective_single (K : CochainComplex C ℤ) (q : ℤ)
    (I : C) [Injective I] (hK : K.ExactAt q)
    (g : K ⟶ (CochainComplex.singleFunctor C q).obj I) : Homotopy g 0 :=
  nullhomotopy_to_injective_single_of_homologyMap_zero K q I g
    (hK.isZero_homology.eq_of_src _ _)

/-- An injective object in one degree receives no derived maps when that cohomology vanishes. -/
theorem derived_to_single_zero_of_homology_hom_zero [HasDerivedCategory C]
    (A : DerivedCategory C) (q : ℤ) (I : C) [Injective I]
    (hA : ∀ a : (DerivedCategory.homologyFunctor C q).obj A ⟶ I, a = 0)
    (a : A ⟶ (DerivedCategory.singleFunctor C q).obj I) : a = 0 := by
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) A
  obtain ⟨K', s, hs, g, hg⟩ := DerivedCategory.right_fac (e.hom ≫ a)
  let v : K'.homology q ≅
      (DerivedCategory.homologyFunctor C q).obj A :=
    ((DerivedCategory.homologyFunctorFactors C q).app K').symm ≪≫
      (DerivedCategory.homologyFunctor C q).mapIso (asIso (DerivedCategory.Q.map s) ≪≫ e)
  have hmap : homologyMap g q = 0 := by
    apply (cancel_mono (singleObjHomologySelfIso (ComplexShape.up ℤ) q I).hom).mp
    apply (cancel_epi v.inv).mp
    simpa only [Category.assoc, comp_zero, zero_comp] using
      hA (v.inv ≫ homologyMap g q ≫ (singleObjHomologySelfIso (ComplexShape.up ℤ) q I).hom)
  have hQg : DerivedCategory.Q.map g = 0 := by
    simpa only [Functor.map_zero] using DerivedCategory.Q_map_eq_of_homotopy C
      (nullhomotopy_to_injective_single_of_homologyMap_zero K' q I g hmap)
  apply (cancel_epi e.hom).mp
  simp only [hg, hQg, comp_zero]

theorem derived_to_single_zero_of_homology_zero [HasDerivedCategory C]
    (A : DerivedCategory C) (q : ℤ) (I : C) [Injective I]
    (hA : IsZero ((DerivedCategory.homologyFunctor C q).obj A))
    (a : A ⟶ (DerivedCategory.singleFunctor C q).obj I) : a = 0 :=
  derived_to_single_zero_of_homology_hom_zero A q I (fun a => hA.eq_of_src a 0) a

/-- Vanishing derived maps to an injective single object detect maps on cohomology. -/
theorem derived_homology_to_injective_zero [HasDerivedCategory C]
    (A : DerivedCategory C) (q : ℤ) (I : C) [Injective I]
    (h : Subsingleton (A ⟶ (DerivedCategory.singleFunctor C q).obj I))
    (a : (DerivedCategory.homologyFunctor C q).obj A ⟶ I) : a = 0 := by
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) A
  have hK : ∀ a : K.homology q ⟶ I, a = 0 := by
    intro a
    obtain ⟨f, hf⟩ := homology_to_injective_lifts K q I a
    have hQ : DerivedCategory.Q.map f = 0 := by
      apply (cancel_epi e.inv).mp
      simpa using h.elim (e.inv ≫ DerivedCategory.Q.map f) 0
    have hH : (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map f) = 0 := by
      rw [hQ, Functor.map_zero]
    have hn := (DerivedCategory.homologyFunctorFactors C q).hom.naturality f
    dsimp at hn
    have hmap : homologyMap f q = 0 := by
      apply (cancel_epi ((DerivedCategory.homologyFunctorFactors C q).hom.app K)).mp
      rw [comp_zero]
      simpa only [hH, zero_comp, comp_zero, homologyFunctor_map] using hn.symm
    simpa only [hmap, zero_comp] using hf.symm
  let v : K.homology q ≅ (DerivedCategory.homologyFunctor C q).obj A :=
    ((DerivedCategory.homologyFunctorFactors C q).app K).symm ≪≫
      (DerivedCategory.homologyFunctor C q).mapIso e
  apply (cancel_epi v.hom).mp
  simpa only [comp_zero] using hK (v.hom ≫ a)

/-- The same detection statement in the fixed bounded-below derived category. -/
theorem plus_homology_to_injective_zero [HasDerivedCategory C]
    (A : DerivedCategory.Plus C) (q : ℤ) (I : C) [Injective I]
    (h : Subsingleton (A ⟶ (DerivedCategory.Plus.singleFunctor C q).obj I))
    (a : (DerivedCategory.Plus.homologyFunctor C q).obj A ⟶ I) : a = 0 := by
  apply derived_homology_to_injective_zero (DerivedCategory.Plus.ι.obj A) q I
    (a := a)
  constructor
  intro f g
  let u := (DerivedCategory.Plus.singleFunctorιIso C q).app I
  have hh := h.elim (DerivedCategory.Plus.ι.preimage (f ≫ u.inv))
    (DerivedCategory.Plus.ι.preimage (g ≫ u.inv))
  apply (cancel_mono u.inv).mp
  simpa only [Functor.map_preimage] using congrArg (fun t => DerivedCategory.Plus.ι.map t) hh

/-- Vanishing of one cohomology object gives vanishing of Hom to an injective single. -/
theorem plus_to_single_subsingleton_of_homology_zero [HasDerivedCategory C]
    (A : DerivedCategory.Plus C) (q : ℤ) (I : C) [Injective I]
    (hA : IsZero ((DerivedCategory.Plus.homologyFunctor C q).obj A)) :
    Subsingleton (A ⟶ (DerivedCategory.Plus.singleFunctor C q).obj I) := by
  have hz : ∀ f : A ⟶ (DerivedCategory.Plus.singleFunctor C q).obj I, f = 0 := by
    intro f
    let u := (DerivedCategory.Plus.singleFunctorιIso C q).app I
    have h := derived_to_single_zero_of_homology_zero
      (DerivedCategory.Plus.ι.obj A) q I hA (DerivedCategory.Plus.ι.map f ≫ u.hom)
    apply DerivedCategory.Plus.ι.map_injective
    apply (cancel_mono u.hom).mp
    simpa only [Functor.map_zero, zero_comp] using h
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

/-- Hom into an injective single is zero exactly when all maps from that cohomology are zero. -/
theorem plus_hom_subsingleton_iff_cohomology_hom_zero [HasDerivedCategory C]
    (A : DerivedCategory.Plus C) (q : ℤ) (I : C) [Injective I] :
    Subsingleton (A ⟶ (DerivedCategory.Plus.singleFunctor C q).obj I) ↔
      ∀ a : (DerivedCategory.Plus.homologyFunctor C q).obj A ⟶ I, a = 0 := by
  constructor
  · exact plus_homology_to_injective_zero A q I
  · intro hA
    have hz : ∀ f : A ⟶ (DerivedCategory.Plus.singleFunctor C q).obj I, f = 0 := by
      intro f
      let u := (DerivedCategory.Plus.singleFunctorιIso C q).app I
      have h := derived_to_single_zero_of_homology_hom_zero
        (DerivedCategory.Plus.ι.obj A) q I hA (DerivedCategory.Plus.ι.map f ≫ u.hom)
      apply DerivedCategory.Plus.ι.map_injective
      apply (cancel_mono u.hom).mp
      simpa only [Functor.map_zero, zero_comp] using h
    exact ⟨fun f g => (hz f).trans (hz g).symm⟩

/-- A single injective cogenerator detects each actual derived cohomology object. -/
theorem plus_cohomology_zero_iff_hom_subsingleton [HasDerivedCategory C]
    (I : C) [Injective I]
    (hI : ∀ V : C, (∀ a : V ⟶ I, a = 0) → IsZero V)
    (A : DerivedCategory.Plus C) (q : ℤ) :
    IsZero ((DerivedCategory.Plus.homologyFunctor C q).obj A) ↔
      Subsingleton (A ⟶ (DerivedCategory.Plus.singleFunctor C q).obj I) := by
  constructor
  · exact plus_to_single_subsingleton_of_homology_zero A q I
  · intro h
    exact hI _ (plus_homology_to_injective_zero A q I h)

end

end Submission.Obl.hs304_local_dual_stalk_costalk_zero
