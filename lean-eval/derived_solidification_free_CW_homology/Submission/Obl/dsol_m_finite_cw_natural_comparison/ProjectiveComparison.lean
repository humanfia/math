import Mathlib
import ChallengeDeps

/-! Full faithfulness out of a K-projective object after an exact inclusion. -/

noncomputable section

open CategoryTheory

namespace Submission.Obl.dsol_m_finite_cw_natural_comparison

section Square

variable {A B C E : Type*} [Category* A] [Category* B] [Category* C] [Category* E]

/-- Transfer a hom-set calculation through a commuting square of functors. -/
theorem map_bijective_of_square
    (F : A ⥤ B) (G : A ⥤ C) (H : B ⥤ E) (J : C ⥤ E)
    (e : F ⋙ H ≅ G ⋙ J) (X Y : A)
    (hF : Function.Bijective (F.map : (X ⟶ Y) → _))
    (hG : Function.Bijective (G.map : (X ⟶ Y) → _))
    (hJ : Function.Bijective (J.map : (G.obj X ⟶ G.obj Y) → _)) :
    Function.Bijective (H.map : (F.obj X ⟶ F.obj Y) → _) := by
  apply (Function.Bijective.of_comp_iff _ hF).mp
  apply (Function.Bijective.of_comp_iff' (Iso.homCongr (e.app X) (e.app Y)).bijective _).mp
  change Function.Bijective
    (fun f : X ⟶ Y ↦ e.inv.app X ≫ H.map (F.map f) ≫ e.hom.app Y)
  have heq : (fun f : X ⟶ Y ↦ e.inv.app X ≫ H.map (F.map f) ≫ e.hom.app Y) =
      (fun f : X ⟶ Y ↦ J.map (G.map f)) := by
    funext f
    rw [show H.map (F.map f) ≫ e.hom.app Y =
      e.hom.app X ≫ J.map (G.map f) from e.hom.naturality f,
      Iso.inv_hom_id_app_assoc]
  rw [heq]
  exact hJ.comp hG

end Square

section Isomorphisms

variable {A B : Type*} [Category* A] [Category* B]

theorem map_bijective_of_iso (F : A ⥤ B) {X X' Y Y' : A}
    (e : X ≅ X') (e' : Y ≅ Y')
    (h : Function.Bijective (F.map : (X ⟶ Y) → _)) :
    Function.Bijective (F.map : (X' ⟶ Y') → _) := by
  constructor
  · intro f g hfg
    apply (cancel_epi e.hom).mp
    apply (cancel_mono e'.inv).mp
    apply h.injective
    simp only [F.map_comp, Category.assoc, hfg]
  · intro f
    obtain ⟨g, hg⟩ := h.surjective (F.map e.hom ≫ f ≫ F.map e'.inv)
    refine ⟨e.inv ≫ g ≫ e'.hom, ?_⟩
    simp only [F.map_comp, hg, ← F.map_comp_assoc, Iso.inv_hom_id,
      Category.id_comp, Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id,
      Category.comp_id]

/-- A pointwise version of the fully faithful right-adjoint criterion. -/
theorem isIso_counit_of_map_bijective
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) (X : B)
    (h : ∀ Y : B, Function.Bijective (R.map : (X ⟶ Y) → _)) :
    IsIso (adj.counit.app X) := by
  apply isIso_of_coyoneda_map_bijective
  intro Y
  apply (Function.Bijective.of_comp_iff' (adj.homEquiv (R.obj X) Y).bijective _).mp
  change Function.Bijective (fun f : X ⟶ Y ↦
    adj.unit.app (R.obj X) ≫ R.map (adj.counit.app X ≫ f))
  simpa only [R.map_comp, ← Category.assoc, adj.right_triangle_components,
    Functor.id_obj, Category.id_comp] using h Y

end Isomorphisms

section ExactInclusion

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  [Category* B] [Abelian B] [HasDerivedCategory B]
  (I : A ⥤ B) [I.Additive] [I.Full] [I.Faithful]
  [CategoryTheory.Limits.PreservesFiniteLimits I]
  [CategoryTheory.Limits.PreservesFiniteColimits I]

/-- A fully faithful exact functor stays fully faithful on morphisms out of
a complex which is K-projective both before and after applying it. -/
theorem mapDerivedCategory_bijective_of_isKProjective
    (K : CochainComplex A ℤ) [K.IsKProjective]
    [CochainComplex.IsKProjective ((I.mapHomologicalComplex (.up ℤ)).obj K)]
    (L : HomotopyCategory A (.up ℤ)) :
    Function.Bijective (I.mapDerivedCategory.map :
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (.up ℤ)).obj K) ⟶
        DerivedCategory.Qh.obj L) → _) := by
  apply map_bijective_of_square DerivedCategory.Qh (I.mapHomotopyCategory (.up ℤ))
    I.mapDerivedCategory DerivedCategory.Qh I.mapDerivedCategoryFactorsh
  · exact CochainComplex.IsKProjective.Qh_map_bijective K L
  · exact (Functor.FullyFaithful.ofFullyFaithful (I.mapHomotopyCategory (.up ℤ))).map_bijective _ _
  · exact CochainComplex.IsKProjective.Qh_map_bijective
      ((I.mapHomologicalComplex (.up ℤ)).obj K) _

theorem mapDerivedCategory_bijective_of_isKProjective'
    (K : CochainComplex A ℤ) [K.IsKProjective]
    [CochainComplex.IsKProjective ((I.mapHomologicalComplex (.up ℤ)).obj K)]
    (E : DerivedCategory A) :
    Function.Bijective (I.mapDerivedCategory.map : (DerivedCategory.Q.obj K ⟶ E) → _) := by
  let L := (DerivedCategory.Qh (C := A)).objPreimage E
  exact map_bijective_of_iso I.mapDerivedCategory
    ((DerivedCategory.quotientCompQhIso A).app K)
    (DerivedCategory.Qh.objObjPreimageIso E)
    (mapDerivedCategory_bijective_of_isKProjective I K L)

theorem counit_isIso_of_isKProjective
    (D : DerivedCategory B ⥤ DerivedCategory A) (adj : D ⊣ I.mapDerivedCategory)
    (K : CochainComplex A ℤ) [K.IsKProjective]
    [CochainComplex.IsKProjective ((I.mapHomologicalComplex (.up ℤ)).obj K)] :
    IsIso (adj.counit.app (DerivedCategory.Q.obj K)) :=
  isIso_counit_of_map_bijective adj _
    (mapDerivedCategory_bijective_of_isKProjective' I K)

theorem counit_isIso_single_of_projective
    (D : DerivedCategory B ⥤ DerivedCategory A) (adj : D ⊣ I.mapDerivedCategory)
    (P : A) [Projective P] [Projective (I.obj P)] (n : ℤ) :
    IsIso (adj.counit.app ((DerivedCategory.singleFunctor A n).obj P)) := by
  let K := (CochainComplex.singleFunctor A n).obj P
  have : ∀ k, Projective (K.X k) := by
    intro k
    infer_instance
  have : K.IsKProjective := CochainComplex.isKProjective_of_projective K n
  have : CochainComplex.IsKProjective ((I.mapHomologicalComplex (.up ℤ)).obj K) := by
    let K' := (CochainComplex.singleFunctor B n).obj (I.obj P)
    have : ∀ k, Projective (K'.X k) := by
      intro k
      infer_instance
    have : K'.IsKProjective := CochainComplex.isKProjective_of_projective K' n
    exact CochainComplex.isKProjective_of_iso (K₁ := K')
      ((I.mapCochainComplexSingleFunctor n).app P).symm
  exact counit_isIso_of_isKProjective I D adj K

end ExactInclusion

end Submission.Obl.dsol_m_finite_cw_natural_comparison
