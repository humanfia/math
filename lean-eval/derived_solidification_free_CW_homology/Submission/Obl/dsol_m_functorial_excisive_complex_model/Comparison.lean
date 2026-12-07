import Submission.Obl.dsol_d1_free_profinite_corepresentable.Projective
import Mathlib.CategoryTheory.Triangulated.Adjunction

noncomputable section

universe v

open CategoryTheory CategoryTheory.Limits Functor Opposite

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

section Comparison

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category.{v} A'] [Category.{v} B']
  {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
  (Q₁ : A ⥤ A') (Q₂ : B ⥤ B')
  {F' : A' ⥤ B'} {G' : B' ⥤ A'} (adj' : F' ⊣ G')
  (β : Q₂ ⋙ G' ≅ G ⋙ Q₁)

/-- The degreewise adjunction unit, transported through localization. -/
def localizedUnit : Q₁ ⟶ (F ⋙ Q₂) ⋙ G' :=
  (leftUnitor Q₁).inv ≫ whiskerRight adj.unit Q₁ ≫
    (associator F G Q₁).hom ≫ whiskerLeft F β.inv ≫
      (associator F Q₂ G').inv

/-- The comparison between the derived adjoint and the degreewise adjoint. -/
def adjointComparison : Q₁ ⋙ F' ⟶ F ⋙ Q₂ :=
  whiskerRight (localizedUnit adj Q₁ Q₂ β) F' ≫
    (associator (F ⋙ Q₂) G' F').hom ≫
      whiskerLeft (F ⋙ Q₂) adj'.counit ≫ (rightUnitor (F ⋙ Q₂)).hom

lemma adjointComparison_app (X : A) :
    (adjointComparison adj Q₁ Q₂ adj' β).app X =
      (adj'.homEquiv (Q₁.obj X) (Q₂.obj (F.obj X))).symm
        (Q₁.map (adj.unit.app X) ≫ β.inv.app (F.obj X)) := by
  simp [adjointComparison, localizedUnit, Adjunction.homEquiv_counit]

/-- The canonical comparison is invertible exactly when its unit corepresents. -/
lemma isIso_adjointComparison_app (X : A)
    (h : ∀ Y : B', Function.Bijective (fun f : Q₂.obj (F.obj X) ⟶ Y ↦
      Q₁.map (adj.unit.app X) ≫ β.inv.app (F.obj X) ≫ G'.map f)) :
    IsIso ((adjointComparison adj Q₁ Q₂ adj' β).app X) := by
  apply isIso_of_coyoneda_map_bijective
  intro Y
  apply (Function.Bijective.of_comp_iff' (adj'.homEquiv (Q₁.obj X) Y).bijective _).mp
  change Function.Bijective (fun f : Q₂.obj (F.obj X) ⟶ Y ↦
    adj'.homEquiv (Q₁.obj X) Y ((adjointComparison adj Q₁ Q₂ adj' β).app X ≫ f))
  simpa only [adjointComparison_app, Adjunction.homEquiv_naturality_right,
    Functor.comp_obj, Equiv.apply_symm_apply, Category.assoc] using h Y

/-- A hom-set localization calculation computes the comparison. -/
lemma isIso_adjointComparison_of_localized_homs [Q₂.EssSurj] (X : A)
    (h₁ : ∀ Y, Function.Bijective (Q₁.map : (X ⟶ G.obj Y) → _))
    (h₂ : ∀ Y, Function.Bijective (Q₂.map : (F.obj X ⟶ Y) → _)) :
    IsIso ((adjointComparison adj Q₁ Q₂ adj' β).app X) := by
  apply isIso_adjointComparison_app
  intro Y
  let c := Submission.Obl.dsol_d1_free_profinite_corepresentable.localizedCorepresentableBy
    adj Q₁ Q₂ G' β X h₁ h₂
  have hc : (c.homEquiv : (Q₂.obj (F.obj X) ⟶ Y) → (Q₁.obj X ⟶ G'.obj Y)) =
      (fun f ↦ Q₁.map (adj.unit.app X) ≫ β.inv.app (F.obj X) ≫ G'.map f) := by
    funext f
    change (Q₁.map (adj.unit.app X) ≫ β.inv.app (F.obj X)) ≫ G'.map f = _
    exact Category.assoc _ _ _
  rw [← hc]
  exact c.homEquiv.bijective

end Comparison

section Shift

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category.{v} A'] [Category.{v} B']
  [HasShift A ℤ] [HasShift B ℤ] [HasShift A' ℤ] [HasShift B' ℤ]
  {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
  (Q₁ : A ⥤ A') (Q₂ : B ⥤ B')
  {F' : A' ⥤ B'} {G' : B' ⥤ A'} (adj' : F' ⊣ G')
  (β : Q₂ ⋙ G' ≅ G ⋙ Q₁)
  [F.CommShift ℤ] [G.CommShift ℤ] [Q₁.CommShift ℤ] [Q₂.CommShift ℤ]
  [F'.CommShift ℤ] [G'.CommShift ℤ]
  [adj.CommShift ℤ] [adj'.CommShift ℤ] [NatTrans.CommShift β.hom ℤ]

scoped instance : NatTrans.CommShift (localizedUnit adj Q₁ Q₂ β) ℤ := by
  dsimp [localizedUnit]
  infer_instance

scoped instance : NatTrans.CommShift (adjointComparison adj Q₁ Q₂ adj' β) ℤ := by
  dsimp [adjointComparison]
  infer_instance

end Shift

end Submission.Obl.dsol_m_functorial_excisive_complex_model
