import Submission.Obl.dsol_d1_free_profinite_corepresentable.Assembly
import Submission.Obl.dsol_d1_free_profinite_corepresentable.DerivedTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite LightCondensed
open LightCondensed.Solid.ProjectiveGeneratorProof MonoidalCategory

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

/-- The finite-difference square yields a covariant retract after inverting its difference. -/
def covariantShiftRetract {C E : Type*} [Category* C] [Category* E]
    (H : C ⥤ E) {X A B : C}
    (s : X ⟶ X) (b : X ⟶ B) (a : X ⟶ A) (g : A ⟶ B) (t : B ⟶ X)
    (comm : s ≫ b = a ≫ g) (sect : t ≫ b = 𝟙 B) [IsIso (H.map s)] :
    Retract (H.obj B) (H.obj A) where
  i := H.map t ≫ inv (H.map s) ≫ H.map a
  r := H.map g
  retract := by
    rw [Category.assoc, Category.assoc, ← H.map_comp, ← comm, H.map_comp,
      IsIso.inv_hom_id_assoc, ← H.map_comp, sect, H.map_id]

/-- A natural transformation regarded as a functor to the arrow category. -/
def comparisonArrow {C E : Type*} [Category* C] [Category* E]
    {F G : C ⥤ E} (τ : F ⟶ G) : C ⥤ Arrow E where
  obj X := Arrow.mk (τ.app X)
  map f := Arrow.homMk (F.map f) (G.map f) (τ.naturality f)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

lemma comparisonArrow_map_isIso {C E : Type*} [Category* C] [Category* E]
    {F G : C ⥤ E} (τ : F ⟶ G) {X Y : C} (f : X ⟶ Y)
    [IsIso (F.map f)] [IsIso (G.map f)] : IsIso ((comparisonArrow τ).map f) := by
  have : IsIso (((comparisonArrow τ).map f).left) := by
    change IsIso (F.map f)
    infer_instance
  have : IsIso (((comparisonArrow τ).map f).right) := by
    change IsIso (G.map f)
    infer_instance
  exact Arrow.isIso_of_isIso_left_of_isIso_right _

/-- The generator calculation propagates from `P` to every free profinite object. -/
lemma comparison_free_of_difference {E : Type*} [Category* E]
    {F G : LightCondAb ⥤ E} (τ : F ⟶ G)
    (hP : IsIso (τ.app LightCondensed.P))
    (hF : ∀ S : LightProfinite.{0}, IsIso (F.map
      (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj S.toCondensed))))
    (hG : ∀ S : LightProfinite.{0}, IsIso (G.map
      (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj S.toCondensed))))
    (S : LightProfinite.{0}) : IsIso (τ.app ((LightCondensed.free ℤ).obj S.toCondensed)) := by
  have hinfinite (T : LightProfinite.{0}) [Infinite T] :
      IsIso (τ.app ((LightCondensed.free ℤ).obj T.toCondensed)) := by
    have := hF T
    have := hG T
    have := comparisonArrow_map_isIso τ
      (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj T.toCondensed))
    let r : RetractArrow (τ.app ((LightCondensed.free ℤ).obj T.toCondensed))
        (τ.app LightCondensed.P) :=
      covariantShiftRetract (comparisonArrow τ)
        (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj T.toCondensed))
        (infiniteTailMap T) (infiniteDifferenceMap T) (infinitePToFree T)
        (infiniteTailSection T) (infiniteShiftRetract_comm T) (infiniteTailSection_fac T)
    exact of_retract (P := MorphismProperty.isomorphisms E) r hP
  have := hinfinite (infiniteEnvelope S)
  exact of_retract (P := MorphismProperty.isomorphisms E)
    (NatTrans.retractArrowApp τ (freeRetractIntoInfinite S)) this

end Submission.Obl.dsol_m_functorial_excisive_complex_model
