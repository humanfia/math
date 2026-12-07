import Submission.Algebra
import Mathlib.GroupTheory.PushoutI

namespace Submission.TrefoilPushout

open Submission.Algebra

abbrev IntegerGroup := Multiplicative ℤ

def integerMultipleHom (n : ℤ) : IntegerGroup →* IntegerGroup :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft n)

@[simp]
theorem integerMultipleHom_apply (n z : ℤ) :
    integerMultipleHom n (Multiplicative.ofAdd z) = Multiplicative.ofAdd (n * z) :=
  rfl

def trefoilDiagram : Fin 2 → IntegerGroup →* IntegerGroup
  | 0 => integerMultipleHom 2
  | 1 => integerMultipleHom 3

abbrev TrefoilAmalgam := Monoid.PushoutI trefoilDiagram

def pieceGenerator (i : Fin 2) : TrefoilAmalgam :=
  Monoid.PushoutI.of (φ := trefoilDiagram) i (Multiplicative.ofAdd 1)

theorem pieceGenerator_relation : pieceGenerator 0 ^ 2 = pieceGenerator 1 ^ 3 := by
  let one : IntegerGroup := Multiplicative.ofAdd 1
  change (Monoid.PushoutI.of (φ := trefoilDiagram) 0 one : TrefoilAmalgam) ^ 2 =
    (Monoid.PushoutI.of (φ := trefoilDiagram) 1 one : TrefoilAmalgam) ^ 3
  calc
    _ = Monoid.PushoutI.of (φ := trefoilDiagram) 0 (one ^ 2) := (map_pow _ one 2).symm
    _ = Monoid.PushoutI.of (φ := trefoilDiagram) 0 (trefoilDiagram 0 one) := by rfl
    _ = Monoid.PushoutI.base trefoilDiagram one :=
      @Monoid.PushoutI.of_apply_eq_base (Fin 2) (fun _ => IntegerGroup) IntegerGroup
        inferInstance inferInstance trefoilDiagram 0 one
    _ = Monoid.PushoutI.of (φ := trefoilDiagram) 1 (trefoilDiagram 1 one) :=
      (@Monoid.PushoutI.of_apply_eq_base (Fin 2) (fun _ => IntegerGroup) IntegerGroup
        inferInstance inferInstance trefoilDiagram 1 one).symm
    _ = Monoid.PushoutI.of (φ := trefoilDiagram) 1 (one ^ 3) := by rfl
    _ = _ := map_pow _ one 3

def pushoutToPresentationPiece : (i : Fin 2) → IntegerGroup →* TrefoilPresentation
  | 0 => zpowersHom TrefoilPresentation (PresentedGroup.of 0)
  | 1 => zpowersHom TrefoilPresentation (PresentedGroup.of 1)

def pushoutToPresentationBase : IntegerGroup →* TrefoilPresentation :=
  zpowersHom TrefoilPresentation (PresentedGroup.of 0 ^ 2)

theorem pushoutToPresentation_commutes (i : Fin 2) :
    (pushoutToPresentationPiece i).comp (trefoilDiagram i) =
      pushoutToPresentationBase := by
  apply (zpowersHom TrefoilPresentation).symm.injective
  fin_cases i
  · simp [pushoutToPresentationPiece, pushoutToPresentationBase, trefoilDiagram,
      integerMultipleHom, zpowersHom_symm_apply]
  · simp [pushoutToPresentationPiece, pushoutToPresentationBase, trefoilDiagram,
      integerMultipleHom, zpowersHom_symm_apply, trefoilPresentation_relation]

def pushoutToPresentation : TrefoilAmalgam →* TrefoilPresentation :=
  Monoid.PushoutI.lift pushoutToPresentationPiece pushoutToPresentationBase
    pushoutToPresentation_commutes

def presentationToPushout : TrefoilPresentation →* TrefoilAmalgam :=
  solutionsToTrefoilHom
    ⟨(pieceGenerator 0, pieceGenerator 1), pieceGenerator_relation⟩

theorem presentationToPushout_of (i : Fin 2) :
    presentationToPushout (PresentedGroup.of i) = pieceGenerator i := by
  fin_cases i <;>
    simp [presentationToPushout, pieceGenerator, solutionsToTrefoilHom,
      solutionGenerator_zero, solutionGenerator_one]

theorem presentationToPushout_comp_pushoutToPresentation :
    presentationToPushout.comp pushoutToPresentation = MonoidHom.id TrefoilAmalgam := by
  apply Monoid.PushoutI.hom_ext_nonempty
  intro i
  apply (zpowersHom TrefoilAmalgam).symm.injective
  fin_cases i <;>
    simp [pushoutToPresentation, pushoutToPresentationPiece, pieceGenerator,
      zpowersHom_symm_apply, presentationToPushout_of]

theorem pushoutToPresentation_comp_presentationToPushout :
    pushoutToPresentation.comp presentationToPushout = MonoidHom.id TrefoilPresentation := by
  apply PresentedGroup.ext
  intro i
  fin_cases i <;>
    simp [presentationToPushout_of, pushoutToPresentation, pushoutToPresentationPiece,
      pieceGenerator]

def trefoilPushoutEquivPresentation : TrefoilAmalgam ≃* TrefoilPresentation :=
  MonoidHom.toMulEquiv pushoutToPresentation presentationToPushout
    presentationToPushout_comp_pushoutToPresentation
    pushoutToPresentation_comp_presentationToPushout

end Submission.TrefoilPushout
