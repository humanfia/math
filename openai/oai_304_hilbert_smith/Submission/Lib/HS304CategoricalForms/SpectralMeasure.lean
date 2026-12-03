-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.ProjectorClasses

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Integral spectral measures from categorical self-adjoint projectors. -/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory CategoryTheory.Limits

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Duality C} [D.functor.Additive]

/-- A Boolean family of self-adjoint projectors on one nonsingular form. -/
structure SpectralProjectors (A : D.Form) (Γ : Type w) where
  projector : Set Γ → (A.obj ⟶ A.obj)
  idempotent : ∀ S : Set Γ, projector S ≫ projector S = projector S
  selfAdjoint : ∀ S : Set Γ, A.SelfAdjoint (projector S)
  empty : projector ∅ = 0
  univ : projector Set.univ = 𝟙 A.obj
  union : ∀ S T : Set Γ, Disjoint S T → projector (S ∪ T) = projector S + projector T
  orthogonal : ∀ S T : Set Γ, Disjoint S T → projector S ≫ projector T = 0

namespace SpectralProjectors

variable {A : D.Form} {Γ : Type w} (P : SpectralProjectors A Γ)

/-- The measure is integral: no denominator or rationalization is used in its definition. -/
def measure (S : Set Γ) : FormGroup D :=
  projectorClass D A (P.projector S) (P.idempotent S) (P.selfAdjoint S)

@[simp] theorem measure_empty : P.measure ∅ = 0 := by
  unfold measure
  simp only [P.empty, projectorClass_zero]

@[simp] theorem measure_univ : P.measure Set.univ = 2 • formClass D A := by
  unfold measure
  simp only [P.univ, projectorClass_one]

theorem measure_union (S T : Set Γ) (hST : Disjoint S T) :
    P.measure (S ∪ T) = P.measure S + P.measure T := by
  unfold measure
  simp only [P.union S T hST]
  exact (projectorClass_orthogonal_add D A (P.projector S) (P.projector T)
    (P.idempotent S) (P.idempotent T) (P.selfAdjoint S) (P.selfAdjoint T)
    (P.orthogonal S T hST) (P.orthogonal T S hST.symm)).symm

/-- The same finite additivity holds after any homomorphism, in particular
after the neutral quotient or the rational orientation coefficient. -/
theorem map_measure_union {G : Type*} [AddCommGroup G] (f : FormGroup D →+ G)
    (S T : Set Γ) (hST : Disjoint S T) :
    f (P.measure (S ∪ T)) = f (P.measure S) + f (P.measure T) := by
  rw [P.measure_union S T hST, map_add]

/-- A coefficient isometry permuting the spectral projectors preserves the measure. -/
theorem measure_eq_of_conjugate (f : A.Isometry A) (S T : Set Γ)
    (h : P.projector S ≫ f.iso.hom = f.iso.hom ≫ P.projector T) :
    P.measure S = P.measure T :=
  projectorClass_conjugate D f (P.projector S) (P.idempotent S) (P.selfAdjoint S)
    (P.projector T) (P.idempotent T) (P.selfAdjoint T) h

end SpectralProjectors
end Submission.Lib.HS304CategoricalForms
