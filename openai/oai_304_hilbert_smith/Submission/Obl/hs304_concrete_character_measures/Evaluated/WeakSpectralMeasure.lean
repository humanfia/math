-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/WeakSpectralMeasure.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjectorClasses
import Submission.Lib.HS304CategoricalForms.SpectralMeasure

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Integral measures from Boolean projectors whose adjoint identities hold after evaluation. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Duality C} [D.functor.Additive] {S : Type*} [Ring S]

/-- A Boolean family with its self-adjoint identities detected by an endomorphism-ring map. -/
structure EvaluatedSpectralProjectors (A : D.Form) (φ : End A.obj →+* S) (Γ : Type*) where
  projector : Set Γ → End A.obj
  idempotent : ∀ E, projector E ≫ projector E = projector E
  evaluatedAdjoint : ∀ E, φ (A.adjoint (projector E)) = φ (projector E)
  empty : projector ∅ = 0
  univ : projector Set.univ = 𝟙 A.obj
  union : ∀ E F, Disjoint E F → projector (E ∪ F) = projector E + projector F
  orthogonal : ∀ E F, Disjoint E F → projector E ≫ projector F = 0

namespace EvaluatedSpectralProjectors

variable {A : D.Form} {φ : End A.obj →+* S} {Γ : Type*}
  (P : EvaluatedSpectralProjectors A φ Γ)
  (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)

/-- The measure is integral before passing to any Witt quotient. -/
def measure (E : Set Γ) : FormGroup D :=
  weakProjectorClass A φ hn (P.projector E) (P.idempotent E) (P.evaluatedAdjoint E)

theorem measure_empty : P.measure hn ∅ = 0 := by
  simp only [measure, P.empty, weakProjectorClass_zero]

theorem measure_univ : P.measure hn Set.univ = 2 • formClass D A := by
  simp only [measure, P.univ, weakProjectorClass_one]

variable [Linear ℚ C]

theorem measure_union (E F : Set Γ) (hEF : Disjoint E F) :
    P.measure hn (E ∪ F) = P.measure hn E + P.measure hn F := by
  have hs : φ (A.adjoint (P.projector E + P.projector F)) =
      φ (P.projector E + P.projector F) := by
    rw [← P.union E F hEF]
    exact P.evaluatedAdjoint (E ∪ F)
  unfold measure
  simp only [P.union E F hEF]
  exact (weakProjectorClass_orthogonal_add A φ hn (P.projector E) (P.projector F)
    (P.idempotent E) (P.idempotent F) (P.evaluatedAdjoint E) (P.evaluatedAdjoint F)
    (P.orthogonal E F hEF) (P.orthogonal F E hEF.symm) hs).symm

/-- All additive coefficient maps preserve the finite additivity. -/
theorem map_measure_union {G : Type*} [AddCommGroup G] (k : FormGroup D →+ G)
    (E F : Set Γ) (hEF : Disjoint E F) :
    k (P.measure hn (E ∪ F)) = k (P.measure hn E) + k (P.measure hn F) := by
  rw [P.measure_union hn E F hEF, map_add]

/-- Equal evaluated Boolean projectors give equal integral measures. -/
theorem measure_eq_of_evaluation (Q : EvaluatedSpectralProjectors A φ Γ) (E F : Set Γ)
    (h : φ (P.projector E) = φ (Q.projector F)) :
    P.measure hn E = Q.measure hn F :=
  weakProjectorClass_eq_of_evaluation A φ hn _ _ (P.idempotent E) (Q.idempotent F)
    (P.evaluatedAdjoint E) (Q.evaluatedAdjoint F) h

end EvaluatedSpectralProjectors

/-- An actual self-adjoint Boolean family supplies the evaluated structure. -/
def evaluatedOfSpectralProjectors {A : D.Form} {Γ : Type*}
    (P : SpectralProjectors A Γ) (φ : End A.obj →+* S) :
    EvaluatedSpectralProjectors A φ Γ where
  projector := P.projector
  idempotent := P.idempotent
  evaluatedAdjoint E := congrArg φ ((A.selfAdjoint_iff _).mp (P.selfAdjoint E))
  empty := P.empty
  univ := P.univ
  union := P.union
  orthogonal := P.orthogonal

/-- The new measure agrees with the existing integral measure on actual self-adjoint families. -/
theorem evaluatedOfSpectralProjectors_measure {A : D.Form} {Γ : Type*}
    (P : SpectralProjectors A Γ) (φ : End A.obj →+* S)
    (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x) (E : Set Γ) :
    (evaluatedOfSpectralProjectors P φ).measure hn E = P.measure E := by
  have hq : correctedProjector A (P.projector E) = P.projector E := by
    let := adjointStarRing A
    exact Algebra.orthogonalizedProjector_eq_self (R := End A.obj) (P.projector E) (P.idempotent E)
      ((A.selfAdjoint_iff _).mp (P.selfAdjoint E))
  simp only [EvaluatedSpectralProjectors.measure, evaluatedOfSpectralProjectors,
    weakProjectorClass, hq, SpectralProjectors.measure]

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
