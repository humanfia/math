import Submission.Lib.HS304CategoricalForms.SpectralMeasure
import Submission.Lib.HS304CharacterLattice

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

universe v u w a q

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Duality C} [D.functor.Additive]
  {Γ : Type w} {F : D.Form} (P : SpectralProjectors F Γ)
  {A : Type a} [AddCommGroup A] {Q : Type q} [AddCommGroup Q]

/-- Lift the integral projector class across a specified localization
isomorphism. This does not require projectors to split in the quotient. -/
def liftedSpectralMeasure (ℓ : A ≃+ Q) (c : FormGroup D →+ Q) (E : Set Γ) : A :=
  ℓ.symm (c (P.measure E))

theorem liftedSpectralMeasure_spec (ℓ : A ≃+ Q) (c : FormGroup D →+ Q) (E : Set Γ) :
    ℓ (liftedSpectralMeasure P ℓ c E) = c (P.measure E) :=
  ℓ.apply_symm_apply _

theorem liftedSpectralMeasure_additive (ℓ : A ≃+ Q) (c : FormGroup D →+ Q) :
    Submission.Lib.HS304CharacterLattice.IsFinitelyAdditive (liftedSpectralMeasure P ℓ c) := by
  constructor
  · simp only [liftedSpectralMeasure, P.measure_empty, map_zero]
  · intro E E' hEE'
    simp only [liftedSpectralMeasure, P.measure_union E E' hEE', map_add]

theorem liftedSpectralMeasure_univ (ℓ : A ≃+ Q) (c : FormGroup D →+ Q) :
    liftedSpectralMeasure P ℓ c Set.univ = 2 • ℓ.symm (c (formClass D F)) := by
  simp only [liftedSpectralMeasure, P.measure_univ, map_nsmul]

theorem liftedSpectralMeasure_total_four (ℓ : A ≃+ Q) (c : FormGroup D →+ Q)
    (ρ : A →+ ℚ) (d : ℤ) (hF : ρ (ℓ.symm (c (formClass D F))) = 2 * (d : ℚ)) :
    ρ (liftedSpectralMeasure P ℓ c Set.univ) = 4 * (d : ℚ) := by
  rw [liftedSpectralMeasure_univ, map_nsmul, hF, nsmul_eq_mul]
  ring

theorem liftedSpectralMeasure_conjugate (ℓ : A ≃+ Q) (c : FormGroup D →+ Q)
    (f : F.Isometry F) (E E' : Set Γ)
    (hf : P.projector E ≫ f.iso.hom = f.iso.hom ≫ P.projector E') :
    liftedSpectralMeasure P ℓ c E = liftedSpectralMeasure P ℓ c E' := by
  rw [liftedSpectralMeasure, liftedSpectralMeasure, P.measure_eq_of_conjugate f E E' hf]

section Naturality

variable {C' : Type*} [Category* C'] [Preadditive C'] [HasBinaryBiproducts C']
  {D' : Duality C'} [D'.functor.Additive]
  {F' : D'.Form} (P' : SpectralProjectors F' Γ)
  {A' Q' : Type*} [AddCommGroup A'] [AddCommGroup Q']

/-- A commuting localization square descends covariance of integral spectral
classes. The same statement handles the common refinement of two neighborhoods. -/
theorem liftedSpectralMeasure_natural
    (ℓ : A ≃+ Q) (c : FormGroup D →+ Q)
    (ℓ' : A' ≃+ Q') (c' : FormGroup D' →+ Q')
    (f : A →+ A') (g : Q →+ Q')
    (hsquare : ∀ x : A, ℓ' (f x) = g (ℓ x))
    (hclass : ∀ E : Set Γ, g (c (P.measure E)) = c' (P'.measure E)) (E : Set Γ) :
    f (liftedSpectralMeasure P ℓ c E) = liftedSpectralMeasure P' ℓ' c' E := by
  apply ℓ'.injective
  rw [hsquare, liftedSpectralMeasure_spec, liftedSpectralMeasure_spec, hclass]

end Naturality

end Submission.Obl.hs304_concrete_character_measures
