import Mathlib
import ChallengeDeps
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Lib.SplitToricReduction
import Submission.Lib.ToricIdentityModel
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ClosedNeighborhood
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.IdentityNeighborhood
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ModularDegree
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open SemistablePicard DivisorNeighborhood
/-- The multidegree-zero Picard group of the modular Witt family, with its
rational Jacobian and its projective-branch gluing torus as marked fibers. -/
theorem Submission.Mazur.prime_level_jacobian_toric_identity_model : ∀ (p : ℕ) [Fact (Nat.Prime p)] [CharZero (Submission.Lib.SplitToricReduction.wittRing p)] (M : Submission.Lib.PrimeEisensteinQuotient.Model p), Nonempty (Submission.Lib.ToricIdentityModel.Presentation (Submission.Lib.SplitToricReduction.wittRing p) (FractionRing (Submission.Lib.SplitToricReduction.wittRing p)) M.J) := by
  intro p _ _ M
  obtain ⟨H,sm,σ,hσ⟩ := witt_identity_chart p
  have : IsLocallyNoetherian H.space.left := LocallyOfFiniteType.isLocallyNoetherian H.space.hom
  have he : Picard.pull (wittCurve p ◁ σ).left H.value.val = 1 :=
    congrArg (fun x : (fullWittPicard p).obj (Opposite.op (IntegralTranslations.base _)) ↦ x.val) hσ
  obtain ⟨U,hU,gen⟩ := generic_neighborhood p H.space H.value.val σ he
  obtain ⟨V,hV,cl⟩ := closed_neighborhood p H.space H.value.val σ he
  obtain ⟨Q,smQ,s,hs⟩ := balanced_chart_of_neighborhood p H sm σ hσ (U ⊓ V) ⟨hU,hV⟩ (by
    intro E _ _ t f h
    rcases field_of_trait (FractionRing (wittRing p)) t with ⟨u,rfl⟩ | ⟨v,rfl⟩
    · have : CharZero E := (RingHom.charZero_iff (Spec.preimage u).hom.injective).mp inferInstance
      exact gen E _ f h.1
    · exact cl E v f h.2)
  exact presentation_of_balanced_chart p M Q smQ s hs
