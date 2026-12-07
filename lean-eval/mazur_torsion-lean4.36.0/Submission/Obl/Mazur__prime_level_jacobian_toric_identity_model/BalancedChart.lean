import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.Presentation
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.TorusParameters
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.FamilyBalance
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open Submission.Lib.SplitToricReduction Submission.Lib.ToricIdentityModel
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open IntegralTranslations
noncomputable section
theorem presentation_of_balanced_chart (p : ℕ) [Fact p.Prime] [CharZero (wittRing p)]
    (M : Submission.Lib.PrimeEisensteinQuotient.Model p)
    (H : OpenChart (wittPicard p ⋙ forget _)) (sm : Smooth H.space.hom)
    (σ : base (Spec (.of (wittRing p))) ⟶ H.space) (hσ : (wittPicard p).map σ.op H.value = 1) :
    Nonempty (Presentation (wittRing p) (FractionRing (wittRing p)) M.J) := by
  let R := wittRing p
  let G := wittPicard p
  have : IsAlgClosed (closedField p) :=
    Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.witt_residue_algClosed p
  have := closedCharP p
  let := ZMod.algebra (closedField p) p
  have : IsAdicComplete (maximalIdeal R) R := (WittVector.irreducible p (k := AlgebraicClosure (ZMod p))).maximalIdeal_eq ▸ inferInstance
  obtain ⟨D⟩ := exists_torusMark p (closedField p)
  have b : D.BranchCriterion := fun A _ _ _ ↦ D.balanced_classes (sectionOver p (closedField p)) A
  apply presentation_of_atlas p M D b
  apply atlas_of_closed p M
  apply geometric_cover R G H (D.parameters b) sm
  let j := toBase (residueBase R)
  refine ⟨j ≫ σ,?_⟩
  change G.map (j ≫ σ).op H.value = 1
  rw [op_comp,G.map_comp]
  change G.map j.op (G.map σ.op H.value) = 1
  rw [show G.map σ.op H.value = 1 from hσ,map_one]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
