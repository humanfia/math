import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.AtlasRepresentation
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ClosedRepresentation
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory IsLocalRing
open Submission.Lib.SplitToricReduction Submission.Lib.ToricIdentityModel
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
noncomputable section
variable (p : ℕ) [Fact p.Prime] [CharZero (wittRing p)] (M : Submission.Lib.PrimeEisensteinQuotient.Model p)
local instance : CharP (closedField p) p := closedCharP p
local instance : IsAlgClosed (closedField p) :=
  Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.witt_residue_algClosed p
local instance : Algebra (ZMod p) (closedField p) := ZMod.algebra (closedField p) p
theorem presentation_of_atlas (D : TorusMark p (closedField p)) (b : D.BranchCriterion)
    (cov : OpenChart.GeometricAtlas (wittPicard p ⋙ forget _)) :
    Nonempty (Presentation (wittRing p) (FractionRing (wittRing p)) M.J) := by
  obtain ⟨G,sm,⟨e⟩⟩ := represented_of_atlas p cov
  let g := genericMark p M G e
  let s := D.closedMark b (closedMap p) G sm e
  exact ⟨{ group := G, smooth := sm, separated := represented_separated p G e,
           qc := quasiCompact_of_markings g s, commutative := represented_commutative p G e,
           mark := g, lattice := D.lattice, free := D.lattice_free, finite := D.lattice_finite,
           special := s }⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
