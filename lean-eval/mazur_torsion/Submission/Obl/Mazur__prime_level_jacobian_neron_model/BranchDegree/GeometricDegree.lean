-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/BranchDegree/GeometricDegree.lean.
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialDivisors
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DegreeClass
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.AbelFiberDegree
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five FrameSections
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    {k : Type u} [Field k] [IsAlgClosed k] {s : X ⟶ Spec (.of k)} [SmoothOfRelativeDimension 1 s]
    (hd : ∀ x : Point X, IsDiscreteValuationRing (X.presheaf.stalk x.val)) (P : PencilCover s)
private def representative (L : Picard.Group X) : Multiplicative (Point X →₀ ℤ) :=
  (lineClass_surjective hd L).choose
private theorem represents (L : Picard.Group X) : lineClass hd (representative hd L) = L :=
  (lineClass_surjective hd L).choose_spec
include P in
private theorem degree_value {D : Multiplicative (Point X →₀ ℤ)} {L : Picard.Group X} (h : lineClass hd D = L) :
    OrderedDivisor.degree (representative hd L).toAdd = OrderedDivisor.degree D.toAdd :=
  degree_eq_of_lineClass_eq hd P ((represents hd L).trans h.symm)
def lineDegree : Picard.Group X →* Multiplicative ℤ where
  toFun L := .ofAdd (OrderedDivisor.degree (representative hd L).toAdd)
  map_one' := (degree_value hd P ((lineClass hd).map_one)).trans OrderedDivisor.degree.map_zero
  map_mul' L M := by
    let D := representative hd L
    let E := representative hd M
    have h : lineClass hd (D*E) = L*M := by rw [map_mul,represents,represents]
    exact (degree_value hd P h).trans (OrderedDivisor.degree.map_add D.toAdd E.toAdd)
theorem degree_lineClass (D : Point X →₀ ℤ) :
    (lineDegree hd P (lineClass hd (.ofAdd D))).toAdd = OrderedDivisor.degree D :=
  degree_value hd P rfl
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
