import Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison.ComparisonMorphisms
import Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison.CharacterTorsion
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SmoothLevel
namespace Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.SplitToricReduction
open Submission.Lib.ToricIdentityModel Submission.Lib.GroupHomExtension
open Submission.Lib.EisensteinWeakDescent.FieldKernel
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Presentation.smooth Presentation.separated Presentation.qc
  Presentation.commutative Presentation.addGroup Presentation.free Presentation.finite
  Model.smooth Model.separated Model.qc Model.commutative
variable (p : ℕ) [Fact p.Prime] {A : AbelianScheme (Spec (.of ℚ))}
variable (I : Presentation (wittRing p) (FractionRing (wittRing p)) A)
variable (N : Model (wittRing p) (FractionRing (wittRing p)) A)
/-- A special-fiber point of the smooth model is killed by a unit integer. -/
theorem special_exponent (x : Over.mk (toResidue (wittRing p)) ⟶ I.group.X) :
    ∃ n : ℕ, IsUnit (n : wittRing p) ∧ x^n = 1 := by
  let k := ResidueField (wittRing p)
  let e := fiberEquiv (toResidue (wittRing p)) I.group.X
  let j := ((yonedaGrp.mapIso I.special).app (.op (𝟙_ (Over (Spec (.of k)))))).groupIsoToMulEquiv
  exact exponent_of_character_equiv p (((characterSections k I.lattice).trans j).trans e.symm) x
/-- A smooth marked model whose full special fiber is a split torus identifies
that torus with the entire identity component of the marked Néron model. -/
theorem component : Nonempty (Component ((Over.pullback (toResidue (wittRing p))).mapGrp.obj N.group) I.lattice) := by
  let hπ : Irreducible (p : wittRing p) := WittVector.irreducible p
  have : IsAdicComplete (maximalIdeal (wittRing p)) (wittRing p) := hπ.maximalIdeal_eq ▸ inferInstance
  have := witt_residue_algClosed p
  exact component_of_exponent I N (special_exponent p I)
end
end Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
