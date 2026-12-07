import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularSeparation
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ComponentClosure
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open Submission.Lib.CurvePicard Submission.Lib.SplitToricReduction
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open LevelCrossings
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k]
/-- A class whose pullback to every parametrized projective line is trivial.
On a union of projective lines this imposes degree zero on each component. -/
def balanced (C : Over (Spec (.of k))) : Subgroup (Picard.Group C.left) :=
  ⨅ f : projectiveLine k ⟶ C, (Picard.pull f.left).ker
theorem mem_balanced {C : Over (Spec (.of k))} (L : Picard.Group C.left) :
    L ∈ balanced C ↔ ∀ f : projectiveLine k ⟶ C, Picard.pull f.left L = 1 := by
  simp only [balanced, Subgroup.mem_iInf, MonoidHom.mem_ker]
theorem projectiveLine_functions : IsIso (projectiveLine k).hom.appTop := by
  have : IsIntegral (Proj (grading k)) := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  have : IsProper (structureMap k) := proper_structureMap k
  let i := Spec.map (CommRingCat.ofHom (evalRingHom (0 : k)))
  apply scalar_on_connected_reduced (structureMap k) (i ≫ affineChart k)
  rw [Category.assoc, affineChart_structureMap, ← Spec.map_comp]
  rw [← Spec.map_id]
  congr 1
  ext x
  exact eval_C
variable (p : ℕ) [Fact p.Prime]
local instance : IsAlgClosed (closedField p) :=
  Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.witt_residue_algClosed p
/-- The complete Witt fiber satisfies the nonvanishing test on its entire balanced subgroup. -/
theorem nonzeroGenerates_balanced (L : Picard.Group (closedCurve p))
    (hL : L ∈ balanced ((Over.pullback (closedMap p)).obj (wittCurve p))) :
    BalancedSeparation.NonzeroGenerates L := by
  let k := closedField p
  let hπ := WittVector.irreducible p (k := AlgebraicClosure (ZMod p))
  let e : k ≃+* AlgebraicClosure (ZMod p) := (Ideal.quotEquivOfEq hπ.maximalIdeal_eq).trans WittVector.quotientPEquiv
  have : CharP k p := charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  let := ZMod.algebra k p
  obtain ⟨_,_,_,_,_,b,_,_,hc,_,cover⟩ := projective_lines_at_level p k
  let j := ArithmeticCurve.iterated p (closedMap p)
  let f (s : Bool) := b s ≫ j.inv
  have : IsReduced ((Over.pullback (closedMap p)).obj (wittCurve p)).left := reduced_closedCurve p
  have : PreconnectedSpace ((Over.pullback (closedMap p)).obj (wittCurve p)).left := preconnected_closedCurve p
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  have : IsIso (projectiveLine k).hom.appTop := projectiveLine_functions
  apply BalancedSeparation.NonzeroGenerates.of_trivial_components (fun _ : Bool ↦ (projectiveLine k).left)
    (fun s ↦ (f s).left) _ _ (fun _ ↦ (projectiveLine k).hom) (fun s ↦ (mem_balanced _).mp hL (f s))
  · intro s
    have := hc s
    have : IsClosedImmersion (f s).left := inferInstanceAs (IsClosedImmersion ((b s).left ≫ j.inv.left))
    exact (f s).left.isClosedMap.isClosed_range
  · intro x
    obtain ⟨s,y,hy⟩ := cover (j.hom.left x)
    exact ⟨s,y,(congrArg j.inv.left hy).trans (congrArg (fun m : closedCurve p ⟶ closedCurve p ↦ m x)
      ((Over.forget _).mapIso j).hom_inv_id)⟩
/-- A group representing the balanced rigidified functor is separated over W. -/
theorem modular_separated_of_balanced (D : NodalPicardFunctor.FiberCondition (wittCurve p))
    (hD : D (closedField p) (closedMap p) ≤ balanced ((Over.pullback (closedMap p)).obj (wittCurve p)))
    (G : Grp (Over (Spec (.of (wittRing p)))))
    (e : yonedaGrp.obj G ≅ NodalPicardFunctor.functor (ArithmeticCurve.sectionOver p (wittRing p)) D) :
    IsSeparated G.X.hom := by
  have := ArithmeticCurve.proper_fiber p (wittRing p)
  exact BalancedSeparation.separated_of_generates (NodalCurve.modular_pencil p _) _ D
    (fun L hL ↦ nonzeroGenerates_balanced p L (hD hL)) G e
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
