import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ModularCondition
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.RepresentedTorus
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.TraitCompact
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite IsLocalRing
open Submission.Lib.SplitToricReduction Submission.Lib.ToricIdentityModel
open Submission.Lib.GeometricDivisors Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction (scalarMap)
open NodalPicardFunctor
noncomputable section
variable (p : ℕ) [Fact p.Prime]
/-- The multidegree-zero condition on the residue curve, tested after all
geometric extensions of the residue field. -/
def branchCondition {k : Type} [Field k] (C : Over (Spec (.of k))) : FiberCondition C :=
  fun _ _ _ t ↦ balanced ((Over.pullback t).obj C)
abbrev closedPicard (k : Type) [Field k] := functor (sectionOver p k) (branchCondition (fiber p k))
def closedRepresentation {k : Type} [Field k] [CharP k p] (s : Spec (.of k) ⟶ Spec (.of (wittRing p))) :
    (Over.map s).op ⋙ wittPicard p ≅ closedPicard p k := by
  let w := scalarMap ℤ (wittRing p)
  let q := scalarMap ℤ k
  let F := functor (cusp p) (integralCondition p)
  have hD : baseCondition q (integralCondition p) = branchCondition (fiber p k) := by
    funext E _ _ t
    obtain ⟨a, ha⟩ := Spec.map_surjective t
    have := charP_of_injective_ringHom (f := a.hom) a.hom.injective p
    exact baseCondition_closed p k t
  refine Functor.isoWhiskerLeft _ (baseFunctorIso w (cusp p) (integralCondition p)).symm ≪≫
    restrictComp s w F ≪≫ eqToIso (congrArg (fun h ↦ (Over.map h).op ⋙ F) (over_int (s ≫ w) q)) ≪≫
    baseFunctorIso q (cusp p) (integralCondition p) ≪≫ ?_
  rw [hD]
  exact Iso.refl _
variable {p}
variable {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] (D : TorusMark p k)
/-- Normalization at the cusp and multidegree zero amount to triviality
on the two projective branches over a reduced affine test. -/
def TorusMark.BranchCriterion : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] [_root_.IsReduced A],
    NodalPicardFunctor.classes (sectionOver p k) (branchCondition (fiber p k)) (affine k A) = D.classes A
private def TorusMark.isoOfClosedPicard (b : D.BranchCriterion)
    (H : Grp (Over (Spec (.of k)))) [IsReduced H.X.left] (E : yonedaGrp.obj H ≅ closedPicard p k) :
    splitTorus k D.lattice ≅ H := by
  let v (A : Type) [CommRing A] [Algebra k A] [_root_.IsReduced A] :
      (affine k A ⟶ H.X) ≃* D.classes A :=
    ((E.app (op (affine k A))).groupIsoToMulEquiv).trans (MulEquiv.subgroupCongr (b A))
  apply D.representedIso H v
  intro A B _ _ _ _ _ _ h x
  have he : E.hom.app (op (affine k B)) (specMap h ≫ x) =
      NodalPicardFunctor.pull (sectionOver p k) (branchCondition (fiber p k)) (specMap h)
        (E.hom.app (op (affine k A)) x) := congr($(E.hom.naturality (specMap h).op) x)
  exact Subtype.ext (congrArg (fun z : NodalPicardFunctor.classes (sectionOver p k)
    (branchCondition (fiber p k)) (affine k B) ↦ z.val) he)
def TorusMark.closedMark (b : D.BranchCriterion) (s : Spec (.of k) ⟶ Spec (.of (wittRing p)))
    (G : Grp (Over (Spec (.of (wittRing p))))) (sm : Smooth G.X.hom) (e : yonedaGrp.obj G ≅ wittPicard p) :
    splitTorus k D.lattice ≅ (Over.pullback s).mapGrp.obj G := by
  let H := (Over.pullback s).mapGrp.obj G
  have hsm : Smooth H.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom s))
  letI : IsReduced H.X.left := Submission.Lib.AbelianHomExtension.reduced_smooth_over_domain k H.X.hom
  exact D.isoOfClosedPicard b H
    (yonedaGroupPullbackIso s G ≪≫ Functor.isoWhiskerLeft _ e ≪≫ closedRepresentation p s)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
