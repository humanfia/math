import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ProjectiveLineFamily
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.TorusNaturality
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Polynomial
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open LevelCrossings PicardExcision NodalPicard HilbertChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] TorusMark.closed
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    (M : TorusMark p k)
omit [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] in
/-- A rational marking on the complete modular curve belongs to one
of the projective branches as a scheme morphism. -/
theorem TorusMark.mark_lift (c : Over.mk (𝟙 _) ⟶ fiber p k) :
    ∃ s, ∃ u : Over.mk (𝟙 _) ⟶ projectiveLine k, u ≫ M.branch s = c := by
  have : IsIntegral (Over.mk (𝟙 (Spec (.of k)))).left := inferInstanceAs (IsIntegral (Spec (.of k)))
  obtain ⟨s,v,hv⟩ := lift_to_branch (fun s ↦ (M.branch s).left) M.cover c.left
  refine ⟨s,Over.homMk v ?_,Over.OverMorphism.ext hv⟩
  rw [← (M.branch s).w,← Category.assoc,hv,c.w]
private def affinePoint {k : Type} [Field k] (x : k) : Over.mk (𝟙 _) ⟶ polynomialLine k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (evalRingHom x))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ eval_C)))
omit [CharP k p] [Algebra (ZMod p) k] in
/-- The chosen origin of the conductor is a rational point common to
both completed components. -/
theorem TorusMark.common_mark : ∃ z : Bool → (Over.mk (𝟙 _) ⟶ projectiveLine k),
    z false ≫ M.branch false = z true ≫ M.branch true := by
  let a := affinePoint (M.origin.val^p)
  let b := affinePoint M.origin.val
  have eq : a ≫ chartComponents p 0 M.chart false = b ≫ chartComponents p 0 M.chart true := by
    apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    let u := M.chart x
    have mem : u.val ∈ gluedPair (nodeEvaluation (fun i : nodeSet M.P ↦ i.val^p))
        (nodeEvaluation Subtype.val) := by
      rw [← polynomialGluing_eq_nodes p M.P M.sep]
      exact u.prop
    exact congrFun mem M.origin
  let z : Bool → (Over.mk (𝟙 _) ⟶ projectiveLine k) := fun s ↦ (if s then b else a) ≫ lineInclusion k
  refine ⟨z,?_⟩
  change (a ≫ lineInclusion k) ≫ M.branch false = (b ≫ lineInclusion k) ≫ M.branch true
  rw [Category.assoc,Category.assoc,M.fac,M.fac,← Category.assoc,eq,Category.assoc]
omit [IsAlgClosed k] [Algebra (ZMod p) k] in
/-- Geometric balance can be tested on the original pair of components
after base change, even though the parametrizations chosen by the modular
curve theorem over the new field may be different. -/
theorem TorusMark.geometric_branches (K : Type) [Field K] [IsAlgClosed K] [Algebra k K]
    (L : Picard.Group (fiber p k ⊗ affineTest k K).left) :
    L ∈ balanced ((Over.pullback (Spec.algebraMap k K)).obj (fiber p k)) ↔
      ∀ s, Picard.pull (familyBranch p k K (M.branch s)) L = 1 := by
  let i := Spec.algebraMap k K
  let F := Over.pullback i
  let C := F.obj (fiber p k)
  let b := fun s ↦ F.map (M.branch s)
  have closed (s) : IsClosedImmersion (b s).left := MorphismProperty.overPullbackMap (P := @IsClosedImmersion) i _ (M.closed s)
  have cover (x : C.left) : ∃ s, x ∈ Set.range (b s).left := by
    obtain ⟨s,hs⟩ := M.cover (pullback.fst (fiber p k).hom i x)
    exact ⟨s,(cartesian_range (Submission.Lib.GroupHomExtension.base_change_square i (M.branch s)).flip).symm ▸ hs⟩
  constructor
  · intro h s
    have : CharP K p := charP_of_injective_ringHom (f := algebraMap k K) (algebraMap k K).injective p
    let := ZMod.algebra K p
    obtain ⟨N⟩ := exists_torusMark p K
    let e := iterated p i
    let v := (b s).left ≫ e.hom.left
    have : IsIntegral (F.obj (projectiveLine k)).left := ProjectiveLineFamily.integral k K
    obtain ⟨s',w,hw⟩ := lift_to_branch (fun j ↦ (N.branch j).left) N.cover v
    have fac : w ≫ (N.branch s' ≫ e.inv).left = (b s).left := by
      change w ≫ (N.branch s').left ≫ e.inv.left = _
      rw [← Category.assoc,hw]
      exact Category.assoc .. |>.trans ((b s).left ≫= ((Over.forget _).mapIso e).hom_inv_id) |>.trans (Category.comp_id _)
    change Picard.pull (b s).left L = 1
    rw [← fac,Picard.pull_comp_apply,(mem_balanced _).mp h _, map_one]
  · intro h
    apply (mem_balanced _).mpr
    intro v
    have : IsIntegral (projectiveLine K).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral K
    obtain ⟨s,w,hw⟩ := lift_to_branch (fun s ↦ (b s).left) cover v.left
    rw [← hw,Picard.pull_comp_apply]
    exact (congrArg (Picard.pull w) (h s)).trans (map_one _)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
