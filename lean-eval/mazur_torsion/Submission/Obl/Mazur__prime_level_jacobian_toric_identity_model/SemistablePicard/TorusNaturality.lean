import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.CoordinateChange
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.TorusMark
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open Submission.Lib.CurvePicard Picard
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
open LevelCrossings PicardExcision NodalPicard
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
attribute [local instance] TorusMark.closed
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    (M : TorusMark p k) {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (h : A →ₐ[k] B)
/-- Pull back a line class over the complete curve along a map of bases. -/
def TorusMark.pull : M.classes A →* M.classes B :=
  ((Picard.pull (fiber p k ◁ specMap h).left).comp (M.classes A).subtype).codRestrict _ fun L ↦ by
    apply (mem_relative _ _).mpr
    intro s
    change Picard.pull (familyBranch p k B (M.branch s)) (Picard.pull (fiber p k ◁ specMap h).left L.val) = 1
    rw [← pull_comp_apply,scalar_curve_square h (M.branch s),pull_comp_apply,(mem_relative _ _).mp L.prop s,map_one]
omit [CharP k p] [Algebra (ZMod p) k] in
theorem TorusMark.chart_change :
    familyNodeChart p k B M.sep M.chart ≫ (fiber p k ◁ specMap h).left =
      Spec.map (CommRingCat.ofHom (nodeChange h p M.P)) ≫ familyNodeChart p k A M.sep M.chart := by
  let j := specialMark ℤ k (inclusion p 0)
  change ((presentedChartIso B p M.P M.sep M.chart).hom ≫ _) ≫ _ = _ ≫ (presentedChartIso A p M.P M.sep M.chart).hom ≫ _
  rw [Category.assoc,scalar_curve_square h j,← Category.assoc,presentedChartIso_coefficients,Category.assoc]
variable [_root_.IsReduced A] [_root_.IsReduced B]
theorem TorusMark.restrict_natural (L : M.classes A) :
    (familyNodePicard p k B M.sep M.chart M.branch M.fac M.pre M.cover (M.pull h L)).val =
      CommRing.Pic.mapRingHom (nodeChange h p M.P)
        ((familyNodePicard p k A M.sep M.chart M.branch M.fac M.pre M.cover L).val) := by
  rw [M.restrict_val,M.restrict_val]
  change AffineFrames.specPicard _ (Picard.pull (familyNodeChart p k B M.sep M.chart)
    (Picard.pull (fiber p k ◁ specMap h).left L.val)) = _
  rw [← pull_comp_apply,M.chart_change,pull_comp_apply]
  exact AffineFrames.specPicard_natural (CommRingCat.ofHom (nodeChange h p M.P)) _
omit [Algebra k A] [Algebra k B] in
private theorem ratios_natural {ι : Type} (m : A →+* B) (a b : ι → A) (a' b' : ι → B)
    (ea : a' = m ∘ a) (eb : b' = m ∘ b)
    (hl : (nodeEvaluation a').comp (mapRingHom m) = (mapNodes m).comp (nodeEvaluation a))
    (hr : (nodeEvaluation b').comp (mapRingHom m) = (mapNodes m).comp (nodeEvaluation b))
    (ha : Function.Surjective (nodeEvaluation a)) (hb : Function.Surjective (nodeEvaluation b))
    (ha' : Function.Surjective (nodeEvaluation a')) (hb' : Function.Surjective (nodeEvaluation b'))
    (o : ι) (x : CommRing.relPic (gluedPair (nodeEvaluation a) (nodeEvaluation b)) (A[X]×A[X])) :
    reducedGluingTorus a' b' ha' hb' o (NodalPicard.relativePull hl hr ha hb ha' hb' x) =
      fun i ↦ Units.map m.toMonoidHom (reducedGluingTorus a b ha hb o x i) := by
  subst a' b'
  exact torus_natural m a b ha hb ha' hb' o x
/-- The geometric torus marking is natural for actual pullback on complete
curves, including nonflat maps between reduced bases. -/
theorem TorusMark.coordinates_natural (L : M.classes A) :
    M.coordinates B (M.pull h L) = fun i ↦ Units.map h.toRingHom.toMonoidHom (M.coordinates A L i) := by
  let a (i : nodeSet M.P) := i.val^p
  let b (i : nodeSet M.P) := i.val
  have hb : Function.Injective b := Subtype.val_injective
  have ha : Function.Injective a := (frobenius_inj k p).comp hb
  let H := nodeEvaluation_surjective (k := k) (ι := nodeSet M.P) (A := A)
  let H' := nodeEvaluation_surjective (k := k) (ι := nodeSet M.P) (A := B)
  let x := familyNodePicard p k A M.sep M.chart M.branch M.fac M.pre M.cover L
  let y := familyNodePicard p k B M.sep M.chart M.branch M.fac M.pre M.cover (M.pull h L)
  have eq : y = NodalPicard.relativePull (scalarEvaluation_natural h a) (scalarEvaluation_natural h b)
      (H a ha) (H b hb) (H' a ha) (H' b hb) x := Subtype.ext (M.restrict_natural h L)
  change reducedGluingTorus _ _ _ _ M.origin y = _
  rw [eq]
  exact ratios_natural h.toRingHom _ _ _ _ (funext fun i ↦ (h.commutes (a i)).symm)
    (funext fun i ↦ (h.commutes (b i)).symm) _ _ _ _ _ _ _ _
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
