import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ScalarNodes
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.RelativeBranches
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Limits Polynomial TensorProduct
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five ScalarCover UniversalEqualizer
open NodalPicard PicardExcision
open scoped TensorProduct
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [Algebra k A]
    (p : ℕ) (P : k[X]) (hP : P.Separable) {D : Type u} [CommRing D] [Algebra k D]
    (e : D ≃ₐ[k] polynomialGluing p P)
abbrev leftEvaluation := nodeEvaluation (fun i : nodeSet P ↦ algebraMap k A (i.val^p))
abbrev rightEvaluation := nodeEvaluation (fun i : nodeSet P ↦ algebraMap k A i.val)
abbrev scalarNodeRing := gluedPair (leftEvaluation A p P) (rightEvaluation A P)
def presentedNodes : (A ⊗[k] D) ≃+* scalarNodeRing A p P :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := A)) e).toRingEquiv.trans (scalarNodes A p P hP)
theorem coordinate_projection (s : Bool) :
    (polyEquivTensor' k A).symm.toRingHom.comp
      (baseMap A ((componentMap p P s).comp e.toAlgHom)).toRingHom =
      (branchProjection (leftEvaluation A p P) (rightEvaluation A P) s).comp
        (presentedNodes A p P hP e).toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul c z =>
    cases s
    · change (polyEquivTensor' k A).symm (c ⊗ₜ[k] (e z).val.1) =
        (scalarNodes A p P hP (c ⊗ₜ[k] e z)).val.1
      rw [coe_polyEquivTensor'_symm,polyEquivTensor_symm_apply_tmul_eq_smul,Polynomial.smul_eq_C_mul,scalarNodes_tmul]
    · change (polyEquivTensor' k A).symm (c ⊗ₜ[k] (e z).val.2) =
        (scalarNodes A p P hP (c ⊗ₜ[k] e z)).val.2
      rw [coe_polyEquivTensor'_symm,polyEquivTensor_symm_apply_tmul_eq_smul,Polynomial.smul_eq_C_mul,scalarNodes_tmul]
def presentedChartIso :
    Spec (.of (scalarNodeRing A p P)) ≅ ((Over.pullback (Spec.algebraMap k A)).obj (affine k D)).left :=
  Scheme.Spec.mapIso (presentedNodes A p P hP e).toCommRingCatIso.op ≪≫ (Over.forget _).mapIso (tensorIso k A D)
/-- The marked square of actual base-changed affine schemes. -/
theorem projected_square (s : Bool) :
    (scalarLineIso k A).hom.left ≫
      ((Over.pullback (Spec.algebraMap k A)).map (specMap ((componentMap p P s).comp e.toAlgHom))).left =
    Spec.map (CommRingCat.ofHom (branchProjection (leftEvaluation A p P) (rightEvaluation A P) s)) ≫
      (presentedChartIso A p P hP e).hom := by
  let φ := (componentMap p P s).comp e.toAlgHom
  let F := Over.pullback (Spec.algebraMap k A)
  have H := congrArg (fun t ↦ Over.Hom.left t) (tensorIso_natural A φ)
  simp only [Over.comp_left] at H
  change (Spec.map (CommRingCat.ofHom (polyEquivTensor' k A).symm.toRingHom) ≫ (tensorIso k A k[X]).hom.left) ≫
    (F.map (specMap φ)).left = Spec.map _ ≫ Spec.map _ ≫ (tensorIso k A D).hom.left
  rw [Category.assoc,H,← Category.assoc,← Category.assoc]
  apply congrArg (· ≫ (tensorIso k A D).hom.left)
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (coordinate_projection A p P hP e s))
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
