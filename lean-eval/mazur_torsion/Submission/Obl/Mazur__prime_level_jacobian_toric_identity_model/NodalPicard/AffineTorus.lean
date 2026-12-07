import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.FrameNaturality
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.AffinePicard
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.NormalSchemes
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open AlgebraicGeometry CategoryTheory TensorProduct CommRing Polynomial
open Submission.Lib.CurvePicard
open scoped TensorProduct
noncomputable section
universe u
/-- The product proof is adapted from o035/x0177's ProductPicard.lean. -/
private theorem picard_product (S T : Type u) [CommRing S] [CommRing T]
    [Subsingleton (Pic S)] [Subsingleton (Pic T)] : Subsingleton (Pic (S×T)) := by
  apply Pic.subsingleton_iff.mpr
  intro M _ _ _
  let R := S×T
  let := (RingHom.fst S T).toAlgebra
  let := (RingHom.snd S T).toAlgebra
  obtain ⟨a⟩ : Nonempty ((S ⊗[R] M) ≃ₗ[S] S) := Module.Invertible.free_iff_linearEquiv.mp inferInstance
  obtain ⟨b⟩ : Nonempty ((T ⊗[R] M) ≃ₗ[T] T) := Module.Invertible.free_iff_linearEquiv.mp inferInstance
  let e := (TensorProduct.lid R M).symm ≪≫ₗ TensorProduct.prodLeft R R S T M ≪≫ₗ
    (a.restrictScalars R).prodCongr (b.restrictScalars R)
  exact Module.Free.of_equiv (show R ≃ₗ[R] M from e.symm)
variable {k ι : Type u} [Field k] (a b : ι → k)
abbrev nodeRing := gluedPair (nodeEvaluation a) (nodeEvaluation b)
private def scalars : k →+* nodeRing a b :=
  (C.prod C).codRestrict (nodeRing a b) fun r ↦ funext fun i => by
    change (C r).eval (a i) = (C r).eval (b i)
    rw [eval_C,eval_C]
/-- Every line bundle on the nodal affine curve over a field is trivial
on the two polynomial branches. -/
def affineTorus [Finite ι] (ha : Function.Injective a) (hb : Function.Injective b) (o : ι) :
    Pic (nodeRing a b) ≃* ({j : ι // j ≠ o} → kˣ) := by
  have : Subsingleton (Pic (k[X]×k[X])) := picard_product .. 
  have H := relPic_eq_top (nodeRing a b) (k[X]×k[X])
  exact (Subgroup.topEquiv.symm.trans (.subgroupCongr H.symm)).trans
    (reducedGluingTorus a b (nodeEvaluation_surjective (A := k) a ha)
      (nodeEvaluation_surjective (A := k) b hb) o)
def picardIso {X Y : Scheme.{u}} (e : X ≅ Y) : Picard.Group X ≃* Picard.Group Y where
  toFun := Picard.pull e.inv
  invFun := Picard.pull e.hom
  map_mul' := map_mul _
  left_inv x := by rw [←Picard.pull_comp_apply,e.hom_inv_id,Picard.pull_id_apply]
  right_inv x := by rw [←Picard.pull_comp_apply,e.inv_hom_id,Picard.pull_id_apply]
variable {X : Scheme.{u}} (U : X.Opens)
    (E : U.toScheme ≅ Spec (.of (nodeRing a b)))
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
