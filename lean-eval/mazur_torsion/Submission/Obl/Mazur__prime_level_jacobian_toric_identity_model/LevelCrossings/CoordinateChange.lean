import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.FamilyCoordinates
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial TensorProduct
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five ScalarCover UniversalEqualizer
open NodalPicard PicardExcision
open scoped TensorProduct
noncomputable section
universe u
variable {k A B D : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (h : A →ₐ[k] B) [CommRing D] [Algebra k D]
private theorem scalar_whisker (R : Type u) [CommRing R] [Algebra k R] {U V : Over (Spec (.of k))} (j : U ⟶ V) :
    ((Over.pullback (Spec.algebraMap k R)).map j).left = (j ▷ affine k R).left := by
  simp only [Over.pullback_map_left,Over.whiskerRight_left,pullback.map,Category.comp_id,affine,Over.mk_hom]
theorem scalar_curve_square {U V : Over (Spec (.of k))} (j : U ⟶ V) :
    ((Over.pullback (Spec.algebraMap k B)).map j).left ≫ (V ◁ specMap h).left =
      (U ◁ specMap h).left ≫ ((Over.pullback (Spec.algebraMap k A)).map j).left := by
  rw [scalar_whisker,scalar_whisker]
  exact congrArg Over.Hom.left (whisker_exchange j (specMap h)).symm
private theorem tensor_fst (R : Type u) [CommRing R] [Algebra k R] :
    (tensorIso k R D).hom.left ≫ pullback.fst (affine k D).hom (affine k R).hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : D →ₐ[k] R ⊗[k] D).toRingHom) := by
  change ((pullbackSpecIso k R D).inv ≫ (pullbackSymmetry _ _).hom) ≫
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k D))) (Spec.map (CommRingCat.ofHom (algebraMap k R))) = _
  rw [Category.assoc,pullbackSymmetry_hom_comp_fst,pullbackSpecIso_inv_snd]
  rfl
private theorem tensor_snd (R : Type u) [CommRing R] [Algebra k R] :
    (tensorIso k R D).hom.left ≫ pullback.snd (affine k D).hom (affine k R).hom =
      Spec.algebraMap R (R ⊗[k] D) := (tensorIso k R D).hom.w
theorem tensorIso_coefficients :
    (tensorIso k B D).hom.left ≫ (affine k D ◁ specMap h).left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map h (AlgHom.id k D)).toRingHom) ≫
        (tensorIso k A D).hom.left := by
  apply pullback.hom_ext
  · rw [Category.assoc,Over.whiskerLeft_left_fst,Category.assoc,tensor_fst,tensor_fst,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (1 : B) ⊗ₜ[k] x = (Algebra.TensorProduct.map h (AlgHom.id k D)) ((1 : A) ⊗ₜ[k] x)
    rw [Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply]
  · rw [Category.assoc,Over.whiskerLeft_left_snd,← Category.assoc,tensor_snd,Category.assoc,tensor_snd]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
variable [IsAlgClosed k] (p : ℕ) (P : k[X]) (hP : P.Separable) (e : D ≃ₐ[k] polynomialGluing p P)
abbrev nodeChange : scalarNodeRing A p P →+* scalarNodeRing B p P :=
  pairMap (scalarEvaluation_natural h (fun i : nodeSet P ↦ i.val^p))
    (scalarEvaluation_natural h (fun i : nodeSet P ↦ i.val))
theorem presentedNodes_natural (x : A ⊗[k] D) :
    nodeChange h p P (presentedNodes A p P hP e x) =
      presentedNodes B p P hP e ((Algebra.TensorProduct.map h (AlgHom.id k D)) x) := by
  let F := (nodeChange h p P).comp (presentedNodes A p P hP e).toRingHom
  let G := (presentedNodes B p P hP e).toRingHom.comp (Algebra.TensorProduct.map h (AlgHom.id k D)).toRingHom
  change F x = G x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [F.map_add,G.map_add,hx,hy]
  | tmul c z => exact scalarNodes_natural h p P hP (c ⊗ₜ[k] e z)
theorem presentedChartIso_coefficients :
    (presentedChartIso B p P hP e).hom ≫ (affine k D ◁ specMap h).left =
      Spec.map (CommRingCat.ofHom (nodeChange h p P)) ≫ (presentedChartIso A p P hP e).hom := by
  change (Spec.map (CommRingCat.ofHom (presentedNodes B p P hP e).toRingHom) ≫ (tensorIso k B D).hom.left) ≫ _ =
    Spec.map _ ≫ Spec.map _ ≫ (tensorIso k A D).hom.left
  rw [Category.assoc,tensorIso_coefficients h,← Category.assoc,← Category.assoc]
  apply congrArg (· ≫ (tensorIso k A D).hom.left)
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun x ↦ (presentedNodes_natural h p P hP e x).symm)))
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
