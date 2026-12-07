import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.IntegralTranslations
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ClosedRepresentation
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj Opposite
open Submission.Lib.SplitToricReduction Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open NodalPicardFunctor IntegralTranslations
noncomputable section
private theorem universal_of_affine_tests {k : Type} [Field k] (A : Type) [CommRing A] [Algebra k A]
    [_root_.IsReduced A] (F : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat)
    (e : ∀ (B : Type) [CommRing B] [Algebra k B] [_root_.IsReduced B], F.obj (op (affine k B)) ≃ (affine k B ⟶ affine k A))
    (nat : ∀ {B C : Type} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
      [_root_.IsReduced B] [_root_.IsReduced C] (h : B →ₐ[k] C) (x : F.obj (op (affine k B))),
      e C (F.map (specMap h).op x) = specMap h ≫ e B x) :
    ∃ β : F.obj (op (affine k A)), ∀ (E : Type) [Field E] (v : Spec (.of E) ⟶ Spec (.of k)),
      Function.Surjective (fun x : Over.mk v ⟶ affine k A ↦ F.map x.op β) := by
  let β := (e A).symm (𝟙 _)
  refine ⟨β,?_⟩
  intro E _ v
  obtain ⟨v,rfl⟩ := Spec.map_surjective v
  let := v.hom.toAlgebra
  change Function.Surjective (fun x : affine k E ⟶ affine k A ↦ F.map x.op β)
  intro y
  let a := e E y
  let q := Spec.homEquivAlgHom (R := k) (A := A) (B := E)
  let h := q ⟨a.left,a.w⟩
  have ha : specMap h = a := Over.OverMorphism.ext (congrArg Subtype.val (q.symm_apply_apply _))
  refine ⟨specMap h,(e E).injective ?_⟩
  exact (nat h β).trans (by rw [show e A β = 𝟙 _ from (e A).apply_symm_apply _,Category.comp_id,ha])
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    (D : TorusMark p k) (b : D.BranchCriterion)
private def TorusMark.closedPointsEquiv (A : Type) [CommRing A] [Algebra k A] [_root_.IsReduced A] :
    (closedPicard p k).obj (op (affine k A)) ≃* (affine k A ⟶ (splitTorus k D.lattice).X) :=
  (MulEquiv.subgroupCongr (b A)).trans (D.points A)
private theorem TorusMark.closedPointsEquiv_natural {A B : Type} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [_root_.IsReduced A] [_root_.IsReduced B] (h : A →ₐ[k] B)
    (L : (closedPicard p k).obj (op (affine k A))) :
    D.closedPointsEquiv b B ((closedPicard p k).map (specMap h).op L) =
      specMap h ≫ D.closedPointsEquiv b A L := by
  change D.points B _ = specMap h ≫ D.points A _
  rw [← D.points_natural]
  exact congrArg (D.points B) (Subtype.ext rfl)
include b in
private theorem TorusMark.closedFamily :
    ∃ β : (closedPicard p k).obj (op (splitTorus k D.lattice).X),
      ∀ (E : Type) [Field E] (v : Spec (.of E) ⟶ Spec (.of k)),
      Function.Surjective (fun x : Over.mk v ⟶ (splitTorus k D.lattice).X ↦ (closedPicard p k).map x.op β) := by
  let A := AddMonoidAlgebra k D.lattice
  have := D.lattice_free
  have := D.lattice_finite
  have : IsDomain A := (SplitTorus.domain_and_trdeg k D.lattice).1
  exact universal_of_affine_tests A (closedPicard p k) (fun B _ _ _ ↦ (D.closedPointsEquiv b B).toEquiv)
    (fun h x ↦ D.closedPointsEquiv_natural b h x)
private theorem transport_family {S : Scheme} {F G : (Over S)ᵒᵖ ⥤ GrpCat} (e : F ≅ G)
    {T : Over S} (β : G.obj (op T)) {U : Over S}
    (h : Function.Surjective (fun x : U ⟶ T ↦ G.map x.op β)) :
    Function.Surjective (fun x : U ⟶ T ↦ F.map x.op (e.inv.app (op T) β)) := by
  intro y
  obtain ⟨x,hx⟩ := h (e.hom.app _ y)
  dsimp only at hx
  refine ⟨x,?_⟩
  exact (congr($(e.inv.naturality x.op) β)).symm.trans <|
    (congrArg (fun a ↦ e.inv.app _ a) hx).trans (congr($(e.hom_inv_id_app (op U)) y))
private def parametersOfFamily {R : Type} [CommRing R] [IsLocalRing R]
    (G : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat)
    (F : (Over (Spec (.of (IsLocalRing.ResidueField R))))ᵒᵖ ⥤ GrpCat)
    (e : (Over.map (residueMap R)).op ⋙ G ≅ F)
    (Z : Over (Spec (.of (IsLocalRing.ResidueField R)))) [LocallyOfFiniteType Z.hom] [IrreducibleSpace Z.left]
    (β : F.obj (op Z)) (h : ∀ (E : Type) [Field E] (v : Spec (.of E) ⟶ Spec (.of (IsLocalRing.ResidueField R))),
      Function.Surjective (fun x : Over.mk v ⟶ Z ↦ F.map x.op β)) : Parameters R G where
  space := Z
  ft := inferInstance
  irreducible := inferInstance
  value := e.inv.app _ β
  surj E _ _ v := transport_family e β (h E v)
variable [IsAlgClosed (closedField p)] [CharP (closedField p) p] [Algebra (ZMod p) (closedField p)]
def TorusMark.parameters (M : TorusMark p (closedField p)) (hb : M.BranchCriterion) :
    Parameters (wittRing p) (wittPicard p) := by
  classical
  let k := closedField p
  let T := splitTorus k M.lattice
  have := M.lattice_free
  have := M.lattice_finite
  have : IsDomain (AddMonoidAlgebra k M.lattice) := (SplitTorus.domain_and_trdeg k M.lattice).1
  have : SmoothOfRelativeDimension (Module.finrank ℤ M.lattice) T.X.hom := SplitTorus.smooth_dimension k M.lattice
  have : Smooth T.X.hom := SmoothOfRelativeDimension.smooth (Module.finrank ℤ M.lattice) _
  have : IrreducibleSpace T.X.left := inferInstanceAs (IrreducibleSpace (Spec (.of (AddMonoidAlgebra k M.lattice))))
  let h := M.closedFamily hb
  exact parametersOfFamily (wittPicard p) (closedPicard p k) (closedRepresentation p (closedMap p)) T.X
    h.choose h.choose_spec
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
