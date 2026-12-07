import Submission.Lib.GroupHomExtension.Descent
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {S T : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
/-- Operations on a flat separated model satisfy the commutative group laws if their
composites with a generically monomorphic map are the operations of the ambient group. -/
theorem group_of_lifted_operations (i : T ⟶ S) [IsSchemeTheoreticallyDominant i] [QuasiCompact i]
    {N A : Over S} [Flat N.hom] [IsSeparated N.hom] [GrpObj A] [IsCommMonObj A]
    (m : N ⟶ A) [Mono ((Over.pullback i).map m)]
    (u : 𝟙_ (Over S) ⟶ N) (op : N ⊗ N ⟶ N) (iv : N ⟶ N)
    (hu : u ≫ m = η[A]) (hm : op ≫ m = (m ⊗ₘ m) ≫ μ[A]) (hi : iv ≫ m = m ≫ ι[A]) :
    ∃ _ : GrpObj N, IsCommMonObj N ∧ IsMonHom m := by
  have detect {W : Over S} [Flat W.hom] {a b : W ⟶ N} (h : a ≫ m = b ≫ m) : a = b := by
    apply Lib.GroupHomExtension.base_change_hom_injective i
    apply (cancel_mono ((Over.pullback i).map m)).mp
    simpa only [← Functor.map_comp] using congrArg ((Over.pullback i).map) h
  have : Flat (𝟙_ (Over S)).hom := inferInstanceAs (Flat (𝟙 S))
  have flatTensor (X Y : Over S) [Flat X.hom] [Flat Y.hom] : Flat (X ⊗ Y).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have := flatTensor (𝟙_ _) N
  have := flatTensor N (𝟙_ _)
  have := flatTensor N N
  have := flatTensor (N ⊗ N) N
  have hop : op ≫ m = (fst N N ≫ m) * (snd N N ≫ m) := by
    simp [hm, mul_eq_mul, comp_mul]
  let grp : GrpObj N := {
    one := u
    mul := op
    inv := iv
    one_mul := by
      apply detect
      simp [Category.assoc, hop, comp_mul, hu, one_eq_one, leftUnitor_hom]
    mul_one := by
      apply detect
      simp [Category.assoc, hop, comp_mul, hu, one_eq_one, rightUnitor_hom]
    mul_assoc := by
      apply detect
      simp [Category.assoc, hop, comp_mul, _root_.mul_assoc]
    left_inv := by
      apply detect
      simp [Category.assoc, hop, comp_mul, hi, GrpObj.inv_eq_inv, hu, one_eq_one, GrpObj.comp_inv]
    right_inv := by
      apply detect
      simp [Category.assoc, hop, comp_mul, hi, GrpObj.inv_eq_inv, hu, one_eq_one, GrpObj.comp_inv] }
  let := grp
  refine ⟨grp, ⟨?_⟩, ⟨hu, hm⟩⟩
  change (β_ N N).hom ≫ op = op
  apply detect
  simp [Category.assoc, hop, comp_mul, mul_comm]
/-- The lifting property for a test scheme against a generic inclusion and its model. -/
def HasModelLift (i : T ⟶ S) {P : Over T} {N A : Over S} (m : N ⟶ A)
    (j : P ⟶ (Over.pullback i).obj A) (W : Over S) : Prop :=
  ∀ (a : (Over.pullback i).obj W ⟶ P) (b : W ⟶ A),
    a ≫ j = (Over.pullback i).map b → ∃ f : W ⟶ N, f ≫ m = b
/-- A model of a generic subgroup is a commutative group if compatible maps from the
unit, the model, and its square lift. The specified generic isomorphism preserves the law. -/
theorem group_of_model_lifts (i : T ⟶ S) [IsSchemeTheoreticallyDominant i] [QuasiCompact i]
    {N A : Over S} [Flat N.hom] [IsSeparated N.hom] [GrpObj A] [IsCommMonObj A]
    {P : Over T} [GrpObj P] (m : N ⟶ A) (j : P ⟶ (Over.pullback i).obj A) [Mono j] [IsMonHom j]
    (e : P ≅ (Over.pullback i).obj N) (he : e.hom ≫ (Over.pullback i).map m = j)
    (h₁ : HasModelLift i m j (𝟙_ _)) (h₂ : HasModelLift i m j (N ⊗ N))
    (h₃ : HasModelLift i m j N) :
    ∃ _ : GrpObj N, IsCommMonObj N ∧ IsMonHom m ∧ IsMonHom e.hom := by
  let F := Over.pullback i
  change e.hom ≫ F.map m = j at he
  have he' : e.inv ≫ j = F.map m := by rw [← he, Iso.inv_hom_id_assoc]
  have : Mono (F.map m) := he' ▸ inferInstanceAs (Mono (e.inv ≫ j))
  obtain ⟨u, hu⟩ := h₁ 1 η[A] (by simp [one_eq_one])
  let x := F.map (fst N N) ≫ e.inv
  let y := F.map (snd N N) ≫ e.inv
  obtain ⟨op, hop⟩ := h₂ (x * y) ((m ⊗ₘ m) ≫ μ[A]) (by
    simp [x, y, mul_comp, mul_eq_mul, comp_mul, Functor.map_mul, he', F])
  obtain ⟨iv, hiv⟩ := h₃ (e.inv)⁻¹ (m ≫ ι[A]) (by
    simp [GrpObj.inv_comp, GrpObj.inv_eq_inv, GrpObj.comp_inv, he', F])
  obtain ⟨g, hc, hm⟩ := group_of_lifted_operations i m u op iv hu hop hiv
  let := g
  refine ⟨g, hc, hm, ⟨?_, ?_⟩⟩
  · apply (cancel_mono (F.map m)).mp
    simp only [Category.assoc, he, IsMonHom.one_hom]
  · apply (cancel_mono (F.map m)).mp
    simp only [Category.assoc, he, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
/-- A flat, locally finitely presented group scheme with geometrically reduced fibers is smooth. -/
theorem smooth_group_of_geometricallyReduced (N : Over S) [GrpObj N]
    [Flat N.hom] [LocallyOfFinitePresentation N.hom] [GeometricallyReduced N.hom] : Smooth N.hom := by
  apply Smooth.of_smooth_fiberToSpecResidueField
  intro s
  let i := S.fromSpecResidueField s
  let F := Over.pullback i
  let : GrpObj (F.obj N) := F.grpObjObj
  have : LocallyOfFiniteType (F.obj N).hom := inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd N.hom i))
  have : GeometricallyReduced (F.obj N).hom := inferInstanceAs (GeometricallyReduced (Limits.pullback.snd N.hom i))
  let : GrpObj (Over.mk (F.obj N).hom) := inferInstanceAs (GrpObj (F.obj N))
  exact smooth_of_grpObj (F.obj N).hom
end
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
