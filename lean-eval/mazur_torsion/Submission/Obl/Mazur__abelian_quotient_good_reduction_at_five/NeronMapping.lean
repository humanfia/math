import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.MappingModel
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open Submission.Lib.PointedAlbanese Submission.Lib.GroupHomExtension
universe u
private theorem smooth_tensor {S : Scheme.{u}} (X Y : Over S) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by rw [Over.tensorObj_hom]; infer_instance
/-- Unit, multiplication and inversion on a flat separated model satisfy the
group axioms as soon as their generic values do. -/
theorem group_of_generic_operations {S T : Scheme.{u}} (i : T ⟶ S)
    [IsSchemeTheoreticallyDominant i] [QuasiCompact i] {D : Grp (Over T)} (A : Over S)
    [Flat A.hom] [IsSeparated A.hom] (e : (Over.pullback i).obj A ≅ D.X)
    (o : 𝟙_ _ ⟶ A) (m : A ⊗ A ⟶ A) (v : A ⟶ A)
    (ho : (Over.pullback i).map o ≫ e.hom = 1)
    (hm : (Over.pullback i).map m ≫ e.hom =
      ((Over.pullback i).map (fst A A) ≫ e.hom) * ((Over.pullback i).map (snd A A) ≫ e.hom))
    (hv : (Over.pullback i).map v ≫ e.hom = ((Over.pullback i).map (𝟙 A) ≫ e.hom)⁻¹) :
    ∃ _ : GrpObj A, ∃ g : (Over.pullback i).mapGrp.obj (Grp.mk A) ≅ D, g.hom.hom.hom = e.hom := by
  let F := Over.pullback i
  let val {W : Over S} (a : W ⟶ A) := F.map a ≫ e.hom
  have vcomp {V W : Over S} (t : V ⟶ W) (a : W ⟶ A) : val (t ≫ a) = F.map t ≫ val a := by
    simp [val, F]
  have vinj {W : Over S} [Flat W.hom] {a b : W ⟶ A} (h : val a = val b) : a = b :=
    base_change_hom_injective i ((cancel_mono e.hom).mp h)
  have flatTensor (X Y : Over S) [Flat X.hom] [Flat Y.hom] : Flat (X ⊗ Y).hom := by
    rw [Over.tensorObj_hom]; infer_instance
  have : Flat (𝟙_ (Over S)).hom := inferInstanceAs (Flat (𝟙 S))
  have := flatTensor A A
  have := flatTensor (A ⊗ A) A
  have := flatTensor (𝟙_ _) A
  have := flatTensor A (𝟙_ _)
  change val o = 1 at ho
  change val m = val (fst A A) * val (snd A A) at hm
  change val v = (val (𝟙 A))⁻¹ at hv
  have oneVal {W : Over S} (t : W ⟶ 𝟙_ _) : val (t ≫ o) = 1 := by
    rw [vcomp, ho, comp_one]
  have mulVal {W : Over S} (t : W ⟶ A ⊗ A) :
      val (t ≫ m) = val (t ≫ fst A A) * val (t ≫ snd A A) := by
    rw [vcomp, hm, comp_mul, ← vcomp, ← vcomp]
  let : GrpObj A := {
    one := o
    mul := m
    inv := v
    one_mul := by
      apply vinj
      simp only [mulVal, whiskerRight_fst, whiskerRight_snd, oneVal, _root_.one_mul, leftUnitor_hom]
    mul_one := by
      apply vinj
      simp only [mulVal, whiskerLeft_fst, whiskerLeft_snd, oneVal, _root_.mul_one, rightUnitor_hom]
    mul_assoc := by
      apply vinj
      rw [← Category.assoc (α_ A A A).hom]
      rw [mulVal, mulVal]
      simp only [whiskerRight_fst, whiskerRight_snd, Category.assoc, whiskerLeft_fst,
        whiskerLeft_snd, associator_hom_fst]
      rw [← Category.assoc (α_ A A A).hom (snd A (A ⊗ A)) m, mulVal, mulVal]
      simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd, _root_.mul_assoc]
    left_inv := by
      apply vinj
      simp only [mulVal, lift_fst, lift_snd, hv, inv_mul_cancel, oneVal]
    right_inv := by
      apply vinj
      simp only [mulVal, lift_fst, lift_snd, hv, mul_inv_cancel, oneVal] }
  have one_hom : η[F.obj A] ≫ e.hom = η[D.X] := by
    change (Functor.LaxMonoidal.ε F ≫ F.map o) ≫ e.hom = _
    rw [Category.assoc, show F.map o ≫ e.hom = 1 from ho, comp_one, one_eq_one]
  have mul_hom : μ[F.obj A] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[D.X] := by
    change (Functor.LaxMonoidal.μ F A A ≫ F.map m) ≫ e.hom = _
    rw [Category.assoc, show F.map m ≫ e.hom = val (fst A A) * val (snd A A) from hm,
      comp_mul, MonObj.mul_eq_mul D.X, comp_mul]
    simp [val, F]
  exact ⟨inferInstance, Grp.mkIso e one_hom mul_hom, rfl⟩
/-- A smooth separated model with the extension property for smooth test schemes
inherits the group law of its generic fiber. -/
theorem group_of_mapping_property {S T : Scheme.{u}} (i : T ⟶ S)
    [IsSchemeTheoreticallyDominant i] [QuasiCompact i] {D : Grp (Over T)} (A : Over S)
    [Smooth A.hom] [IsSeparated A.hom] (e : (Over.pullback i).obj A ≅ D.X)
    (extend : ∀ (W : Over S), Smooth W.hom → ∀ g : (Over.pullback i).obj W ⟶ D.X,
      ∃ g' : W ⟶ A, (Over.pullback i).map g' ≫ e.hom = g) :
    ∃ _ : GrpObj A, ∃ g : (Over.pullback i).mapGrp.obj (Grp.mk A) ≅ D, g.hom.hom.hom = e.hom := by
  let F := Over.pullback i
  let val {W : Over S} (a : W ⟶ A) := F.map a ≫ e.hom
  have s₁ : Smooth (𝟙_ (Over S)).hom := inferInstanceAs (Smooth (𝟙 S))
  obtain ⟨o, ho : val o = 1⟩ := extend _ s₁ 1
  obtain ⟨m, hm : val m = val (fst A A) * val (snd A A)⟩ := extend _ (smooth_tensor A A) _
  obtain ⟨v, hv : val v = (val (𝟙 A))⁻¹⟩ := extend A ‹_› _
  exact group_of_generic_operations i A e o m v ho hm hv
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
