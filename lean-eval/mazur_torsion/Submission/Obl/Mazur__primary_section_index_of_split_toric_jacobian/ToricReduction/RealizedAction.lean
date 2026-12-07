import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.MarkedModel
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusComponent
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ToricSections
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.RealizedAction
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient Submission.Lib.GeometricDivisors
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AbelianScheme.commutative Submission.Lib.SplitToricReduction.Model.commutative Submission.Lib.SplitToricReduction.Model.qc Submission.Lib.SplitToricReduction.Model.smooth
variable {A B : AbelianScheme baseQ}
theorem hom_ext {f g : A.group.X ⟶ B.group.X} (h : ∀ x : Points A.group.X, x ≫ f = x ≫ g) : f = g := by
  have := A.smooth
  have := B.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  exact Submission.Lib.GeometricDivisorDescent.hom_ext_on_points h
variable {C : Type*} [CommRing C] (ρ : C →+* AddMonoid.End (geometricGroup A))
    (v : C → (A.group ⟶ A.group)) (hv : ∀ t, ρ t = onPoints (v t))
include hv in
theorem one : v 1 = 𝟙 _ := by
  apply Grp.hom_ext
  apply hom_ext
  intro x
  have h := DFunLike.congr_fun (hv 1).symm (Additive.ofMul x)
  rw [map_one] at h
  exact h.trans (Category.comp_id x).symm
include hv in
theorem mul (t s : C) : v (t*s) = v t ≫ v s := by
  apply Grp.hom_ext
  apply hom_ext
  intro x
  change x ≫ _ = x ≫ (v t).hom.hom ≫ (v s).hom.hom
  rw [← Category.assoc]
  have h := DFunLike.congr_fun (hv (t*s)).symm (Additive.ofMul x)
  apply h.trans
  rw [mul_comm t s,map_mul]
  exact (congrArg (ρ s) (DFunLike.congr_fun (hv t) _)).trans (DFunLike.congr_fun (hv s) _)
include hv in
theorem zero_of (t : C) (ht : ρ t = 0) : (v t).hom.hom = 1 := by
  apply hom_ext
  intro x
  rw [comp_one]
  exact DFunLike.congr_fun ((hv t).symm.trans ht) x
include hv in
theorem add (s t : C) : (v (s+t)).hom.hom = (v s).hom.hom * (v t).hom.hom := by
  apply hom_ext
  intro x
  rw [comp_mul]
  exact (DFunLike.congr_fun (hv _).symm (Additive.ofMul x)).trans (by
    rw [map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun (hv s) _) (DFunLike.congr_fun (hv t) _))
variable {R F : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Field F] [CharZero F] [Algebra R F]
    [IsFractionRing R F] (N : MarkedModel R F A)
    {L : Type} [AddCommGroup L] (T : TorusComponent ((Over.pullback (toResidue R)).mapGrp.obj N.group) L)
/-- The action of one rational endomorphism on integral torus characters. -/
abbrev operator (f : A.group ⟶ A.group) : Module.End ℤ L :=
  (T.onCharacters ((Over.pullback (toResidue R)).mapGrp.map (N.extendEnd f))).toIntLinearMap
theorem operator_id : operator N T (𝟙 A.group) = 1 := by
  change (T.onCharacters ((Over.pullback (toResidue R)).mapGrp.map _)).toIntLinearMap = _
  rw [N.extendEnd_id,(Over.pullback (toResidue R)).mapGrp.map_id,T.onCharacters_id]
  rfl
theorem operator_zero (f : A.group ⟶ A.group) (h : f.hom.hom = 1) : operator N T f = 0 := by
  change (operator N T f).toAddMonoidHom.toIntLinearMap = (0 : L →+ L).toIntLinearMap
  apply congrArg AddMonoidHom.toIntLinearMap
  apply T.onCharacters_zero
  change (Over.pullback (toResidue R)).map (N.extendEnd f).hom.hom = 1
  rw [N.extendEnd_zero _ h,Functor.map_one]
theorem operator_add (f g h : A.group ⟶ A.group) (he : h.hom.hom = f.hom.hom * g.hom.hom) :
    operator N T h = operator N T f + operator N T g := by
  change (operator N T h).toAddMonoidHom.toIntLinearMap =
    ((operator N T f).toAddMonoidHom + (operator N T g).toAddMonoidHom).toIntLinearMap
  apply congrArg AddMonoidHom.toIntLinearMap
  apply T.onCharacters_add
  change (Over.pullback (toResidue R)).map _ = (Over.pullback (toResidue R)).map _ * (Over.pullback (toResidue R)).map _
  rw [N.extendEnd_add _ _ _ he,Functor.map_mul]
theorem operator_power (m : ℕ) : operator N T ((𝟙 A.group : _ ⟶ _)^m) = (m : Module.End ℤ L) := by
  induction m with
  | zero => rw [pow_zero,Nat.cast_zero]; exact operator_zero N T _ rfl
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,operator_add N T ((𝟙 A.group : _ ⟶ _)^n) (𝟙 A.group) _ rfl,ih,operator_id]
/-- A realized commutative ring action specializes contravariantly to a ring action on the lattice. -/
def characters : C →+* Module.End ℤ L where
  toFun t := operator N T (v t)
  map_one' := by rw [one ρ v hv,operator_id]
  map_mul' t s := by
    change (T.onCharacters ((Over.pullback (toResidue R)).mapGrp.map _)).toIntLinearMap = _
    rw [mul ρ v hv,N.extendEnd_comp,Functor.map_comp,T.onCharacters_comp]
    rfl
  map_zero' := operator_zero N T _ (zero_of ρ v hv 0 ρ.map_zero)
  map_add' t s := operator_add N T _ _ _ (add ρ v hv t s)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.RealizedAction
