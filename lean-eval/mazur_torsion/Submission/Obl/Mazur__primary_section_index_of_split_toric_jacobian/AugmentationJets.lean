import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.AugmentationJets
open IsLocalRing
open scoped TensorProduct
noncomputable section
variable {R C : Type*} [CommRing R] [CommRing C] [Algebra R C] (a : C →ₐ[R] R)
private abbrev I := RingHom.ker a.toRingHom
private def difference : C →ₗ[R] I a :=
  (LinearMap.id - (Algebra.linearMap R C).comp a.toLinearMap).codRestrict ((I a).restrictScalars R)
    (fun x ↦ by change a (x - algebraMap R C (a x)) = 0; simp)
/-- The universal first-order displacement from an augmentation. -/
def firstOrder : C →ₗ[R] (I a).Cotangent :=
  ((I a).toCotangent.restrictScalars R).comp (difference a)
theorem firstOrder_surjective : Function.Surjective (firstOrder a) := by
  intro z
  obtain ⟨x,hx⟩ := (I a).toCotangent_surjective z
  have e : difference a x.val = x := Subtype.ext (by
    change x.val - algebraMap R C (a x.val) = _
    rw [show a x.val = 0 from x.prop, map_zero, sub_zero])
  exact ⟨x.val, (congrArg (I a).toCotangent e).trans hx⟩
theorem firstOrder_algebraMap (r : R) : firstOrder a (algebraMap R C r) = 0 := by
  have he : difference a (algebraMap R C r) = 0 := Subtype.ext (by
    change algebraMap R C r - algebraMap R C (a (algebraMap R C r)) = 0
    rw [a.commutes]; simp)
  exact (congrArg (I a).toCotangent he).trans (map_zero _)
theorem firstOrder_mul (x y : C) :
    firstOrder a (x*y) = a x • firstOrder a y + a y • firstOrder a x := by
  let f := (I a).toCotangent.restrictScalars R
  change f (difference a (x*y)) = a x • f (difference a y) + a y • f (difference a x)
  rw [← f.map_smul, ← f.map_smul, ← f.map_add]
  apply (I a).toCotangent_eq.mpr
  have he : (difference a (x*y)).val - (a x • difference a y + a y • difference a x).val =
      (difference a x).val * (difference a y).val := by
    change x*y - algebraMap R C (a (x*y)) -
      (a x • (y-algebraMap R C (a y)) + a y • (x-algebraMap R C (a x))) =
      (x-algebraMap R C (a x))*(y-algebraMap R C (a y))
    rw [map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]
    ring
  rw [he,pow_two]
  exact Ideal.mul_mem_mul (difference a x).prop (difference a y).prop
variable {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
/-- A linear functional on the cotangent ideal gives a lift of the augmentation. -/
def lift (d : (I a).Cotangent →ₗ[R] M) : C →ₐ[R] TrivSqZeroExt R M where
  toFun x := ⟨a x, d (firstOrder a x)⟩
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (by change d (firstOrder a (x+y)) = _ + _; rw [map_add, map_add])
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change d (firstOrder a (x*y)) = a x • d (firstOrder a y) + MulOpposite.op (a y) • d (firstOrder a x)
    rw [firstOrder_mul, map_add, d.map_smul, d.map_smul, op_smul_eq_smul])
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    rw [← show algebraMap R C 1 = 1 from map_one _, firstOrder_algebraMap, map_zero]; rfl)
  commutes' r := TrivSqZeroExt.ext (a.commutes r) (by rw [firstOrder_algebraMap, map_zero]; rfl)
theorem lift_fst (d : (I a).Cotangent →ₗ[R] M) : (TrivSqZeroExt.fstHom R R M).comp (lift a d) = a := rfl
variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R C]
local instance : Module Rᵐᵒᵖ (ResidueField R) :=
  Module.compHom (ResidueField R) (RingEquiv.toOpposite R).symm.toRingHom
local instance : IsCentralScalar R (ResidueField R) := ⟨fun _ _ ↦ rfl⟩
/-- If the augmentation has a unique first-order lift in the residue field,
then its augmentation ideal is idempotent. -/
theorem idempotent_of_unique_lift
    (hu : ∀ b : C →ₐ[R] TrivSqZeroExt R (ResidueField R),
      (TrivSqZeroExt.fstHom R R _).comp b = a →
      b = ((TrivSqZeroExt.inlAlgHom R R (ResidueField R))).comp a) :
    IsIdempotentElem (I a) := by
  have : Module.Finite R (I a) := Module.Finite.of_surjective
    (LinearMap.id : (I a).restrictScalars R →ₗ[R] I a) Function.surjective_id
  have : Module.Finite R ((I a).Cotangent) :=
    Module.Finite.of_surjective ((I a).toCotangent.restrictScalars R) (I a).toCotangent_surjective
  have hf : Subsingleton ((I a).Cotangent →ₗ[R] ResidueField R) := by
    apply subsingleton_of_forall_eq 0
    intro d
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := firstOrder_surjective a z
    exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (hu (lift a d) (lift_fst a d)) x)
  let e := LinearMap.liftBaseChangeEquiv (R := R) (M := (I a).Cotangent)
    (N := ResidueField R) (ResidueField R)
  have hd := e.toEquiv.subsingleton_congr.mp hf
  exact (I a).cotangent_subsingleton_iff.mp (subsingleton_tensorProduct.mp
    ((Module.subsingleton_dual_iff (ResidueField R)).mp hd))
variable {T U : Type*} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
omit [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R C] in
/-- An idempotent augmentation ideal makes any lift of the identity across
a square-zero thickening equal to the identity. -/
theorem eq_of_idempotent (hi : IsIdempotentElem (I a)) (q : T →ₐ[R] U)
    (hq : RingHom.ker q.toRingHom ^ 2 = ⊥) (f : C →ₐ[R] T)
    (hf : q.comp f = (Algebra.ofId R U).comp a) : f = (Algebra.ofId R T).comp a := by
  have hle : (I a).map f.toRingHom ≤ RingHom.ker q.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change q (f x) = 0
    rw [show q (f x) = algebraMap R U (a x) from DFunLike.congr_fun hf x,
      show a x = 0 from hx, map_zero]
  have hz : (I a).map f.toRingHom ≤ ⊥ := by
    calc
      _ = (I a).map f.toRingHom * (I a).map f.toRingHom := by rw [← Ideal.map_mul,hi.eq]
      _ ≤ _ := mul_le_mul' hle hle
      _ = ⊥ := (pow_two _).symm.trans hq
  ext x
  have hm := hz (Ideal.mem_map_of_mem f.toRingHom (difference a x).prop)
  change f (x - algebraMap R C (a x)) = 0 at hm
  rw [map_sub, f.commutes, sub_eq_zero] at hm
  exact hm
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.AugmentationJets
