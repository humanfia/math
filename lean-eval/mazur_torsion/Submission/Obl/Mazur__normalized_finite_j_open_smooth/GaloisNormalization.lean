import Submission.Obl.Mazur__normalized_finite_j_open_smooth.TameQuotient
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open scoped TensorProduct
noncomputable section
variable (P L M : Type*) [CommRing P] [Field L] [Field M]
  [Algebra P L] [Algebra P M] [Algebra L M] [IsScalarTower P L M]
/-- Galois automorphisms act on the integral elements over the original base. -/
def integralAction : Gal(M/L) →* (integralClosure P M ≃ₐ[P] integralClosure P M) where
  toFun g := (g.restrictScalars P).mapIntegralClosure
  map_one' := AlgEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ rfl
/-- Base change by an arbitrary algebra preserves normality and reducedness of
the invariant fibers if the generic Galois group has invertible order. -/
theorem reduced_normal_of_tame_normalization (R k : Type*) [CommRing R] [CommRing k] [Algebra R k]
    [Algebra R P] [Algebra R (integralClosure P L)] [Algebra R (integralClosure P M)]
    [IsScalarTower R P (integralClosure P L)] [IsScalarTower R P (integralClosure P M)]
    [IsGalois L M] [FiniteDimensional L M] (hG : IsUnit (Nat.card Gal(M/L) : R))
    [IsReduced (k ⊗[R] (integralClosure P M))] [IsIntegrallyClosed (k ⊗[R] (integralClosure P M))] :
    IsReduced (k ⊗[R] (integralClosure P L)) ∧ IsIntegrallyClosed (k ⊗[R] (integralClosure P L)) := by
  let G := Gal(M/L)
  let A := integralClosure P M
  let := Fintype.ofFinite G
  let := (show IsUnit (Fintype.card G : R) by simpa only [Nat.card_eq_fintype_card] using hG).invertible
  let := MulSemiringAction.compHom A (integralAction P L M)
  have : SMulCommClass G R A := ⟨fun g r a ↦ ((integralAction P L M g).restrictScalars R).toLinearEquiv.map_smul r a⟩
  let f : integralClosure P L →ₐ[P] A :=
    ((IsScalarTower.toAlgHom P L M).comp (integralClosure P L).val).codRestrict A
      (fun x ↦ x.property.map (IsScalarTower.toAlgHom P L M))
  let i : integralClosure P L →ₐ[R] FixedPoints.subalgebra R A G :=
    (f.restrictScalars R).codRestrict _ fun x g ↦ Subtype.ext (g.commutes x.val)
  have hi : Function.Bijective i := by
    constructor
    · intro x y h
      exact Subtype.ext ((algebraMap L M).injective (congrArg (fun a : FixedPoints.subalgebra R A G ↦ a.val.val) h))
    · intro x
      obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (E := M) x.val.val).2
        (fun g ↦ congrArg Subtype.val (x.property g))
      have hy' : IsIntegral P y := (isIntegral_algHom_iff (IsScalarTower.toAlgHom P L M)
        (algebraMap L M).injective).mp (hy ▸ x.val.property)
      exact ⟨⟨y, hy'⟩, Subtype.ext (Subtype.ext hy)⟩
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := k)) (AlgEquiv.ofBijective i hi)
  have := isIntegrallyClosed_invariantBaseChange R G A k
  exact ⟨isReduced_of_injective ((invariantBaseChange R G A k).comp e.toAlgHom)
      ((invariantBaseChange_injective R G A k).comp e.injective),
    IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
