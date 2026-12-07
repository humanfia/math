import Mathlib.RingTheory.PicardGroup
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open CommRing TensorProduct
open scoped TensorProduct
noncomputable section
/-- If a map sends a framed line and its inverse into a second pair of inverse
lines, the second line is exactly the base change of the first. -/
theorem frame_baseChange {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
    [FaithfulSMul R A] [FaithfulSMul S B] (f : A →ₐ[R] B)
    (I : (Submodule R A)ˣ) (J : (Submodule S B)ˣ)
    (hi : ∀ x ∈ I.val, f x ∈ J.val) (hi' : ∀ x ∈ I.inv, f x ∈ J.inv) :
    Pic.mapAlgebra R S (Submodule.unitsToPic R A I) = Submodule.unitsToPic S B J := by
  let g : I →ₗ[R] J := (f.toLinearMap.comp I.val.subtype).codRestrict
    (J.val.restrictScalars R) fun x ↦ hi x.val x.property
  let u := g.liftBaseChange S
  have surj : Function.Surjective u := by
    intro b
    have one : (1:A) ∈ I.val * I.inv := I.val_inv ▸ Submodule.mem_one.mpr ⟨1,map_one _⟩
    have aux {a : A} (h : a ∈ I.val * I.inv) : ∃ w, (u w).val = b.val * f a := by
      refine Submodule.mul_induction_on (C := fun a ↦ ∃ w, (u w).val = b.val * f a) h ?_ ?_
      · intro x hx y hy
        have h : b.val * f y ∈ (1 : Submodule S B) := by
          rw [← J.val_inv]
          exact Submodule.mul_mem_mul b.property (hi' y hy)
        obtain ⟨s,hs⟩ := Submodule.mem_one.mp h
        refine ⟨s ⊗ₜ[R] (⟨x,hx⟩ : I.val),?_⟩
        rw [show u = g.liftBaseChange S from rfl,LinearMap.liftBaseChange_tmul,Submodule.coe_smul,Algebra.smul_def]
        change algebraMap S B s * f x = b.val * f (x*y)
        rw [hs,map_mul]
        ring
      · intro x y hx hy
        obtain ⟨v,hv⟩ := hx
        obtain ⟨w,hw⟩ := hy
        refine ⟨v+w,?_⟩
        rw [u.map_add,Submodule.coe_add,hv,hw,map_add,mul_add]
    obtain ⟨w,hw⟩ := aux one
    exact ⟨w,Subtype.ext (by simpa only [map_one,mul_one] using hw)⟩
  apply Pic.mk_eq_mk_iff.mpr
  exact ⟨AlgebraTensorModule.congr (.refl S S) (Submodule.unitsToPicEquiv I) ≪≫ₗ
    LinearEquiv.ofBijective u (Module.Invertible.bijective_of_surjective surj)⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
