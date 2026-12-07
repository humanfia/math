-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, GluingBaseChange.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.GluedModules
import Mathlib
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open Polynomial TensorProduct
open scoped Polynomial TensorProduct
noncomputable section
section Ring
variable {k : Type*} [CommRing k]
def polynomialGluing (n : ℕ) (Q : k[X]) : Subalgebra k (k[X]×k[X]) :=
  let q := Ideal.Quotient.mk (Ideal.span {Q})
  { gluedPair (q.comp (compRingHom (X^n))) q with
    algebraMap_mem' := fun c => by
      change q ((C c).comp (X^n)) = q (C c)
      rw [C_comp] }
theorem mem_polynomialGluing (n : ℕ) (Q : k[X]) (z : k[X]×k[X]) :
    z ∈ polynomialGluing n Q ↔ Q ∣ z.2 - z.1.comp (X^n) := by
  change Ideal.Quotient.mk _ (z.1.comp (X^n)) = Ideal.Quotient.mk _ z.2 ↔ _
  rw [eq_comm,Ideal.Quotient.eq,Ideal.mem_span_singleton]
end Ring
variable {k : Type*} [Field k] (l : Type*) [CommRing l] [Algebra k l]
private def extendPair (A : Subalgebra k (k[X]×k[X])) : l ⊗[k] A →ₐ[l] l[X]×l[X] :=
  let e := (polyEquivTensor' k l).symm
  ((Algebra.TensorProduct.prodRight k l l k[X] k[X]).trans (e.prodCongr e)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id l l) A.val)
private theorem extendPair_tmul (A : Subalgebra k (k[X]×k[X])) (c : l) (z : A) :
    extendPair l A (c ⊗ₜ[k] z) =
      (C c*z.val.1.map (algebraMap k l),C c*z.val.2.map (algebraMap k l)) := by
  let e := (polyEquivTensor' k l).symm
  change (e.prodCongr e) ((Algebra.TensorProduct.prodRight k l l k[X] k[X])
    ((Algebra.TensorProduct.map (AlgHom.id l l) A.val) (c ⊗ₜ[k] z))) = _
  rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.prodRight_tmul]
  apply Prod.ext
  · change (polyEquivTensor' k l).symm (c ⊗ₜ[k] z.val.1) = _
    rw [coe_polyEquivTensor'_symm,polyEquivTensor_symm_apply_tmul_eq_smul,Polynomial.smul_eq_C_mul]
  · change (polyEquivTensor' k l).symm (c ⊗ₜ[k] z.val.2) = _
    rw [coe_polyEquivTensor'_symm,polyEquivTensor_symm_apply_tmul_eq_smul,Polynomial.smul_eq_C_mul]
private theorem extendPair_injective (A : Subalgebra k (k[X]×k[X])) :
    Function.Injective (extendPair l A) := by
  let e := (polyEquivTensor' k l).symm
  apply ((Algebra.TensorProduct.prodRight k l l k[X] k[X]).trans (e.prodCongr e)).injective.comp
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := l) A.val.toLinearMap Subtype.val_injective
/-- The polynomial divisibility presentation of the two components commutes
with arbitrary extension of scalars from the coefficient field. -/
def polynomialGluing_baseChange (n : ℕ) (Q : k[X]) :
    l ⊗[k] (polynomialGluing n Q) ≃ₐ[l] polynomialGluing n (Q.map (algebraMap k l)) := by
  let r := algebraMap k l
  let A := polynomialGluing n Q
  let P := Q.map r
  let B := polynomialGluing n P
  let F := extendPair l A
  have hF (x : l ⊗[k] A) : F x ∈ B := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact B.add_mem ha hb
    | tmul c z =>
      rw [show F (c ⊗ₜ[k] z) = _ from extendPair_tmul l A c z,mem_polynomialGluing]
      change P ∣ C c * z.val.2.map r - (C c * z.val.1.map r).comp (X^n)
      rw [mul_comp,C_comp,← mul_sub]
      apply dvd_mul_of_dvd_right _ _
      obtain ⟨w,hw⟩ := (mem_polynomialGluing n Q z.val).mp z.property
      refine ⟨w.map r,?_⟩
      simpa only [Polynomial.map_sub,Polynomial.map_comp,Polynomial.map_pow,map_X,Polynomial.map_mul,P] using
        congrArg (Polynomial.map r) hw
  have diag (a : l[X]) : (a,a.comp (X^n)) ∈ F.range := by
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa only [add_comp,Prod.mk_add_mk] using F.range.add_mem ha hb
    | monomial i c =>
      let z : A := ⟨(X^i,(X^i).comp (X^n)),(mem_polynomialGluing n Q _).mpr (by simp)⟩
      refine ⟨c ⊗ₜ[k] z,?_⟩
      refine (extendPair_tmul l A c z).trans ?_
      dsimp only [z]
      simp only [← C_mul_X_pow_eq_monomial,Polynomial.map_pow,map_X,pow_comp,X_comp,mul_comp,C_comp]
  have conductor (b : l[X]) : (0,P*b) ∈ F.range := by
    induction b using Polynomial.induction_on' with
    | add a b ha hb => simpa only [mul_add,Prod.mk_add_mk,add_zero] using F.range.add_mem ha hb
    | monomial i c =>
      let z : A := ⟨(0,Q*X^i),(mem_polynomialGluing n Q _).mpr (by simp only [zero_comp,sub_zero]; exact dvd_mul_right ..)⟩
      refine ⟨c ⊗ₜ[k] z,?_⟩
      refine (extendPair_tmul l A c z).trans ?_
      dsimp only [z]
      simp only [Polynomial.map_zero,mul_zero,Polynomial.map_mul,Polynomial.map_pow,map_X,
        ← C_mul_X_pow_eq_monomial,P,r,mul_left_comm]
  let φ := F.codRestrict B hF
  apply AlgEquiv.ofBijective φ
  refine ⟨fun x y h => extendPair_injective l A (congrArg Subtype.val h),?_⟩
  rintro ⟨⟨a,b⟩,hz⟩
  obtain ⟨c,hc⟩ := (mem_polynomialGluing n P _).mp hz
  change b-a.comp (X^n) = P*c at hc
  obtain ⟨x,hx⟩ := F.range.add_mem (diag a) (conductor c)
  refine ⟨x,Subtype.ext (hx.trans ?_)⟩
  exact Prod.ext (add_zero _) (by change a.comp _+P*c=b; rw [← hc,add_sub_cancel])
theorem polynomialGluing_baseChange_one_tmul (n : ℕ) (Q : k[X]) (z : polynomialGluing n Q) :
    (polynomialGluing_baseChange l n Q (1 ⊗ₜ[k] z)).val =
      (z.val.1.map (algebraMap k l),z.val.2.map (algebraMap k l)) := by
  change extendPair l (polynomialGluing n Q) (1 ⊗ₜ[k] z) = _
  rw [extendPair_tmul,map_one,one_mul,one_mul]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
