import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.PolynomialComponents
-- Adapted from this tree, o097/x0223, NodalCurve/SmoothBranchPoint.lean at e3ce46c.
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial
open scoped Pointwise
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {B : Type u} [CommRing B] [Algebra k B]
    (p : ℕ) [Fact p.Prime]
def branchValue {Q : k[X]} (e : B ≃ₐ[k] polynomialGluing p Q) (t : k) : B →+* k :=
  (Polynomial.evalRingHom t).comp ((componentMap p Q false).comp e.toAlgHom).toRingHom
omit [IsAlgClosed k] [Fact p.Prime] in
theorem branch_value_surjective {Q : k[X]} (e : B ≃ₐ[k] polynomialGluing p Q) (t : k) :
    Function.Surjective (branchValue p e t) := by
  intro x
  refine ⟨algebraMap k B x,?_⟩
  change Polynomial.eval t (((componentMap p Q false).comp e.toAlgHom) (algebraMap k B x)) = x
  rw [AlgHom.commutes]
  exact Polynomial.eval_C
private theorem regular_preimage {A D : Type*} [CommRing A] [CommRing D] (f : A →+* D)
    (hf : Function.Injective f) {a : A} (h : IsRegular (f a)) : IsRegular a := by
  constructor
  · intro x y hxy
    apply hf
    apply h.left
    simpa only [map_mul] using congrArg f hxy
  · intro x y hxy
    apply hf
    apply h.right
    simpa only [map_mul] using congrArg f hxy
theorem first_branch_point {Q : k[X]} (hQ : Q.Separable) (e : B ≃ₐ[k] polynomialGluing p Q) :
    ∃ (t : k) (g r : B), IsRegular g ∧ branchValue p e t g = 0 ∧ branchValue p e t r = 1 ∧
      (e r).val.2 = 0 ∧ r • RingHom.ker (branchValue p e t) ≤ Ideal.span {g} := by
  classical
  let J := nodeSet Q
  let z (i : J) := i.val^p
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image z)
  let D : k[X] := ∏ i : J, (X-C (z i))
  have ht' : D.eval t ≠ 0 := by
    dsimp only [D]
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact fun h => ht (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)
  let P := C (D.eval t)⁻¹ * D
  have hP (i : J) : P.eval (z i) = 0 := by
    have hD : D.eval (z i) = 0 := by
      simp only [D,Polynomial.eval_prod,eval_sub,eval_X,eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [show P = _ from rfl,eval_mul,hD,mul_zero]
  have member (f g : k[X]) (h : ∀ i : J, f.eval (z i) = g.eval i.val) :
      (f,g) ∈ polynomialGluing p Q := by
    change (f,g) ∈ (polynomialGluing p Q).toSubring
    rw [polynomialGluing_eq_nodes p Q hQ]
    exact funext h
  let g : polynomialGluing p Q := ⟨(X-C t,X^p-C t), member _ _ fun i => by simp [z]⟩
  have pair (a : k[X]) : (P*a,0) ∈ polynomialGluing p Q :=
    member _ _ (fun i => by rw [eval_mul,hP,zero_mul,eval_zero])
  let r : polynomialGluing p Q := ⟨(P,0),by simpa using pair 1⟩
  have hreg : IsRegular g.val := (IsRegular.of_ne_zero (Polynomial.X_sub_C_ne_zero t)).prodMk
    (IsRegular.of_ne_zero (Polynomial.X_pow_sub_C_ne_zero (Fact.out : p.Prime).pos t))
  refine ⟨t,e.symm g,e.symm r,?_,?_,?_,?_,?_⟩
  · apply regular_preimage ((polynomialGluing p Q).val.toRingHom.comp e.toRingHom)
      (Subtype.val_injective.comp e.injective)
    change IsRegular (e (e.symm g)).val
    rwa [e.apply_symm_apply]
  · change ((e (e.symm g)).val.1).eval t = 0
    rw [e.apply_symm_apply]
    simp [g]
  · change ((e (e.symm r)).val.1).eval t = 1
    rw [e.apply_symm_apply]
    simp [r,P,ht']
  · rw [e.apply_symm_apply]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hx
    obtain ⟨a,ha⟩ := Polynomial.dvd_iff_isRoot.mpr (show ((e y).val.1).eval t = 0 from hy)
    let w : polynomialGluing p Q := ⟨(P*a,0),pair a⟩
    apply Ideal.mem_span_singleton.mpr
    refine ⟨e.symm w,e.injective (Subtype.ext ?_)⟩
    change (e (e.symm r * y)).val = (e (e.symm g * e.symm w)).val
    rw [map_mul,map_mul,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]
    apply Prod.ext
    · change P*(e y).val.1 = (X-C t)*(P*a)
      rw [ha]
      ring
    · change 0*(e y).val.2 = (X^p-C t)*0
      simp
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
