import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.OverlapIndex
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.LaurentLine
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open LevelCrossings Polynomial LaurentPolynomial
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
open scoped LaurentPolynomial nonZeroDivisors
universe u
noncomputable section
variable {k : Type u} [Field k]
theorem normal_index : IndexData (normalDiff k) 2 := by
  obtain ⟨hs,⟨e⟩⟩ := normal_complex (k := k)
  refine ⟨Module.Finite.equiv e,?_,?_⟩
  · rw [LinearMap.range_eq_top.mpr hs]
    infer_instance
  rw [LinearMap.index_of_surjective hs,← e.finrank_eq,Module.finrank_prod,Module.finrank_self]
  norm_num
theorem marked_regular {A : Type*} [CommRing A] [Algebra k A] {p : ℕ} {Q : k[X]}
    (e : A ≃ₐ[k] polynomialGluing p Q) (a : A) (ha : e a = mark p Q) : a ∈ A⁰ := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro b hb
  have h := congrArg e hb
  rw [map_mul,ha,map_zero] at h
  apply e.injective
  rw [map_zero]
  exact Subtype.ext (Prod.ext
    ((mul_eq_zero.mp (congrArg (fun s : polynomialGluing p Q ↦ s.val.1) h)).resolve_left X_ne_zero)
    ((mul_eq_zero.mp (congrArg (fun s : polynomialGluing p Q ↦ s.val.2) h)).resolve_left (pow_ne_zero _ X_ne_zero)))
private theorem marked_inverse (p : ℕ) (w : LaurentPair k) (h : w * multiplier k p = 1) :
    w = (T (-1),T (-1)^p) := by
  apply (multiplier_unit (k := k) p).mul_right_cancel
  rw [h]
  apply Prod.ext
  · change 1 = T (-1) * T (1 : ℤ)
    rw [← T_add]; norm_num
  · change 1 = (T (-1))^p * (T (1 : ℤ))^p
    rw [← mul_pow,← T_add]; norm_num
theorem orders_index {A B O : Type u} [CommRing A] [CommRing B] [CommRing O]
    [Algebra k A] [Algebra k B] [Algebra k O] [Algebra B O] [IsScalarTower k B O]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] (P Q : k[X])
    (hP : P ≠ 0) (hd : P ∣ X-X^(p*p)) (hQ : Q ≠ 0) (u : (AdjoinRoot Q)ˣ) (hu : u.val = AdjoinRoot.root Q)
    (l : A ≃ₐ[k] polynomialGluing p P) (r : B ≃ₐ[k] polynomialGluing p Q)
    (a : A) (t : B) (ha : l a = mark p P) (ht : r t = mark p Q) [IsLocalization.Away t O]
    (f : A →ₐ[k] O) (hf : Function.Injective f) (hr : f a * algebraMap B O t = 1)
    (i : ℤ) (hi : IndexData (f.toLinearMap.coprod (-(IsScalarTower.toAlgHom k B O).toLinearMap)) i) :
    i = 2 - (P.natDegree : ℤ) := by
  let j := overlapMap (O := O) r t ht
  let nL := (polynomialGluing p P).val.comp l.toAlgHom
  let nR := (polynomialGluing p Q).val.comp r.toAlgHom
  let v := (j.comp f).comp l.symm.toAlgHom
  have h₁ : v (mark p P) = (T (-1), T (-1)^p) := by
    rw [← ha]
    change j (f (l.symm (l a))) = _
    rw [l.symm_apply_apply]
    apply marked_inverse
    have H := congrArg j hr
    rw [map_mul,map_one] at H
    have hT : j (algebraMap B O t) = multiplier k p :=
      (overlapMap_algebraMap r t ht t).trans (directChart_mark r t ht)
    rwa [hT] at H
  have h₂ := reciprocal_transition p P hd hP v (((overlapMap_injective r t ht).comp hf).comp l.symm.injective) h₁
  have hl (x : A) : j (f x) = pairMap (reversed k) (nL x) :=
    (congrArg (fun y ↦ j (f y)) (l.symm_apply_apply x)).symm.trans (DFunLike.congr_fun h₂ (l x))
  let d := f.toLinearMap.coprod (-(IsScalarTower.toAlgHom k B O).toLinearMap)
  let n := nL.toLinearMap.prodMap nR.toLinearMap
  have hs : (normalDiff k).comp n = j.toLinearMap.comp d := by
    apply LinearMap.ext
    intro z
    change normalDiff k (nL z.1,nR z.2) = j (f z.1 + -algebraMap B O z.2)
    rw [map_add,map_neg,hl,overlapMap_algebraMap,normalDiff_apply]
    exact Prod.ext (sub_eq_add_neg ..) (sub_eq_add_neg ..)
  have hidx := index_square hi normal_index
    (((chart_index p P hP).comp (indexData_equiv l.toLinearEquiv)).prodMap
      ((chart_index p Q hQ).comp (indexData_equiv r.toLinearEquiv)))
    (overlap_index r t ht hp.out.ne_zero hQ u hu) hs
  omega
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
