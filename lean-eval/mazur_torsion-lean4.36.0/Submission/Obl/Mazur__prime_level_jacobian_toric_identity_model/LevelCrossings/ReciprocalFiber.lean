-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, ReciprocalFiber.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ReciprocalField
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Obl.Mazur__x0_section_reducing_to_infinity
open scoped Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]
private theorem reciprocal_ne : reciprocalModularEquation p ≠ 0 := fun h => by
  have e := reciprocal_modular_degree p
  simp [h] at e
theorem monic_reciprocal_monic : (monicReciprocalEquation p).Monic :=
  monic_integralNormalization (reciprocal_ne p)
theorem monic_reciprocal_degree : (monicReciprocalEquation p).natDegree = p+1 :=
  natDegree_integralNormalization.trans (reciprocal_modular_degree p)
/-- From a root of the normalized reciprocal equation, recover a pair of
nonzero reciprocal coordinates satisfying the original modular equation. -/
theorem recover_modular_coordinates {K : Type*} [Field K] (d : ℤ[X] →+* K)
    (hd : Function.Injective d) {s : K} (hs : (monicReciprocalEquation p).eval₂ d s = 0) :
    ∃ u : K, u ≠ 0 ∧ d (reciprocalModularEquation p).leadingCoeff * u = s ∧
      bivarEval (phi p) (d X)⁻¹ u⁻¹ = 0 := by
  let H := reciprocalModularEquation p
  let t := d X
  have ht : t ≠ 0 := (map_ne_zero_iff _ hd).mpr X_ne_zero
  let a := d H.leadingCoeff
  have ha : a ≠ 0 := (map_ne_zero_iff _ hd).mpr (leadingCoeff_ne_zero.mpr (reciprocal_ne p))
  let u := s / a
  have hu : a*u = s := by dsimp [u]; field_simp
  have hz := integralNormalization_eval₂_leadingCoeff_mul
    (p := H) (by rw [show H.natDegree = p+1 from reciprocal_modular_degree p]; omega) d u
  change H.integralNormalization.eval₂ d (a*u) = a^_ * H.eval₂ d u at hz
  change H.integralNormalization.eval₂ d s = 0 at hs
  rw [hu, hs] at hz
  have hH : H.eval₂ d u = 0 := (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ ha)
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, eval₂_at_zero, reciprocal_constant, map_pow] at hH
    exact pow_ne_zero _ ht hH
  refine ⟨u,hu0,hu,?_⟩
  have hbase : d = eval₂RingHom (Int.castRingHom K) t := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp [t]
  have ee := map_box_eval (Int.castRingHom K) ht (phi p) (p+1) (phi_coeff_degree p)
  change (reciprocalModularEquation p).map _ = _ at ee
  rw [← hbase] at ee
  rw [eval₂_eq_eval_map, show H = reciprocalModularEquation p from rfl, ee, eval_mul, eval_C] at hH
  have hr := (mul_eq_zero.mp hH).resolve_left (pow_ne_zero _ ht)
  let P := (phi p).map (eval₂RingHom (Int.castRingHom K) t⁻¹)
  have hdP : P.natDegree ≤ p+1 := ((phi_monic_natDegree p).1.natDegree_map _).le.trans
    (phi_monic_natDegree p).2.le
  let := invertibleOfNonzero (inv_ne_zero hu0)
  have hv := eval₂_reflect_eq_zero_iff (RingHom.id K) u⁻¹ (p+1) P hdP
  rw [invOf_eq_inv, inv_inv] at hv
  have hv' : P.eval u⁻¹ = 0 := hv.mp hr
  exact (eval_map ..).symm.trans hv'
/-- A root of the integral normalization's monic equation over its fraction field. -/
theorem plane_root_equation {P : ℤ[X][X]} (K : Type*) [Field K]
    [Algebra (AdjoinRoot P) K] [Algebra ℤ[X] K] [IsScalarTower ℤ[X] (AdjoinRoot P) K] :
    P.eval₂ (algebraMap ℤ[X] K) (algebraMap (AdjoinRoot P) K (AdjoinRoot.root P)) = 0 := by
  have h := congrArg (algebraMap (AdjoinRoot P) K) (AdjoinRoot.eval₂_root P)
  rwa [hom_eval₂, map_zero, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_eq] at h
theorem base_of_marked_reduction {P : ℤ[X][X]} {hm : P.Monic}
    (F : planeNormalization P →+* (ZMod p)[X] × (ZMod p)[X])
    (hF : ∀ v : ℤ[X][X], F (planeOrderInNormalization P hm (AdjoinRoot.mk P v)) =
      graphRestrictions (ZMod p) p (v.map (mapRingHom (Int.castRingHom (ZMod p))))) (w : ℤ[X]) :
    F (algebraMap ℤ[X] (planeNormalization P) w) =
      let w' := w.map (Int.castRingHom (ZMod p))
      (w', w'.comp (X^p)) := by
  have e : planeOrderInNormalization P hm (AdjoinRoot.mk P (C w)) =
      algebraMap ℤ[X] (planeNormalization P) w := by
    apply Subtype.ext
    rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
    exact (IsScalarTower.algebraMap_apply ℤ[X] (AdjoinRoot P) (FractionRing (AdjoinRoot P)) w).symm
  rw [← e, hF, map_C]
  apply Prod.ext
  · change aevalAeval (X : (ZMod p)[X]) (X^p) (C _) = _
    rw [aevalAeval_C, aeval_X_left_apply]; rfl
  · change aevalAeval (X^p : (ZMod p)[X]) X (C _) = _
    rw [aevalAeval_C]; rfl
/-- The reciprocal chart is the normalization of the integral reciprocal-j line. -/
abbrev reciprocalJModel := planeNormalization (monicReciprocalEquation p)
/-- The integral cusp parameter t^p j' separates the two origins in the
normalized special fiber. In particular the Frobenius gluing divisor
on this affine chart is supported on the nonzero elements of the quadratic
finite field. -/
theorem normalized_reciprocal_fiber_at_level :
    ∃ (F : reciprocalJModel p →+* (ZMod p)[X] × (ZMod p)[X]) (I : Ideal (ZMod p)[X])
      (w : reciprocalJModel p), RingHom.ker F = Ideal.span {(p : reciprocalJModel p)} ∧
      X^(p*p-1)-1 ∈ I ∧ (∀ z, z ∈ F.range ↔ z.2 - z.1.comp (X^p) ∈ I) ∧
      F w = (1, X^(p*p-1)) ∧ F (algebraMap ℤ[X] (reciprocalJModel p) X) = (X,X^p) := by
  let D := ℤ[X]
  let P := monicReciprocalEquation p
  let H := reciprocalModularEquation p
  let A := AdjoinRoot P
  let hm : P.Monic := monic_reciprocal_monic p
  have hdeg : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (by rw [monic_reciprocal_degree]; omega)
  have hprime : Prime P := prime_reciprocal_modular_equation p
  let : IsDomain A := AdjoinRoot.isDomain_of_prime hprime
  let : FaithfulSMul D A := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos hm hdeg
  let K := FractionRing A
  let N := reciprocalJModel p
  let d := algebraMap D K
  have hd : Function.Injective d := (FaithfulSMul.algebraMap_injective D K)
  let t := d X
  let s := algebraMap A K (AdjoinRoot.root P)
  obtain ⟨u, hu0, hu, heq⟩ := recover_modular_coordinates p d hd (plane_root_equation K (P := P))
  let z := t^p * u⁻¹
  have hz : IsIntegral D z := by
    refine ⟨cuspEquation p (X : ℤ[X]), cuspEquation_monic p _, ?_⟩
    rw [eval₂_eq_eval_map, map_cuspEquation, eval_cuspEquation]
    · rw [heq, mul_zero]
    · exact (map_ne_zero_iff _ hd).mpr X_ne_zero
  let w : N := ⟨z,hz⟩
  let S := planeOrderInNormalization P hm (AdjoinRoot.mk P X)
  let n := algebraMap D N
  have rel : w*S = n H.leadingCoeff * (n X)^p := by
    apply Subtype.ext
    change z * s = d H.leadingCoeff * t^p
    change d H.leadingCoeff * u = s at hu
    rw [← hu]
    simp [z, mul_assoc, mul_left_comm, mul_comm, hu0]
  obtain ⟨F, I, hker, _, hr, hmark⟩ := normalized_graph_fiber p P (monic_reciprocal_congruence p)
    hm hdeg hprime
  have hS : F S = (X^p, X) := by
    rw [show S = planeOrderInNormalization P hm (AdjoinRoot.mk P X) from rfl, hmark, map_X]
    apply Prod.ext <;> exact aevalAeval_Y ..
  have hT : F (n X) = (X, X^p) := by
    simpa only [map_X, X_comp] using base_of_marked_reduction p F hmark X
  have ha : F (n H.leadingCoeff) = 1 := by
    have e : H.leadingCoeff.map (Int.castRingHom (ZMod p)) = 1 := reciprocal_leading_mod p
    change F (algebraMap ℤ[X] (planeNormalization P) H.leadingCoeff) = (1,1)
    simpa only [e, one_comp] using base_of_marked_reduction p F hmark H.leadingCoeff
  have e := congrArg F rel
  rw [map_mul, map_mul, map_pow, hS, hT, ha, one_mul] at e
  have hfw : F w = (1, X^(p*p-1)) := by
    apply Prod.ext
    · apply mul_right_cancel₀ (pow_ne_zero p (X_ne_zero (R := ZMod p)))
      rw [one_mul]
      exact congrArg Prod.fst e
    · apply mul_right_cancel₀ (X_ne_zero (R := ZMod p))
      have es := congrArg Prod.snd e
      change (F w).2 * X = (X^p)^p at es
      rw [← pow_mul] at es
      rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hp.out.pos hp.out.pos)]
      exact es
  refine ⟨F, I, w, hker, ?_, hr, hfw,hT⟩
  have h := (hr (F w)).mp ⟨w, rfl⟩
  simpa only [hfw, one_comp] using h
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
