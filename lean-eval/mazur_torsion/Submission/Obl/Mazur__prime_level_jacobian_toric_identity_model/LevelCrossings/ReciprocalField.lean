-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, ReciprocalField.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ReciprocalEquation
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.PrimeModularOrder
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial Submission.Lib.PrimeModularPolynomial
open Submission.Obl.Mazur__x0_section_reducing_to_infinity
open scoped Polynomial
noncomputable section
private theorem rev_rev {K : Type*} [Field K] {f : K[X]} (h : f.coeff 0 ≠ 0) :
    f.reverse.reverse = f := by
  have hd : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr h), Nat.sub_zero]
  rw [reverse, hd]
  exact reflect_reflect
private theorem unit_rev {K : Type*} [Field K] {f : K[X]} (h : IsUnit f) : IsUnit f.reverse := by
  obtain ⟨x, hx, e⟩ := Polynomial.isUnit_iff.mp h
  rw [← e, reverse_C]
  exact hx.map C
private theorem reverse_irreducible {K : Type*} [Field K] {f : K[X]}
    (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0) : Irreducible f.reverse := by
  refine ⟨fun h => hf.not_isUnit (rev_rev h0 ▸ unit_rev h), ?_⟩
  intro a b hab
  have hconst : a.coeff 0 * b.coeff 0 ≠ 0 := by
    rw [← mul_coeff_zero, ← hab, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have h := congrArg reverse hab
  rw [rev_rev h0, reverse_mul_of_domain] at h
  rcases hf.isUnit_or_isUnit h with ha | hb
  · exact Or.inl (rev_rev (left_ne_zero_of_mul hconst) ▸ unit_rev ha)
  · exact Or.inr (rev_rev (right_ne_zero_of_mul hconst) ▸ unit_rev hb)
private theorem integralNormalization_irreducible {K : Type*} [Field K] {f : K[X]}
    (hf : Irreducible f) : Irreducible f.integralNormalization := by
  let a := f.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
  let e : K[X] ≃* K[X] := {
    toFun := fun g => g.scaleRoots a
    invFun := fun g => g.scaleRoots a⁻¹
    left_inv := fun g => by dsimp only; rw [← scaleRoots_mul, mul_inv_cancel₀ ha, scaleRoots_one]
    right_inv := fun g => by dsimp only; rw [← scaleRoots_mul, inv_mul_cancel₀ ha, scaleRoots_one]
    map_mul' := fun g h => mul_scaleRoots_of_noZeroDivisors g h a }
  have hs : Irreducible (f.scaleRoots a) := (MulEquiv.irreducible_iff e).mpr hf
  rw [← integralNormalization_mul_C_leadingCoeff] at hs
  exact (irreducible_mul_isUnit ((isUnit_iff_ne_zero.mpr ha).map C)).mp hs
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
private def inverseParameterEquiv : RatFunc ℚ ≃+* RatFunc ℚ := by
  let t := (RatFunc.X : RatFunc ℚ)
  have ht : Transcendental ℚ t⁻¹ := fun h => (RatFunc.transcendental_X (K := ℚ)) ((IsAlgebraic.inv_iff (R := ℚ) (x := t)).mp h)
  have gen : IntermediateField.adjoin ℚ {t⁻¹} = ⊤ := by
    rw [← RatFunc.adjoin_X (K := ℚ)]
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      exact Set.singleton_subset_iff.mpr ((IntermediateField.adjoin ℚ {t}).inv_mem
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton t)))
    · apply IntermediateField.adjoin_le_iff.mpr
      exact Set.singleton_subset_iff.mpr (by
        change t ∈ IntermediateField.adjoin ℚ {t⁻¹}
        simpa only [inv_inv] using (IntermediateField.adjoin ℚ {t⁻¹}).inv_mem
          (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton t⁻¹)))
  letI : Algebra ℚ (IntermediateField.adjoin ℚ {t⁻¹}) := (IntermediateField.adjoin ℚ {t⁻¹}).algebra'
  let e := (RatFunc.algEquivOfTranscendental t⁻¹ ht).toRingEquiv
  let g := (IntermediateField.adjoin ℚ {t⁻¹}).val.toRingHom.comp e.toRingHom
  refine RingEquiv.ofBijective g ⟨g.injective, fun y => ?_⟩
  have hy : y ∈ IntermediateField.adjoin ℚ {t⁻¹} := gen ▸ trivial
  exact ⟨e.symm ⟨y,hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
private theorem inverseParameterEquiv_X : inverseParameterEquiv RatFunc.X = RatFunc.X⁻¹ :=
  RatFunc.algEquivOfTranscendental_X (K := ℚ) (RatFunc.X : RatFunc ℚ)⁻¹ _
private abbrev evalR (t : RatFunc ℚ) := eval₂RingHom (Int.castRingHom (RatFunc ℚ)) t
private theorem inverse_eval (p : ℕ) [Fact p.Prime] :
    Irreducible ((phi p).map (evalR RatFunc.X⁻¹)) := by
  have h := Mazur__x0_point_of_rational_kernel_polynomial.phi_irreducible_of_separable (1/2)
    (Submission.Lib.PrimeModularResultant.separable_at_nonintegral p (by norm_num : (1/2 : ℚ).den ≠ 1))
  let e := mapEquiv inverseParameterEquiv
  have hi := (MulEquiv.irreducible_iff e).mpr h
  change Irreducible (((((phi p).map (mapRingHom (Int.castRingHom ℚ))).map
    (algebraMap ℚ[X] (RatFunc ℚ))).map inverseParameterEquiv.toRingHom)) at hi
  simp only [map_map] at hi
  convert hi using 2
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  simp only [evalR, coe_eval₂RingHom, eval₂_X, RingHom.comp_apply, coe_mapRingHom, map_X, RatFunc.algebraMap_X]
  exact inverseParameterEquiv_X.symm
private theorem phi_zero_coeff_ne (p : ℕ) [hp : Fact p.Prime] :
    (phi p).coeff 0 ≠ 0 := by
  intro he
  have h := congrArg (fun P : (ZMod p)[X][X] => P.coeff 0) (prime_modular_polynomial_mod_level p)
  rw [coeff_map, he, map_zero, mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero,
    coeff_sub, coeff_X_pow, ite_eq_right hp.out.ne_zero.symm, coeff_C_zero] at h
  exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) (neg_ne_zero.mpr X_ne_zero))
    (by simpa only [zero_sub] using h.symm)
private theorem evalR_injective {t : RatFunc ℚ} (ht : Transcendental ℚ t) :
    Function.Injective (evalR t) := by
  have eq : evalR t = (aeval t).toRingHom.comp (mapRingHom (Int.castRingHom ℚ)) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp [evalR, coe_eval₂RingHom]
  rw [eq]
  exact (transcendental_iff_injective.mp ht).comp (Polynomial.map_injective _ Int.cast_injective)
/-- The integral normalizing equation in the reciprocal coordinate has
the same function-field degree as the ordinary modular polynomial. -/
theorem prime_reciprocal_modular_equation (p : ℕ) [hp : Fact p.Prime] :
    Prime (monicReciprocalEquation p) := by
  let t := (RatFunc.X : RatFunc ℚ)
  let H := reciprocalModularEquation p
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have hu : Transcendental ℚ t⁻¹ := fun h => (RatFunc.transcendental_X (K := ℚ)) ((IsAlgebraic.inv_iff (R := ℚ) (x := t)).mp h)
  have hH : H ≠ 0 := fun h => by
    have e := reciprocal_modular_degree p
    change H.natDegree = p+1 at e
    simp [h] at e
  apply Irreducible.prime
  apply (monic_integralNormalization hH).irreducible_of_irreducible_map (evalR t)
  rw [← integralNormalization_map _ H ((map_ne_zero_iff _ (evalR_injective RatFunc.transcendental_X)).mpr
    (leadingCoeff_ne_zero.mpr hH))]
  apply integralNormalization_irreducible
  change Irreducible ((reciprocalBox (p+1) (phi p)).map (eval₂RingHom _ t))
  rw [map_box_eval _ ht _ _ (phi_coeff_degree p)]
  let G := (phi p).map (evalR t⁻¹)
  have hd : G.natDegree = p+1 := ((phi_monic_natDegree p).1.natDegree_map _).trans (phi_monic_natDegree p).2
  have h0 : G.coeff 0 ≠ 0 := by
    rw [show G.coeff 0 = evalR t⁻¹ ((phi p).coeff 0) from coeff_map ..]
    exact (map_ne_zero_iff _ (evalR_injective hu)).mpr (phi_zero_coeff_ne p)
  change Irreducible (C (t^(p+1)) * reflect (p+1) G)
  rw [← hd]
  exact ((associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)).map C)).irreducible_iff).mpr
    (reverse_irreducible (inverse_eval p) h0)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
