-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, MarkedModularField.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ReciprocalFiber
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open scoped Polynomial nonZeroDivisors
noncomputable section
private theorem poly_mem {K : Type*} [Field K] (d : ℤ[X] →+* K) (S : Subfield K)
    (hX : d X ∈ S) (w : ℤ[X]) : d w ∈ S := by
  induction w using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    apply S.mul_mem _ (S.pow_mem hX n)
    have h : d (C a) = (a : K) := DFunLike.congr_fun
      (Subsingleton.elim (d.comp C) (Int.castRingHom K)) a
    exact h ▸ S.intCast_mem a
/-- The two coordinates generate the fraction field of the plane order. -/
theorem plane_generators (P : ℤ[X][X]) [IsDomain (AdjoinRoot P)]
    (S : Subfield (FractionRing (AdjoinRoot P)))
    (hX : algebraMap ℤ[X] (FractionRing (AdjoinRoot P)) X ∈ S)
    (hY : algebraMap (AdjoinRoot P) (FractionRing (AdjoinRoot P)) (AdjoinRoot.root P) ∈ S) : S = ⊤ := by
  let A := AdjoinRoot P
  let K := FractionRing A
  let j := algebraMap A K
  let d := algebraMap ℤ[X] K
  have hA (z : A) : j z ∈ S := by
    obtain ⟨v,rfl⟩ := AdjoinRoot.mk_surjective z
    induction v using Polynomial.induction_on' with
    | add _ _ ha hb => rw [map_add, map_add]; exact S.add_mem ha hb
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, AdjoinRoot.mk_C, map_pow, map_pow, AdjoinRoot.mk_X]
      apply S.mul_mem _ (S.pow_mem hY n)
      exact poly_mem d S hX a
  apply top_unique
  intro x _
  obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj A⁰ x
  have hb : j (b : A) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  exact (eq_div_iff hb).mpr eq ▸ S.div_mem (hA a) (hA b)
private theorem transcendental_coordinate {K : Type*} [Field K] [CharZero K]
    (d : ℤ[X] →+* K) (hd : Function.Injective d) : Transcendental ℚ (d X) := by
  have e : (aeval (R := ℤ) (d X)).toRingHom = d := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    exact aeval_X _
  have ht : Transcendental ℤ (d X) := transcendental_iff_injective.mpr (by
    change Function.Injective (aeval (R := ℤ) (d X)).toRingHom
    rwa [e])
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact ht.extendScalars ℚ
private theorem modular_equiv_of_generators (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    {x y : K} (hx : Transcendental ℚ x) (hphi : bivarEval (phi p) x y = 0)
    (gen : ∀ M : Subfield K, x ∈ M → y ∈ M → M = ⊤) :
    ∃ e : functionField p ≃+* K, e (sourceParameter p)⁻¹ = x ∧ e (targetParameter p)⁻¹ = y := by
  obtain ⟨f, h, h'⟩ := Mazur__normalized_finite_j_open_smooth.embedding_of_modular_root p hx hphi
  have hs := RingHom.fieldRange_eq_top_iff.mp (gen f.fieldRange ⟨_, h⟩ ⟨_, h'⟩)
  exact ⟨RingEquiv.ofBijective f ⟨f.injective,hs⟩,h,h'⟩
variable (p : ℕ) [hp : Fact p.Prime]
/-- On the finite chart the two algebraic generators are exactly the
source and target j-invariants in the q-expansion field. -/
theorem finite_j_field_equiv :
    ∃ e : functionField p ≃+* FractionRing (AdjoinRoot (phi p)),
      e (sourceParameter p)⁻¹ = algebraMap ℤ[X] _ X ∧
      e (targetParameter p)⁻¹ = algebraMap (AdjoinRoot (phi p)) _ (AdjoinRoot.root _) := by
  let P := phi p
  let A := AdjoinRoot P
  let K := FractionRing A
  let : IsDomain A := AdjoinRoot.isDomain_of_prime (prime_modular_equation p)
  let : FaithfulSMul ℤ[X] A := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos (phi_monic_natDegree p).1
    (natDegree_pos_iff_degree_pos.mp (by rw [(phi_monic_natDegree p).2]; omega))
  let d := algebraMap ℤ[X] K
  have hd := FaithfulSMul.algebraMap_injective ℤ[X] K
  have := charZero_of_injective_algebraMap (R := ℤ[X]) (A := K) hd
  have eq : eval₂RingHom (Int.castRingHom K) (d X) = d := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    exact eval₂_X .. 
  apply modular_equiv_of_generators p (transcendental_coordinate d hd) _ (plane_generators P)
  unfold bivarEval
  rw [eq]
  exact plane_root_equation K
/-- On the reciprocal chart the base parameter is 1/j and the root of the
monic equation is the known integral multiple of 1/j'. -/
theorem reciprocal_j_field_equiv :
    ∃ e : functionField p ≃+* FractionRing (AdjoinRoot (monicReciprocalEquation p)),
      e (sourceParameter p) = algebraMap ℤ[X] _ X ∧
      algebraMap ℤ[X] _ (reciprocalModularEquation p).leadingCoeff * e (targetParameter p) =
        algebraMap (AdjoinRoot (monicReciprocalEquation p)) _ (AdjoinRoot.root _) := by
  let P := monicReciprocalEquation p
  let A := AdjoinRoot P
  let K := FractionRing A
  let : IsDomain A := AdjoinRoot.isDomain_of_prime (prime_reciprocal_modular_equation p)
  let : FaithfulSMul ℤ[X] A := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos (monic_reciprocal_monic p)
    (natDegree_pos_iff_degree_pos.mp (by rw [monic_reciprocal_degree p]; omega))
  let d := algebraMap ℤ[X] K
  have hd := FaithfulSMul.algebraMap_injective ℤ[X] K
  have := charZero_of_injective_algebraMap (R := ℤ[X]) (A := K) hd
  obtain ⟨u, _, hu, hv⟩ := recover_modular_coordinates p d hd (plane_root_equation K (P := P))
  have ht := transcendental_coordinate d hd
  have ht' : Transcendental ℚ (d X)⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨e, h₁, h₂⟩ := modular_equiv_of_generators p ht' hv (fun S hT hU => by
    have hT' : d X ∈ S := by simpa only [inv_inv] using S.inv_mem hT
    have hU' : u ∈ S := by simpa only [inv_inv] using S.inv_mem hU
    exact plane_generators P S hT' (hu ▸ S.mul_mem (poly_mem d S hT' _) hU'))
  rw [map_inv₀, inv_inj] at h₁ h₂
  exact ⟨e,h₁,h₂ ▸ hu⟩
/-- Normalize the integral polynomial line in a field using its marked coordinate. -/
abbrev lineNormalization {K : Type*} [Field K] (x : K) :=
  letI := (eval₂RingHom (Int.castRingHom K) x).toAlgebra
  integralClosure ℤ[X] K
private def marked_normalization_equiv {K L : Type*} [Field K] [CommRing L] [Algebra ℤ[X] L]
    (e : K ≃+* L) (x : K) (h : e x = algebraMap ℤ[X] L X) :
    lineNormalization x ≃+* integralClosure ℤ[X] L := by
  letI := (eval₂RingHom (Int.castRingHom K) x).toAlgebra
  have he : e.toRingHom.comp (algebraMap ℤ[X] K) = algebraMap ℤ[X] L := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    exact ((congrArg e (eval₂_X (Int.castRingHom K) x)).trans h)
  exact (AlgEquiv.ofRingEquiv (f := e) (DFunLike.congr_fun he)).mapIntegralClosure.toRingEquiv
/-- The actual finite-j marking is preserved by the field comparison. -/
theorem finite_normalization_parameter :
    ∃ e : lineNormalization (sourceParameter p)⁻¹ ≃+* primeFiniteJModel p,
      e (show lineNormalization (sourceParameter p)⁻¹ from
        letI := (eval₂RingHom (Int.castRingHom (functionField p)) (sourceParameter p)⁻¹).toAlgebra
        algebraMap ℤ[X] _ X) = algebraMap ℤ[X] (primeFiniteJModel p) X := by
  obtain ⟨v,ht,_⟩ := finite_j_field_equiv p
  refine ⟨marked_normalization_equiv v _ ht,Subtype.ext ?_⟩
  exact (congrArg v (eval₂_X ..)).trans ht
theorem finite_normalization_equiv :
    Nonempty (lineNormalization (sourceParameter p)⁻¹ ≃+* primeFiniteJModel p) := by
  obtain ⟨e,_⟩ := finite_normalization_parameter p
  exact ⟨e⟩
/-- Track the reciprocal parameter through the marked integral-closure equivalence. -/
theorem reciprocal_normalization_parameter :
    ∃ e : lineNormalization (sourceParameter p) ≃+* reciprocalJModel p,
      e (show lineNormalization (sourceParameter p) from
        letI := (eval₂RingHom (Int.castRingHom (functionField p)) (sourceParameter p)).toAlgebra
        algebraMap ℤ[X] _ X) = algebraMap ℤ[X] (reciprocalJModel p) X := by
  obtain ⟨v,ht,_⟩ := reciprocal_j_field_equiv p
  refine ⟨marked_normalization_equiv v _ ht,Subtype.ext ?_⟩
  exact (congrArg v (eval₂_X ..)).trans ht
theorem reciprocal_normalization_equiv :
    Nonempty (lineNormalization (sourceParameter p) ≃+* reciprocalJModel p) := by
  obtain ⟨e, ht, _⟩ := reciprocal_j_field_equiv p
  exact ⟨marked_normalization_equiv e _ ht⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
