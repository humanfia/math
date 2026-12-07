-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, PrimeModularOrder.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.FrobeniusGraphs
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.OrderReduction
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ModularField
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial Submission.Lib.PrimeModularPolynomial
open scoped Polynomial nonZeroDivisors
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]
theorem prime_modular_equation : Prime (phi p) := by
  have hm := (phi_monic_natDegree p).1
  have h := Mazur__x0_point_of_rational_kernel_polynomial.phi_irreducible_of_separable (1/2)
    (Submission.Lib.PrimeModularResultant.separable_at_nonintegral p (by norm_num : (1/2 : ℚ).den ≠ 1))
  rw [map_map] at h
  exact (hm.irreducible_of_irreducible_map _ _ h).prime
private abbrev red := mapRingHom (Int.castRingHom (ZMod p))
private abbrev red₂ := mapRingHom (red p)
private theorem red_zero_iff (u : ℤ[X]) : red p u = 0 ↔ C (p : ℤ) ∣ u := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have e := congrArg (fun z : (ZMod p)[X] => z.coeff i) h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using e)
  · intro h
    ext i
    exact (coeff_map ..).trans (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)).trans
      (coeff_zero _).symm)
theorem bivar_mod_zero_iff (u : ℤ[X][X]) : red₂ p u = 0 ↔ C (C (p : ℤ)) ∣ u := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    exact (red_zero_iff p _).mp (by simpa using congrArg (fun z : (ZMod p)[X][X] => z.coeff i) h)
  · intro h
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    exact (coeff_map ..).trans (((red_zero_iff p _).mpr (h i)).trans (coeff_zero _).symm)
variable (P : ℤ[X][X])
variable (hred : red₂ p P = (X - C (X^p)) * (X^p-C X))
private def restrictOrder : AdjoinRoot P →+* (ZMod p)[X] × (ZMod p)[X] :=
  Ideal.Quotient.lift _ ((graphRestrictions (ZMod p) p).toRingHom.comp (red₂ p)) <|
    show Ideal.span {P} ≤ RingHom.ker ((graphRestrictions (ZMod p) p).toRingHom.comp (red₂ p)) from
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      change red₂ p P ∈ RingHom.ker (graphRestrictions (ZMod p) p).toRingHom
      rw [graphRestrictions_ker _ p hp.out.one_lt, Ideal.mem_span_singleton, hred]))
private theorem restrictOrder_kernel :
    RingHom.ker (restrictOrder p P hred) = Ideal.span {algebraMap ℤ[X] (AdjoinRoot P) (C (p : ℤ))} := by
  ext a
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [Ideal.mem_span_singleton]
  change (graphRestrictions (ZMod p) p) (red₂ p a) = 0 ↔ _
  constructor
  · intro ha
    have hd : red₂ p P ∣ red₂ p a := by
      rw [hred]
      apply Ideal.mem_span_singleton.mp
      rw [← graphRestrictions_ker _ _ hp.out.one_lt]
      exact ha
    obtain ⟨b, hb⟩ := hd
    have surj : Function.Surjective (red₂ p) := Polynomial.map_surjective _ <|
      Polynomial.map_surjective _ ZMod.intCast_surjective
    obtain ⟨c, rfl⟩ := surj b
    have hz : red₂ p (a - P * c) = 0 := by rw [map_sub, map_mul, hb, sub_self]
    obtain ⟨w, hw⟩ := (bivar_mod_zero_iff p _).mp hz
    refine ⟨AdjoinRoot.mk _ w, ?_⟩
    have eq := congrArg (AdjoinRoot.mk P) hw
    rw [AdjoinRoot.algebraMap_eq]
    simpa only [map_sub, map_mul, AdjoinRoot.mk_self, AdjoinRoot.mk_C, zero_mul, sub_zero] using eq
  · rintro ⟨b, hb⟩
    change restrictOrder p P hred (AdjoinRoot.mk _ a) = 0
    rw [hb, map_mul]
    have he : restrictOrder p P hred (algebraMap ℤ[X] (AdjoinRoot P) (C (p : ℤ))) = 0 := by
      change graphRestrictions (ZMod p) p (red₂ p (C (C (p : ℤ)))) = 0
      simp
    rw [he, zero_mul]
private theorem restrictOrder_base (d : ℤ[X]) (hd : ¬ C (p : ℤ) ∣ d) :
    (restrictOrder p P hred (algebraMap ℤ[X] (AdjoinRoot P) d)).1 ≠ 0 ∧
      (restrictOrder p P hred (algebraMap ℤ[X] (AdjoinRoot P) d)).2 ≠ 0 := by
  have he : red p d ≠ 0 := fun h => hd ((red_zero_iff p d).mp h)
  change (graphRestrictions (ZMod p) p (red₂ p (C d))).1 ≠ 0 ∧
    (graphRestrictions (ZMod p) p (red₂ p (C d))).2 ≠ 0
  simp only [coe_mapRingHom, map_C]
  constructor
  · change aevalAeval (X : (ZMod p)[X]) (X^p) (C _) ≠ 0
    rw [aevalAeval_C, aeval_X_left_apply]
    exact he
  · change aevalAeval (X^p) (X : (ZMod p)[X]) (C _) ≠ 0
    rw [aevalAeval_C]
    change (red p d).comp (X^p) ≠ 0
    intro h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, hc⟩
    · exact he h
    · exact hp.out.ne_zero (by simpa only [natDegree_X_pow, natDegree_C] using congrArg natDegree hc)
/-- The normalization of a plane order over the integral line. -/
abbrev planeNormalization (P : ℤ[X][X]) := integralClosure ℤ[X] (FractionRing (AdjoinRoot P))
/-- The inclusion of a monic plane order into its relative integral closure. -/
def planeOrderInNormalization (hm : P.Monic) : AdjoinRoot P →+* planeNormalization P := by
  letI := AdjoinRoot.isIntegral_of_monic hm
  let L := FractionRing (AdjoinRoot P)
  exact (algebraMap (AdjoinRoot P) L).codRestrict (integralClosure ℤ[X] L).toSubring fun a =>
    (Algebra.IsIntegral.isIntegral (R := ℤ[X]) a).map (IsScalarTower.toAlgHom ℤ[X] (AdjoinRoot P) L)
private theorem denominator_for_fraction {D A L : Type*} [CommRing D] [IsDomain D]
    [CommRing A] [IsDomain A] [Field L] [Algebra D A] [Algebra A L] [Algebra D L]
    [IsScalarTower D A L] [IsFractionRing A L] [Algebra.IsIntegral D A] (x : L) :
    ∃ d : D, d ≠ 0 ∧ ∃ a : A, algebraMap A L a = algebraMap D L d * x := by
  obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj A⁰ x
  obtain ⟨d, hd, c, hc⟩ := (Algebra.IsIntegral.isIntegral (R := D) (t : A)).isAlgebraic.exists_ne_zero_dvd t.2
  refine ⟨d, hd, a*c, ?_⟩
  rw [IsScalarTower.algebraMap_apply D A L, hc, map_mul, map_mul, ← ht]
  ring
include hred in
/-- The reduction of a normal integral line model with Frobenius-graph plane
equation, including the reductions of every marked plane coordinate. -/
theorem normalized_graph_fiber_with_denominators (hm : P.Monic) (hdeg : 0 < P.degree) (hprime : Prime P) :
    ∃ (F : planeNormalization P →+* (ZMod p)[X] × (ZMod p)[X]) (I : Ideal (ZMod p)[X]),
      RingHom.ker F = Ideal.span {(p : planeNormalization P)} ∧ X-X^(p*p) ∈ I ∧
      (∀ z, z ∈ F.range ↔ z.2 - z.1.comp (X^p) ∈ I) ∧
      (∀ u : ℤ[X][X], F (planeOrderInNormalization P hm (AdjoinRoot.mk P u)) =
        graphRestrictions (ZMod p) p (u.map (mapRingHom (Int.castRingHom (ZMod p))))) ∧
      ∀ x, ∃ d a : ℤ[X][X],
        (F (planeOrderInNormalization P hm (AdjoinRoot.mk P d))).1 ≠ 0 ∧
        (F (planeOrderInNormalization P hm (AdjoinRoot.mk P d))).2 ≠ 0 ∧
        planeOrderInNormalization P hm (AdjoinRoot.mk P a) =
          planeOrderInNormalization P hm (AdjoinRoot.mk P d) * x := by
  let D := ℤ[X]
  let A := AdjoinRoot P
  let : IsDomain A := AdjoinRoot.isDomain_of_prime hprime
  let : FaithfulSMul D A := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos hm hdeg
  let : Algebra.IsIntegral D A := AdjoinRoot.isIntegral_of_monic hm
  let L := FractionRing A
  let K := FractionRing D
  let N := planeNormalization P
  let j : A →+* N := planeOrderInNormalization P hm
  let := j.toAlgebra
  have : IsScalarTower D A N := IsScalarTower.of_algebraMap_eq fun d =>
    Subtype.ext (IsScalarTower.algebraMap_apply D A L d)
  have : FaithfulSMul A N := (faithfulSMul_iff_algebraMap_injective A N).mpr
    (Function.Injective.of_comp (f := (integralClosure D L).val) (IsFractionRing.injective A L))
  have : Algebra.IsIntegral A N := .tower_top (R := D)
  let := FractionRing.liftAlgebra D L
  have := isAlgebraic_of_isFractionRing D A K L
  let π : D := C (p : ℤ)
  have hπ : Prime π := prime_C_iff.mpr (Nat.prime_iff_prime_int.mp hp.out)
  obtain ⟨F, hF, hker, hden⟩ := order_reduction_in_normal_branches (B := N) π hπ (restrictOrder p P hred)
    (restrictOrder_kernel p P hred) (restrictOrder_base p P hred) (fun x => by
      obtain ⟨d, hd, a, ha⟩ := denominator_for_fraction (D := D) (A := A) (x : L)
      exact ⟨d, hd, a, Subtype.ext ha⟩)
    (fun d hd x hx => Submission.Lib.NormalLineModel.prime_dvd_of_dvd_scalar_normalization
      D K L N hπ hd x hx)
  have hrange : (graphRestrictions (ZMod p) p).range.toSubring ≤ F.range := by
    rintro z ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := Polynomial.map_surjective (red p)
      (Polynomial.map_surjective _ ZMod.intCast_surjective) u
    refine ⟨j (AdjoinRoot.mk P v), (DFunLike.congr_fun hF _).trans ?_⟩
    exact congrArg (graphRestrictions (ZMod p) p) hv
  obtain ⟨I, hI, he⟩ := intermediate_graph_ring (ZMod p) p F.range hrange
  refine ⟨F, I, ?_, hI, he, fun u => DFunLike.congr_fun hF (AdjoinRoot.mk P u),?_⟩
  swap
  · intro x
    obtain ⟨d,hd,a,ha⟩ := hden x
    obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨hd₁,hd₂⟩ := restrictOrder_base p P hred d hd
    have e : F (j (AdjoinRoot.mk P (C d))) = restrictOrder p P hred (algebraMap D A d) :=
      DFunLike.congr_fun hF (algebraMap D A d)
    refine ⟨C d,b,e ▸ hd₁,e ▸ hd₂,?_⟩
    change j (AdjoinRoot.mk P b) = j (algebraMap D A d)*x
    rw [show j (algebraMap D A d) = algebraMap D N d from (IsScalarTower.algebraMap_apply D A N d).symm]
    exact ha
  have heq : algebraMap D N π = (p : N) := by
    change algebraMap ℤ[X] N (C (p : ℤ)) = (p : N)
    rw [Polynomial.C_eq_natCast, map_natCast]
  rwa [heq] at hker
include hred in
theorem normalized_graph_fiber (hm : P.Monic) (hdeg : 0 < P.degree) (hprime : Prime P) :
    ∃ (F : planeNormalization P →+* (ZMod p)[X] × (ZMod p)[X]) (I : Ideal (ZMod p)[X]),
      RingHom.ker F = Ideal.span {(p : planeNormalization P)} ∧ X-X^(p*p) ∈ I ∧
      (∀ z, z ∈ F.range ↔ z.2 - z.1.comp (X^p) ∈ I) ∧
      ∀ u : ℤ[X][X], F (planeOrderInNormalization P hm (AdjoinRoot.mk P u)) =
        graphRestrictions (ZMod p) p (u.map (mapRingHom (Int.castRingHom (ZMod p)))) := by
  obtain ⟨F,I,hk,hi,hr,hm',_⟩ := normalized_graph_fiber_with_denominators p P hred hm hdeg hprime
  exact ⟨F,I,hk,hi,hr,hm'⟩
/-- The integral finite-j model of the modular function field. -/
abbrev primeFiniteJModel := planeNormalization (phi p)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
