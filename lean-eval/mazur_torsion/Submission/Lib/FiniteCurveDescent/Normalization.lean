import Submission.Lib.FiniteCurveDescent.WildQuotient
import Submission.Lib.FiniteCurveDescent.ConjugatePolynomial
namespace Submission.Lib.FiniteCurveDescent
noncomputable section
open Polynomial
open scoped TensorProduct nonZeroDivisors
universe u
/-- A finite integral normalization dominated by an unramified parameter curve is
faithfully flat over the intermediate normal order. -/
theorem faithfullyFlat_of_curve_normalization (R A D S L M : Type u)
    [CommRing R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing D]
    [CommRing S] [IsDomain S] [Algebra R A] [Algebra R D] [Algebra R S] [Algebra D S]
    [Algebra A S] [FaithfulSMul A S] [IsScalarTower R A S] [IsScalarTower R D S]
    [Module.Finite A S] [Module.Finite D S] [Algebra.FormallyUnramified D S]
    [Field L] [CharZero L] [Algebra A L] [IsFractionRing A L] [Field M] [Algebra L M]
    [FiniteDimensional L M] [Algebra A M] [Algebra S M] [IsIntegralClosure S A M]
    [IsScalarTower A L M] [IsScalarTower A S M]
    (hcurve : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k],
      IsDedekindDomain (D ⊗[R] k)) : Module.FaithfullyFlat A S := by
  have : FaithfulSMul S M := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsIntegralClosure.algebraMap_injective S A M)
  have : IsLocalization (Algebra.algebraMapSubmonoid S A⁰) M := IsIntegralClosure.isLocalization A L M S
  have : Algebra.IsPushout A L S M := (Algebra.isPushout_of_isLocalization A⁰ L S M).symm
  let e := Algebra.IsPushout.equiv A L S M
  have : Module.Flat A S := by
    apply flat_of_geometric_fiber_finrank_le A L
    intro m hm
    let k := AlgebraicClosure m.ResidueField
    have := hcurve k
    obtain ⟨x, hx⟩ := exists_generator_fiber R A D S k
    obtain ⟨p, hp, hd, hz⟩ := exists_monic_equation_of_field_degree A S L M k x
    exact (finrank_le_degree_of_generator x hx hp hz).trans (hd.trans_eq e.toLinearEquiv.finrank_eq.symm)
  infer_instance
end
end Submission.Lib.FiniteCurveDescent
