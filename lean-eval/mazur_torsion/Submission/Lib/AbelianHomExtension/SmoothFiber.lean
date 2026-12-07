-- Adapted from: here:o035
import Mathlib
namespace Submission.Lib.AbelianHomExtension
open TensorProduct IsLocalRing
universe u
private theorem reduced_of_etale (R B : Type u) [CommRing R] [IsDomain R] [CommRing B]
    [Algebra R B] [Algebra.Etale R B] : IsReduced B := by
  let K := FractionRing R
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[R] B)
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))
/-- A smooth algebra over an integral domain is reduced, by its standard étale charts
over polynomial rings and the reducedness of étale algebras over a field. -/
theorem isReduced_of_smooth (R B : Type u) [CommRing R] [IsDomain R] [CommRing B]
    [Algebra R B] [Algebra.Smooth R B] : IsReduced B := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro M hM
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R := R) (p := M)
  have := reduced_of_etale (MvPolynomial (Fin n) R) (Localization.Away f)
  have hzero := (hx.map (algebraMap B (Localization.Away f))).eq_zero
  have hunit := IsLocalization.map_units (Localization.AtPrime M) (⟨f, hf⟩ : M.primeCompl)
  simpa using congrArg (IsLocalization.Away.lift (S := Localization.Away f) f hunit) hzero
/-- At a minimal prime of a radical principal ideal, the local ring of a noetherian
domain is a valuation ring. -/
theorem valuationRing_of_reduced_divisor {B : Type u} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] (I : Ideal B) [I.IsPrincipal] (hI : I.IsRadical)
    (p : Ideal B) [p.IsPrime] (hp : p ∈ I.minimalPrimes)
    (C : Type u) [CommRing C] [Algebra B C] [IsLocalization.AtPrime C p]
    [IsDomain C] [IsLocalRing C] : ValuationRing C := by
  have := IsLocalization.isNoetherianRing p.primeCompl C (inferInstance : IsNoetherianRing B)
  have hmap := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := C) p I hp
  rw [← IsLocalization.map_radical p.primeCompl, hI.radical, IsLocalization.AtPrime.map_eq_maximalIdeal p C] at hmap
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain C).out 5 2).mp
  rw [← hmap]
  infer_instance
/-- A prime ideal of the base cuts out a reduced fiber in a smooth algebra. -/
theorem radical_fiber_of_smooth (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.Smooth R B] (m : Ideal R) [m.IsPrime] : (m.map (algebraMap R B)).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced]
  have := isReduced_of_smooth (R ⧸ m) ((R ⧸ m) ⊗[R] B)
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B m
  exact isReduced_of_injective e e.injective
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false in
/-- At every point of the closed fiber of a smooth integral scheme over a DVR, an affine chart
contains a generalization with a valuation stalk in the same fiber. -/
theorem dense_valuation_stalks_in_closed_fiber (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (g : X ⟶ Spec (.of R)) [Smooth g] : Dense {x : g.fiber (closedPoint R) |
      ValuationRing (X.presheaf.stalk (g.fiberι (closedPoint R) x))} := by
  let j := g.fiberι (closedPoint R)
  have : IsPreimmersion j := inferInstanceAs (IsPreimmersion (g.fiberι (closedPoint R)))
  intro x
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := j x) (U := ⊤) (by simp)
  let B := Γ(X, U)
  have : Nonempty U := ⟨⟨j x, hx⟩⟩
  have : IsDomain B := AlgebraicGeometry.IsIntegral.component_integral U
  let φ := Spec.preimage (hU.fromSpec ≫ g)
  let : Algebra R B := φ.hom.toAlgebra
  have hc : Spec.map φ = hU.fromSpec ≫ g := Spec.map_preimage _
  have : Algebra.Smooth R B := by
    change φ.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    rw [hc]
    infer_instance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  let m := maximalIdeal R
  let I := m.map (algebraMap R B)
  let x' := hU.primeIdealOf ⟨j x, hx⟩
  have hx' : Spec.map φ x' = closedPoint R := by
    rw [hc, Scheme.Hom.comp_apply, hU.fromSpec_primeIdealOf]
    have he := Set.mem_range_self (f := j) x
    rwa [g.range_fiberι, Set.mem_preimage, Set.mem_singleton_iff] at he
  have hm : I ≤ x'.asIdeal := Ideal.map_le_iff_le_comap.mpr
    (le_of_eq (congrArg PrimeSpectrum.asIdeal hx').symm)
  obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le hm
  let y' : PrimeSpectrum B := ⟨p, hp.isPrime⟩
  have hy' : Spec.map φ y' = closedPoint R := by
    apply PrimeSpectrum.ext
    exact ((maximalIdeal.isMaximal R).eq_of_le (y'.comap φ.hom).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp hp.le)).symm
  let y := hU.fromSpec y'
  have hfiber : y ∈ Set.range j := by
    rw [g.range_fiberι]
    exact (congrArg (fun t : Spec B ⟶ Spec (.of R) => t y') hc.symm).trans hy'
  obtain ⟨b, hb⟩ := hfiber
  have hsp : b ⤳ x := by
    apply j.isEmbedding.isInducing.specializes_iff.mp
    have he : hU.fromSpec x' = j x := hU.fromSpec_primeIdealOf ⟨j x, hx⟩
    rw [hb, ← he]
    exact ((PrimeSpectrum.le_iff_specializes y' x').mp hpx).map hU.fromSpec.continuous
  apply hsp.mem_closed isClosed_closure (subset_closure ?_)
  change ValuationRing (X.presheaf.stalk (j b))
  rw [hb]
  have hy : y ∈ U := by
    change y ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self _
  let := X.presheaf.algebra_section_stalk (U := U) ⟨y, hy⟩
  have : p.IsPrime := hp.isPrime
  have : IsLocalization.AtPrime (X.presheaf.stalk y) p := hU.isLocalization_stalk' y' hy
  exact valuationRing_of_reduced_divisor I (radical_fiber_of_smooth R B m)
    p hp (X.presheaf.stalk y)
end Submission.Lib.AbelianHomExtension
