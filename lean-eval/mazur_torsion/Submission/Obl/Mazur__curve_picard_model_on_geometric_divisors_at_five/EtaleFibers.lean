import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PolynomialFibers
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace EtaleFibers
open Polynomial IsLocalRing Module TensorProduct Algebra.TensorProduct PolynomialFibers
open scoped Polynomial TensorProduct
universe u
noncomputable section
variable {R M : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing M] [Algebra R M] [Algebra R[X] M] [IsScalarTower R R[X] M]
  [Module.Finite R[X] M] [IsDomain (reduced (R := R) (M := M))]
  (hN : ¬IsField (reduced (R := R) (M := M)))
local instance verticalPrime : (RingHom.ker (reduce (R := R) (M := M))).IsPrime := RingHom.ker_isPrime _
include hN
theorem under_vertical : (RingHom.ker (reduce (R := R) (M := M))).under R[X] =
    RingHom.ker (Polynomial.mapRingHom (residue R)) := by
  let g := reducedParam (R := R) (M := M)
  let := g.toAlgebra
  have : Module.Finite (ResidueField R)[X] (reduced (R := R) (M := M)) := finite_reducedParam
  have hi : Function.Injective g := injective_over_polynomial (k := ResidueField R) hN
  ext a
  change ((reduce (R := R)).comp (algebraMap R[X] M)) a = 0 ↔ _
  rw [← RingHom.congr_fun (param_reduction (R := R) (M := M)) a]
  exact map_eq_zero_iff g hi
theorem eq_vertical (Q : Ideal M) [Q.IsPrime]
    (hQ : Q.under R[X] = RingHom.ker (Polynomial.mapRingHom (residue R))) :
    RingHom.ker (reduce (R := R) (M := M)) = Q := by
  let P := RingHom.ker (reduce (R := R) (M := M))
  have : P.IsPrime := RingHom.ker_isPrime _
  apply Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R[X])
  · rw [reduce_ker,Ideal.map_le_iff_le_comap]
    intro r hr
    have hc : C r ∈ Q.under R[X] := by
      rw [hQ]
      change map (residue R) (C r) = 0
      rw [map_C, C_eq_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hr
    change algebraMap R M r ∈ Q
    rw [IsScalarTower.algebraMap_apply R R[X] M r]
    exact hc
  · exact (under_vertical hN).trans hQ.symm
theorem unramified_open
    (hu : Algebra.IsUnramifiedAt R[X] (RingHom.ker (reduce (R := R) (M := M)))) :
    ∃ h : R[X], h.map (residue R) ≠ 0 ∧
      ↑(PrimeSpectrum.basicOpen (algebraMap R[X] M h)) ⊆ Algebra.unramifiedLocus R[X] M := by
  let α := algebraMap R[X] M
  let p : PrimeSpectrum R[X] := ⟨RingHom.ker (Polynomial.mapRingHom (residue R)),RingHom.ker_isPrime _⟩
  let bad := (Algebra.unramifiedLocus R[X] M)ᶜ
  let closed := PrimeSpectrum.comap α '' bad
  have hc : IsClosed closed :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral α (algebraMap_isIntegral_iff.mpr inferInstance)
      bad Algebra.isOpen_unramifiedLocus.isClosed_compl
  have hp : p ∈ closedᶜ := by
    rintro ⟨Q,hb,he⟩
    have h := eq_vertical hN Q.asIdeal (congrArg PrimeSpectrum.asIdeal he)
    let v : PrimeSpectrum M := ⟨RingHom.ker (reduce (R := R)),verticalPrime⟩
    have hv : v ∈ Algebra.unramifiedLocus R[X] M := hu
    exact hb ((show v = Q from PrimeSpectrum.ext h) ▸ hv)
  obtain ⟨_, ⟨_,⟨h,rfl⟩,rfl⟩,hm,hs⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp hc.isOpen_compl
  refine ⟨h,hm,?_⟩
  intro Q hQ
  by_contra hb
  exact hs (show PrimeSpectrum.comap α Q ∈ PrimeSpectrum.basicOpen h from hQ) ⟨Q,hb,rfl⟩
theorem etale_open [Module.IsTorsionFree R M]
    (hu : Algebra.IsUnramifiedAt R[X] (RingHom.ker (reduce (R := R) (M := M)))) :
    ∃ h : R[X], h.map (residue R) ≠ 0 ∧
      Algebra.Etale (Localization.Away h) ((Localization.Away h) ⊗[R[X]] M) := by
  obtain ⟨b,hb,hU⟩ := unramified_open hN hu
  obtain ⟨s,hs,hflat⟩ := universally_flat_away hN
  let h := b * s
  let L := Localization.Away h
  let N := L ⊗[R[X]] M
  let α := algebraMap R[X] M
  have hred : h.map (residue R) ≠ 0 := by simpa [h,hs] using hb
  have hunit : IsUnit (algebraMap R[X] L b * algebraMap R[X] L s) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S := L) h
  have : Flat L N := hflat L (isUnit_of_mul_isUnit_right hunit)
  have hsub : ↑(PrimeSpectrum.basicOpen (α h)) ⊆ Algebra.unramifiedLocus R[X] M := by
    intro P hp
    exact hU (fun hm ↦ hp (show α h ∈ P.asIdeal by rw [show α h = α b * α s from map_mul ..]; exact P.asIdeal.mul_mem_right _ hm))
  have := Algebra.basicOpen_subset_unramifiedLocus_iff.mp hsub
  let := Algebra.TensorProduct.rightAlgebra (R := R[X]) (A := L) (B := M)
  let e : N ≃ₐ[R[X]] _ := (IsLocalization.Away.tensorRightEquiv M h (A := L)).restrictScalars R[X]
  have : Algebra.FormallyUnramified R[X] N := Algebra.FormallyUnramified.of_equiv e.symm
  have : Algebra.FormallyUnramified L N := Algebra.FormallyUnramified.of_restrictScalars R[X] L N
  have : Algebra.FinitePresentation L N := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨h,hred,Algebra.Etale.of_formallyUnramified_of_flat⟩
end
end EtaleFibers
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
