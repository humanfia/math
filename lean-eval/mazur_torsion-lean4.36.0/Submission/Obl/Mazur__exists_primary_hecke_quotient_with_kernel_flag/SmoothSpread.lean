import Mathlib
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SmoothSpread
open Algebra PrimeSpectrum
open scoped TensorProduct nonZeroDivisors
noncomputable section
variable {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
/-- A closed set missing the localized spectrum is disjoint from a
principal open defined by a member of the original multiplicative set. -/
theorem basicOpen_of_localization (M : Submonoid R) (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalization (algebraMapSubmonoid A M) B] (U : Set (PrimeSpectrum A)) (hU : IsOpen U)
    (h : Set.range (comap (algebraMap A B)) ⊆ U) :
    ∃ d : M, (basicOpen (algebraMap R A d.val) : Set (PrimeSpectrum A)) ⊆ U := by
  classical
  obtain ⟨I,hI⟩ := (isClosed_iff_zeroLocus_ideal _).mp hU.isClosed_compl
  let N := algebraMapSubmonoid A M
  have hdis : ¬Disjoint (I : Set A) (N : Set A) := by
    intro hd
    obtain ⟨P,hP,hIP,hPN⟩ := I.exists_le_prime_disjoint N hd
    let x : PrimeSpectrum A := ⟨P,hP⟩
    have hx : x ∈ Set.range (comap (algebraMap A B)) := by
      rw [localization_comap_range B N]
      exact hPN.symm
    have : x ∈ Uᶜ := hI ▸ hIP
    exact this (h hx)
  obtain ⟨_,ha,⟨d,hd,rfl⟩⟩ := Set.not_disjoint_iff.mp hdis
  refine ⟨⟨d,hd⟩, fun x hx ↦ by_contra fun hn ↦ ?_⟩
  have he : x ∈ zeroLocus (I : Set A) := hI ▸ (show x ∈ Uᶜ from hn)
  exact hx (he ha)
/-- The smooth locus contains the full inverse image of one nonempty
principal open of the base if the generic fiber algebra is smooth. -/
theorem smooth_away [IsDomain R] [FinitePresentation R A] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] [FormallySmooth K (K ⊗[R] A)] :
    ∃ d : R, d ≠ 0 ∧ Algebra.Smooth R (Localization.Away (algebraMap R A d)) := by
  let B := K ⊗[R] A
  let N := algebraMapSubmonoid A R⁰
  let : Algebra A B := TensorProduct.rightAlgebra
  have : IsLocalization N B := IsLocalization.tensorRight K R⁰
  have : FormallySmooth R K := FormallySmooth.of_isLocalization R⁰
  have : FormallySmooth R B := FormallySmooth.comp R K B
  have h : Set.range (comap (algebraMap A B)) ⊆ smoothLocus R A := by
    rintro _ ⟨p,rfl⟩
    let q := p.asIdeal.comap (algebraMap A B)
    let D := Localization.AtPrime p.asIdeal
    have : IsLocalization.AtPrime D q :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization N D p.asIdeal
    let e := (IsLocalization.algEquiv q.primeCompl D (Localization.AtPrime q)).restrictScalars R
    exact (FormallySmooth.iff_of_equiv e).mp (inferInstanceAs (FormallySmooth R (Localization.AtPrime p.asIdeal)))
  obtain ⟨d,hd⟩ := basicOpen_of_localization A R⁰ B _ (isOpen_smoothLocus (R := R) (A := A)) h
  exact ⟨d,nonZeroDivisors.ne_zero d.property,basicOpen_subset_smoothLocus_iff_smooth.mp hd⟩
/-- The same denominator works after arbitrary changes of the coefficient
ring, including reduction to residue fields. -/
theorem smooth_baseChange [IsDomain R] [FinitePresentation R A] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] [FormallySmooth K (K ⊗[R] A)] :
    ∃ d : R, d ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra R S], IsUnit (algebraMap R S d) →
      Algebra.Smooth S (S ⊗[R] A) := by
  obtain ⟨d,hd,hs⟩ := smooth_away (R := R) A K
  refine ⟨d,hd,fun S _ _ hu ↦ ?_⟩
  let b := algebraMap R A d
  let T := S ⊗[R] A
  let x : T := (1 : S) ⊗ₜ[R] b
  have e : x = algebraMap S T (algebraMap R S d) := by
    change (1 : S) ⊗ₜ[R] (algebraMap R A d) = (algebraMap R S d) ⊗ₜ[R] (1 : A)
    simpa only [Algebra.smul_def, mul_one] using
      (TensorProduct.smul_tmul (R := R) d (1 : S) (1 : A)).symm
  have hx : IsUnit x := e ▸ hu.map (algebraMap S T)
  let eqv := IsLocalization.Away.tensorProductEquivTMulRight R S b (Localization.Away b)
  let cancel := (IsLocalization.atUnit T (Localization.Away x) x hx).restrictScalars S
  exact Algebra.Smooth.of_equiv (eqv.trans cancel.symm)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SmoothSpread
