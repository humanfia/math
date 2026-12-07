import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.PrincipalStalks
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.GluingBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Polynomial
open scoped nonZeroDivisors
universe u
noncomputable section
private theorem branch_localization {A B C : Type*} [CommRing A] [CommRing B] [IsDomain B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (hfg : Function.Injective (f.prod g)) (b : A)
    (h₁ : f b ≠ 0) (h₂ : g b = 0) (hl : ∀ z : B, ∃ x : A, f x = f b*z) :
    letI := ((algebraMap B (Localization.Away (f b))).comp f).toAlgebra
    IsLocalization.Away b (Localization.Away (f b)) := by
  let S := Localization.Away (f b)
  let := ((algebraMap B S).comp f).toAlgebra
  have inj := IsLocalization.injective S (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero h₁))
  apply IsLocalization.Away.mk b (IsLocalization.Away.algebraMap_isUnit (f b))
  · intro z
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (f b) z
    obtain ⟨x,hx⟩ := hl a
    refine ⟨n+1,x,?_⟩
    change z*algebraMap B S (f b)^(n+1) = algebraMap B S (f x)
    rw [hx,map_mul,pow_succ,←mul_assoc,ha,mul_comm]
  · intro a c he
    have h : f a = f c := inj he
    refine ⟨1,?_⟩
    rw [pow_one]
    apply hfg
    apply Prod.ext
    · change f (b*a) = f (b*c)
      rw [map_mul,map_mul,h]
    · change g (b*a) = g (b*c)
      rw [map_mul,map_mul,h₂,zero_mul,zero_mul]
private theorem polynomial_origin {k : Type u} [Field k] (P : PrimeSpectrum k[X]) (hP : X ∈ P.asIdeal) :
    P.asIdeal = Ideal.span {X} := by
  have hm : (Ideal.span {(X : k[X])}).IsMaximal := by
    rw [← ker_constantCoeff]
    exact RingHom.ker_isMaximal_of_surjective _ (fun z ↦ ⟨C z,by simp⟩)
  exact (hm.eq_of_le P.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hP))).symm
/-- A branch open is integral and smooth, and contains at most one point
above the zero of a parameter which restricts to a positive power of X. -/
theorem branch_at_origin {A C k : Type u} [CommRing A] [CommRing C] [Field k]
    (f : A →+* k[X]) (g : A →+* C) (hfg : Function.Injective (f.prod g)) (b t : A)
    (h₁ : f b ≠ 0) (h₂ : g b = 0) (hl : ∀ z : k[X], ∃ x : A, f x = f b*z)
    {d : ℕ} (hd : f t = X^d) (x : PrimeSpectrum A) (hx : b ∉ x.asIdeal) (htx : t ∈ x.asIdeal) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ Spec (.of A)) (q : Y ⟶ Spec (.of k)),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ IsIntegral Y ∧ Smooth q ∧
        (∀ v : Y, PreValuationRing (Y.presheaf.stalk v)) ∧
        ∀ y : PrimeSpectrum A, y ∈ Set.range j → t ∈ y.asIdeal → y = x := by
  let S := Localization.Away (f b)
  let m := (algebraMap k[X] S).comp f
  let := m.toAlgebra
  have : IsLocalization.Away b S := branch_localization f g hfg b h₁ h₂ hl
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero h₁))
  let j := Spec.map (CommRingCat.ofHom m)
  have hj : IsOpenImmersion j := IsOpenImmersion.of_isLocalization b
  have hxm : x ∈ Set.range j := (PrimeSpectrum.localization_away_comap_range S b).symm ▸ hx
  let q := Spec.map (CommRingCat.ofHom (algebraMap k S))
  have : Algebra.Smooth k k[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv k (Fin 1))
  have : Algebra.Smooth k S := Algebra.Smooth.comp k k[X] S
  have hq : Smooth q := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have : IsPrincipalIdealRing S := principal_localization (Submonoid.powers (f b))
  refine ⟨Spec (.of S),j,q,hj,hxm,inferInstance,hq,principal_stalk S,?_⟩
  obtain ⟨v,rfl⟩ := hxm
  rintro _ ⟨w,rfl⟩ htw
  let liftP := PrimeSpectrum.comap (algebraMap k[X] S)
  have at_zero (P : PrimeSpectrum S) (h : t ∈ (j P).asIdeal) : X ∈ (liftP P).asIdeal := by
    apply (liftP P).isPrime.mem_of_pow_mem (n := d)
    rw [←hd]
    exact h
  have eq : liftP w = liftP v := PrimeSpectrum.ext ((polynomial_origin _ (at_zero w htw)).trans
    (polynomial_origin _ (at_zero v htx)).symm)
  exact congrArg (PrimeSpectrum.comap f) eq
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
