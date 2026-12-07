import Submission.Obl.Mazur__prime_chart_smooth_at_cusps.CuspDifferential
namespace Submission.Obl.Mazur__prime_chart_smooth_at_cusps
open Polynomial IsLocalRing Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.CuspTangent Submission.Obl.Mazur__x0_section_reducing_to_infinity
noncomputable section
/-- Lift a simple root over a square-zero thickening and then extend the lifted
evaluation to the normalization by clearing denominators with its derivative. -/
private theorem formallySmooth_of_simple_normalization {A N S : Type*}
    [CommRing A] [CommRing N] [CommRing S] [Algebra A N] [Algebra N S] [Algebra A S]
    [IsScalarTower A N S] (M : Submonoid N) [IsLocalization M S]
    (z : N) (Q : A[X]) (hmonic : Q.Monic) (hQ : aeval z Q = 0)
    (hker : ∀ P : A[X], aeval z P = 0 → Q ∣ P)
    (hu : IsUnit (algebraMap N S (aeval z Q.derivative)))
    (hden : ∀ b : N, ∃ P : A[X], aeval z P = aeval z Q.derivative * b) :
    Algebra.FormallySmooth A S := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI φ
  let g := IsScalarTower.toAlgHom A N S
  let ρ := Ideal.Quotient.mkₐ A I
  let H : StandardEtalePair A := ⟨Q, hmonic, Q.derivative, 1, 0, 1, by simp⟩
  have hg : H.HasMap (g z) := by
    change aeval (g z) Q = 0 ∧ IsUnit (aeval (g z) Q.derivative)
    rw [aeval_algHom_apply g, aeval_algHom_apply g, hQ, map_zero]
    exact ⟨rfl, hu⟩
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (φ (g z))
  obtain ⟨ε, ⟨hε, hw⟩, _⟩ := H.existsUnique_hasMap_of_hasMap_quotient_of_sq_eq_bot I hI x
    (hx ▸ hg.map φ)
  let w := x + ε
  have hred : ρ w = φ (g z) := by
    change Ideal.Quotient.mk I (x + ε) = _
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hε, add_zero, hx]
  have hwQ : aeval w Q = 0 := hw.1
  have hwu : IsUnit (aeval w Q.derivative) := hw.2
  have hcompat (P T : A[X]) (h : aeval z P = aeval z T) : aeval w P = aeval w T := by
    obtain ⟨D, hD⟩ := hker (P-T) (by rw [map_sub, h, sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub, hD, map_mul, hwQ, zero_mul]
  obtain ⟨y, hy⟩ := extend_of_denominator (aeval z).toRingHom (aeval w).toRingHom Q.derivative
    hcompat hwu hden
  have he (P : A[X]) : y (aeval z P) = aeval w P := RingHom.congr_fun hy P
  let Y : N →ₐ[A] B := { y with commutes' r := by simpa using he (C r) }
  have hp (P : A[X]) : ρ (Y (aeval z P)) = φ (g (aeval z P)) := by
    change ρ (y _) = _
    rw [he, ← aeval_algHom_apply ρ, hred, aeval_algHom_apply φ, aeval_algHom_apply g]
  have hres (b : N) : ρ (Y b) = φ (g b) := by
    obtain ⟨P, hP⟩ := hden b
    apply (hu.map φ).mul_left_cancel
    change φ (g (aeval z Q.derivative)) * ρ (Y b) = φ (g (aeval z Q.derivative)) * φ (g b)
    calc
      _ = ρ (Y (aeval z P)) := by rw [hP, map_mul, map_mul, hp]
      _ = φ (g (aeval z P)) := hp P
      _ = _ := by rw [hP, map_mul, map_mul]
  have hunit (u : M) : IsUnit (Y u.val) :=
    (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩).mp <|
      show IsUnit (ρ (Y u.val)) by rw [hres]; exact (IsLocalization.map_units S u).map φ
  refine ⟨IsLocalization.liftAlgHom hunit, IsLocalization.algHom_ext M ?_⟩
  ext b
  change ρ (IsLocalization.lift hunit (algebraMap N S b)) = φ (g b)
  rw [IsLocalization.lift_eq]
  exact hres b
/-- The normalized reciprocal-j morphism is formally étale in the special cusp stalk. -/
theorem lineGerm_formallyEtale (p : ℕ) [Fact p.Prime] : (lineGerm p).FormallyEtale := by
  obtain ⟨Q, hmonic, hzero, hdiv, hu, hden⟩ := cusp_minpoly_presentation p
  let := (lineGerm p).toAlgebra
  have : IsScalarTower reciprocalLine (chartAlgebra p) (cuspStalk p) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyUnramified reciprocalLine (cuspStalk p) := lineGerm_formallyUnramified p
  have := formallySmooth_of_simple_normalization (S := cuspStalk p) (cuspPoint p).asIdeal.primeCompl
    (cuspCoordinate p) Q hmonic hzero hdiv hu hden
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
/-- A basic open neighborhood of the special cusp is étale over the reciprocal-j line. -/
theorem exists_etale_cusp_neighborhood (p : ℕ) [Fact p.Prime] :
    ∃ b ∉ (cuspPoint p).asIdeal, Algebra.Etale reciprocalLine (Localization.Away b) := by
  let m := (cuspPoint p).asIdeal
  let := (lineGerm p).toAlgebra
  have : IsScalarTower reciprocalLine (chartAlgebra p) (cuspStalk p) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyEtale reciprocalLine (cuspStalk p) := lineGerm_formallyEtale p
  let e := IsLocalization.algEquiv m.primeCompl (cuspStalk p) (Localization.AtPrime m)
  have : Algebra.IsEtaleAt reciprocalLine m := Algebra.FormallyEtale.of_equiv (e.restrictScalars reciprocalLine)
  have := baseRing_noetherian
  have : IsNoetherianRing reciprocalLine :=
    isNoetherianRing_of_surjective _ _ reciprocalLineEquiv.toRingHom reciprocalLineEquiv.surjective
  have := chart_module_finite p
  have : Algebra.FinitePresentation reciprocalLine (chartAlgebra p) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.exists_etale_of_isEtaleAt m
end
end Submission.Obl.Mazur__prime_chart_smooth_at_cusps
