import Mathlib
namespace Submission.Obl.Mazur__prime_level_chart_albanese
open AlgebraicGeometry CategoryTheory IsLocalRing TensorProduct
private theorem valuative_of_cotangent_line (K P : Type*) [Field K] [CommRing P]
    [IsDomain P] [IsLocalRing P] [IsNoetherianRing P] [Algebra K P]
    [Algebra.FormallySmooth K P] [Algebra.FormallySmooth K (ResidueField P)]
    (e : Ω[P⁄K] ≃ₗ[P] P) : ValuationRing P := by
  let k := ResidueField P
  have hi : Function.Injective (KaehlerDifferential.kerCotangentToTensor K P (ResidueField P)) :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (R := K) (P := P) (A := ResidueField P)
      residue_surjective).mpr inferInstance
  have H : ∃ f : CotangentSpace P →ₗ[P] k ⊗[P] Ω[P⁄K], Function.Injective f := by
    change ∃ f : (maximalIdeal P).Cotangent →ₗ[P] _, Function.Injective f
    rw [← ker_residue (R := P)]
    exact ⟨_, hi⟩
  obtain ⟨f, hf⟩ := H
  let m := f.extendScalarsOfSurjective (S := k) (residue_surjective (R := P))
  let equiv := e.baseChange P k _ _ ≪≫ₗ AlgebraTensorModule.rid P k k
  have hdim := LinearMap.finrank_le_finrank_of_injective
    (f := equiv.toLinearMap ∘ₗ m) (equiv.injective.comp hf)
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain P).out 6 2).mp
  simpa [k] using hdim
/-- Any local domain obtained by localizing a standard smooth curve algebra
over a perfect field is a valuation ring. -/
theorem valuationRing_of_smooth_curve_localization (K A P : Type*) [Field K] [PerfectField K]
    [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.IsStandardSmoothOfRelativeDimension 1 K A]
    [CommRing P] [IsDomain P] [IsLocalRing P] [Algebra A P] (M : Submonoid A)
    [IsLocalization M P] : ValuationRing P := by
  let : Algebra K P := ((algebraMap A P).comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A P := IsScalarTower.of_algebraMap_eq' rfl
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := K) (S := A) 1
  have : Algebra.FormallyEtale A P := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallySmooth K P := Algebra.FormallySmooth.comp K A P
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherianRing P := IsLocalization.isNoetherianRing M P inferInstance
  have : Algebra.EssFiniteType A P := Algebra.EssFiniteType.of_isLocalization P M
  have : Algebra.EssFiniteType K P := Algebra.EssFiniteType.comp K A P
  have : Algebra.EssFiniteType K (ResidueField P) :=
    inferInstanceAs (Algebra.EssFiniteType K (P ⧸ maximalIdeal P))
  have hrank : Module.rank A Ω[A⁄K] = 1 := by
    simpa using (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      (R := K) (S := A) 1)
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_rank_eq_one.mpr hrank
  exact valuative_of_cotangent_line K P
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A P).symm ≪≫ₗ
      e.symm.baseChange A P _ _ ≪≫ₗ AlgebraTensorModule.rid A P P)
/-- The local ring at any point of a smooth integral curve over a perfect
field is a valuation ring, including the field at the generic point. -/
theorem valuationRing_stalk_of_smooth_curve {K : Type*} [Field K] [PerfectField K]
    {C : Scheme} [IsIntegral C] (s : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 s]
    (x : C) : ValuationRing (C.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hx, hVU, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (f := s) (n := 1) x
  have ht : U = ⊤ := top_unique fun y _ ↦ Subsingleton.elim (s x) y ▸ hVU hx
  subst U
  let : Field Γ(Spec (.of K), ⊤) := (isField_of_isIntegral_of_subsingleton _).toField
  have : PerfectField Γ(Spec (.of K), ⊤) :=
    PerfectField.of_ringEquiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  let := (s.appLE ⊤ V hVU).hom.toAlgebra
  have : Nonempty V := ⟨x, hx⟩
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of K), ⊤) Γ(C, V) := hs
  let := TopCat.Presheaf.algebra_section_stalk C.presheaf (⟨x, hx⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hx⟩
  exact valuationRing_of_smooth_curve_localization Γ(Spec (.of K), ⊤) Γ(C, V)
    (C.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
end Submission.Obl.Mazur__prime_level_chart_albanese
