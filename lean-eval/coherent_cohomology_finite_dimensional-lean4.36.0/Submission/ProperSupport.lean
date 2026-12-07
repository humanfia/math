import Submission.ProperDevissage
import Submission.AffineAcyclicity
import Submission.AffineGenerators
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

open CategoryTheory AlgebraicGeometry PrimeSpectrum

namespace Submission.ProperSupport

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem tilde_isFinitePresentation_of_finite
    {R : CommRingCat.{0}} [IsNoetherianRing R]
    (N : ModuleCat R) [Module.Finite R N] :
    ((tilde.functor R).obj N).IsFinitePresentation := by
  let M := (tilde.functor R).obj N
  letI : M.IsQuasicoherent := inferInstance
  letI : Module.Finite R ((𝟭 (ModuleCat R)).obj N) := by
    change Module.Finite R N
    infer_instance
  letI : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) :=
    Module.Finite.equiv (tilde.toTildeΓNatIso.app N).toLinearEquiv
  exact
    Submission.ProjectiveMorphisms.isFinitePresentation_of_finite_global_sections_on_spec
      R M

theorem tilde_induction_on_prime_quotients
    {R : CommRingCat.{0}} [IsNoetherianRing R]
    (P : (Spec R).Modules → Prop)
    (hiso : ∀ {A B} (_ : A ≅ B), P A ↔ P B)
    (hzero : ∀ N : ModuleCat R, [Subsingleton N] →
      P ((tilde.functor R).obj N))
    (hprime : ∀ p : PrimeSpectrum R,
      P ((tilde.functor R).obj
        (ModuleCat.of R (R ⧸ p.asIdeal))))
    (hext : ∀ S : ShortComplex (ModuleCat R),
      (S.map (tilde.functor R)).ShortExact →
      [(S.map (tilde.functor R)).X₁.IsFinitePresentation] →
      [(S.map (tilde.functor R)).X₂.IsFinitePresentation] →
      [(S.map (tilde.functor R)).X₃.IsFinitePresentation] →
      P ((tilde.functor R).obj S.X₁) →
      P ((tilde.functor R).obj S.X₃) →
      P ((tilde.functor R).obj S.X₂))
    (N : ModuleCat R) [Module.Finite R N] :
    P ((tilde.functor R).obj N) := by
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R
    (M := N) (inferInstance : Module.Finite R N)
    (motive := fun M _ _ _ =>
      P ((tilde.functor R).obj (ModuleCat.of R M))) ?_ ?_ ?_
  · intro M _ _ _ _
    exact hzero (ModuleCat.of R M)
  · intro M _ _ _ p e
    exact (hiso ((tilde.functor R).mapIso
      (LinearEquiv.toModuleIso e))).mpr (hprime p)
  · intro M₁ _ _ _ M₂ _ _ _ M₃ _ _ _ f g hf hg hfg h₁ h₃
    let S :=
      ModuleCat.shortComplexOfCompEqZero f g
        hfg.linearMap_comp_eq_zero
    have hS : S.ShortExact :=
      ModuleCat.shortComplex_shortExact S hfg hf hg
    letI : (S.map (tilde.functor R)).X₁.IsFinitePresentation := by
      dsimp [S]
      exact tilde_isFinitePresentation_of_finite (ModuleCat.of R M₁)
    letI : (S.map (tilde.functor R)).X₂.IsFinitePresentation := by
      dsimp [S]
      exact tilde_isFinitePresentation_of_finite (ModuleCat.of R M₂)
    letI : (S.map (tilde.functor R)).X₃.IsFinitePresentation := by
      dsimp [S]
      exact tilde_isFinitePresentation_of_finite (ModuleCat.of R M₃)
    exact hext S (Submission.AffineAcyclicity.shortExact_tilde S hS)
      h₁ h₃

set_option maxHeartbeats 4000000 in
theorem affine_induction_on_prime_quotients
    {R : CommRingCat.{0}} [IsNoetherianRing R]
    (P : (Spec R).Modules → Prop)
    (hiso : ∀ {A B} (_ : A ≅ B), P A ↔ P B)
    (hzero : ∀ N : ModuleCat R, [Subsingleton N] →
      P ((tilde.functor R).obj N))
    (hprime : ∀ p : PrimeSpectrum R,
      P ((tilde.functor R).obj
        (ModuleCat.of R (R ⧸ p.asIdeal))))
    (hext : ∀ S : ShortComplex (ModuleCat R),
      (S.map (tilde.functor R)).ShortExact →
      [(S.map (tilde.functor R)).X₁.IsFinitePresentation] →
      [(S.map (tilde.functor R)).X₂.IsFinitePresentation] →
      [(S.map (tilde.functor R)).X₃.IsFinitePresentation] →
      P ((tilde.functor R).obj S.X₁) →
      P ((tilde.functor R).obj S.X₃) →
      P ((tilde.functor R).obj S.X₂))
    (M : (Spec R).Modules) [M.IsFinitePresentation] :
    P M := by
  letI : M.IsQuasicoherent := inferInstance
  obtain ⟨G, hG⟩ :=
    Submission.exists_finiteGeneratingSections_of_isFiniteType R M
  letI : G.IsFiniteType := hG
  let N : ModuleCat R := (moduleSpecΓFunctor (R := R)).obj M
  letI : Module.Finite R N :=
    Submission.Coherence.finiteModuleOfFiniteGeneratingSections M G
  have htilde :
      P ((tilde.functor R).obj N) :=
    tilde_induction_on_prime_quotients P hiso hzero hprime hext N
  haveI : IsIso M.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  exact (hiso (asIso M.fromTildeΓ)).mp htilde

theorem exists_clear_denominator_generic
    {R M N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    [Module.FinitePresentation R M]
    (φ : LocalizedModule ((⊥ : Ideal R).primeCompl) M →ₗ[R]
      LocalizedModule ((⊥ : Ideal R).primeCompl) N) :
    ∃ (ψ : M →ₗ[R] N) (s : (⊥ : Ideal R).primeCompl),
      LocalizedModule.mkLinearMap _ N ∘ₗ ψ =
        s • (φ ∘ₗ LocalizedModule.mkLinearMap _ M) :=
  Module.FinitePresentation.exists_lift_of_isLocalizedModule
    ((⊥ : Ideal R).primeCompl)
    (LocalizedModule.mkLinearMap _ N)
    (φ ∘ₗ LocalizedModule.mkLinearMap _ M)

theorem exists_principal_support_bound_coker
    {R M N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    [Module.Finite R N]
    (φ : M →ₗ[R] N)
    (hη : Function.Surjective
      (LocalizedModule.map ((⊥ : Ideal R).primeCompl) φ)) :
    ∃ a : R, a ≠ 0 ∧
      Module.support R (N ⧸ LinearMap.range φ) ⊆
        PrimeSpectrum.zeroLocus {a} ∧
      PrimeSpectrum.zeroLocus {a} ⊂ Set.univ := by
  obtain ⟨a, ha, hsurj⟩ :=
    Module.exists_localizedMap_away_surjective_of_localizedMap_atPrime_surjective
      (p := (⊥ : Ideal R)) φ hη
  have hane : a ≠ 0 := by
    simpa using ha
  refine ⟨a, hane, ?_, ?_⟩
  · apply LocalizedModule.subsingleton_iff_support_subset.mp
    exact
      (LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker
        (Submonoid.powers a) φ).mp hsurj
  · rw [Set.ssubset_univ_iff]
    intro htop
    have ha_nil : a ∈ nilradical R :=
      (PrimeSpectrum.zeroLocus_eq_univ_iff {a}).mp htop (by simp)
    rw [nilradical_eq_bot_iff.mpr inferInstance] at ha_nil
    exact hane (by simpa using ha_nil)

end Submission.ProperSupport
