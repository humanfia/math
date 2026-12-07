import Submission.ProperSupport
import Mathlib.RingTheory.Localization.Ideal

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry

namespace Submission.ProperSupport

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {R A M Mₛ : Type*}
variable [CommRing R] (S : Submonoid R)
variable [CommRing A] [Algebra R A] [IsLocalization S A]
variable [AddCommGroup M] [Module R M] [Module.Finite R M]
variable [AddCommGroup Mₛ] [Module R Mₛ] [Module A Mₛ]
variable [IsScalarTower R A Mₛ]
variable (f : M →ₗ[R] Mₛ) [IsLocalizedModule S f]

include S f in
omit [Module.Finite R M] in
private lemma algebraMap_mem_annihilator_of_mem_annihilator
    {r : R} (hr : r ∈ Module.annihilator R M) :
    algebraMap R A r ∈ Module.annihilator A Mₛ := by
  rw [Module.mem_annihilator]
  intro y
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj S f y
  have hsA : algebraMap R A s • y = f m := by
    rw [IsScalarTower.algebraMap_smul A]
    simpa only [Submonoid.smul_def] using hs
  apply (IsLocalization.map_units A s).smul_bijective.injective
  change algebraMap R A s • (algebraMap R A r • y) =
    algebraMap R A s • 0
  rw [smul_zero, ← smul_assoc]
  change (algebraMap R A s * algebraMap R A r) • y = 0
  rw [mul_comm, mul_smul, hsA, IsScalarTower.algebraMap_smul A, ← f.map_smul,
    Module.mem_annihilator.mp hr m, map_zero]

include S f in
theorem map_annihilator_eq_of_isLocalizedModule :
    (Module.annihilator R M).map (algebraMap R A) =
      Module.annihilator A Mₛ := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨r, s⟩, hrs⟩ :=
      (IsLocalization.mem_map_algebraMap_iff S A).mp hz
    rw [Module.mem_annihilator]
    intro y
    apply (IsLocalization.map_units A s).smul_bijective.injective
    change algebraMap R A s • (z • y) = algebraMap R A s • 0
    rw [smul_zero, ← smul_assoc]
    change (algebraMap R A s * z) • y = 0
    rw [mul_comm (algebraMap R A s) z, hrs]
    exact Module.mem_annihilator.mp
      (algebraMap_mem_annihilator_of_mem_annihilator S f r.2) y
  · intro z hz
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj S z
    have hr :
        algebraMap R A r ∈ Module.annihilator A Mₛ := by
      rw [Module.mem_annihilator]
      intro y
      rw [← hrs, mul_smul]
      exact Module.mem_annihilator.mp hz
        (algebraMap R A s • y)
    have hmaps :
        f.comp (r • LinearMap.id) = f.comp (0 : M →ₗ[R] M) := by
      ext m
      change f (r • m) = f 0
      rw [map_zero, LinearMap.map_smul_of_tower]
      rw [← IsScalarTower.algebraMap_smul A r (f m)]
      exact Module.mem_annihilator.mp hr (f m)
    obtain ⟨t, ht⟩ :=
      Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule
        S f (r • LinearMap.id) (0 : M →ₗ[R] M) hmaps
    have htr : (t : R) * r ∈ Module.annihilator R M := by
      rw [Module.mem_annihilator]
      intro m
      have hm := LinearMap.congr_fun ht m
      simpa only [LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.zero_apply, smul_zero, Submonoid.smul_def, mul_smul] using hm
    have hzmk : z = IsLocalization.mk' A r s := by
      apply (IsLocalization.map_units A s).mul_left_cancel
      rw [mul_comm (algebraMap R A s) z, hrs, IsLocalization.mk'_spec']
    rw [hzmk, IsLocalization.mk'_mem_map_algebraMap_iff]
    exact ⟨t, t.2, htr⟩

theorem support_eq_univ_of_generic_mem
    {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hη : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈
      Module.support R M) :
    Module.support R M = Set.univ := by
  rw [Module.support_eq_zeroLocus]
  apply Set.eq_univ_of_univ_subset
  intro p _
  rw [PrimeSpectrum.mem_zeroLocus]
  have hbot :
      Module.annihilator R M ≤
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R).asIdeal := by
    intro r hr
    rw [Ideal.mem_bot]
    have hηzero :
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈
          PrimeSpectrum.zeroLocus (Module.annihilator R M) := by
      simpa only [Module.support_eq_zeroLocus] using hη
    exact Ideal.mem_bot.mp
      (((PrimeSpectrum.mem_zeroLocus _ _).mp hηzero) hr)
  exact hbot.trans bot_le

theorem support_ssubset_univ_of_generic_notMem
    {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M]
    (hη : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∉
      Module.support R M) :
    Module.support R M ⊂ Set.univ := by
  rw [Set.ssubset_univ_iff]
  exact fun h => hη (h.ge (Set.mem_univ _))

theorem mem_support_iff_tilde_stalk_nontrivial
    {R : CommRingCat.{0}} (M : ModuleCat R) (p : PrimeSpectrum R) :
    p ∈ Module.support R M ↔
      Nontrivial ((tilde M).presheaf.stalk p) := by
  let e :=
    IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
      (tilde.toStalk M p).hom
  constructor
  · intro _
    letI : Nontrivial
        ↑(ModuleCat.of R (LocalizedModule p.asIdeal.primeCompl M)) := by
      exact (Module.mem_support_iff.mp ‹_›)
    change Nontrivial
      ↑(ModuleCat.of R ((tilde M).presheaf.stalk p))
    exact e.toEquiv.injective.nontrivial
  · intro _
    letI : Nontrivial
        ↑(ModuleCat.of R ((tilde M).presheaf.stalk p)) := by
      exact ‹_›
    apply Module.mem_support_iff.mpr
    change Nontrivial
      ↑(ModuleCat.of R (LocalizedModule p.asIdeal.primeCompl M))
    exact e.toEquiv.symm.injective.nontrivial

end

end Submission.ProperSupport
