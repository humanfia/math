import Mathlib
import Submission.Lib.CuspTangent
/-! Adapted from: here:o024 (eb3308a). -/
namespace Submission.Lib.NormalLineModel
open IsLocalRing Polynomial Algebra
open scoped Polynomial
noncomputable section
/-- A uniformizer is unramified as a local coordinate if the residue extension is separable. -/
theorem unramified_polynomial_of_uniformizer {k S : Type*} [Field k] [CommRing S] [IsLocalRing S]
    [Algebra k S] [Algebra k[X] S] [IsScalarTower k k[X] S] [Algebra.EssFiniteType k[X] S]
    [Algebra.IsSeparable k (ResidueField S)]
    (h : maximalIdeal S = Ideal.span {algebraMap k[X] S X}) :
    Algebra.FormallyUnramified k[X] S := by
  apply (Lib.CuspTangent.formallyUnramified_iff_tangent k[X] S).mpr
  apply subsingleton_of_forall_eq 0
  intro d
  let t := algebraMap k[X] S X
  have hmem : t ∈ maximalIdeal S := h ▸ Submodule.mem_span_singleton_self t
  have hzero (s : S) (hs : s ∈ maximalIdeal S) : d s = 0 := by
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp (h ▸ hs)
    rw [d.leibniz, d.map_algebraMap, smul_zero, add_zero, Algebra.smul_def]
    rw [ResidueField.algebraMap_eq, (residue_eq_zero_iff t).mpr hmem, zero_mul]
  ext1 x
  let P := minpoly k (residue S x)
  let ρ := IsScalarTower.toAlgHom k S (ResidueField S)
  have reduce_eval (F : k[X]) : residue S (aeval x F) = aeval (residue S x) F :=
    (aeval_algHom_apply ρ x F).symm
  have hP : aeval x P ∈ maximalIdeal S := (residue_eq_zero_iff _).mp
    ((reduce_eval P).trans (minpoly.aeval k (residue S x)))
  have hd := Derivation.comp_aeval_eq x (d.restrictScalars k) P
  change d (aeval x P) = aeval x P.derivative • d x at hd
  rw [hzero _ hP, Algebra.smul_def, ResidueField.algebraMap_eq, reduce_eval] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left <|
    (Algebra.IsSeparable.isSeparable k (residue S x)).aeval_derivative_ne_zero (minpoly.aeval k _)
/-- A nonzero closed point of a finite-type Dedekind domain admits an étale
polynomial coordinate over a perfect ground field. -/
theorem smoothAt_of_dedekind (k A : Type*) [Field k] [PerfectField k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [IsDedekindDomain A] (q : Ideal A) [q.IsMaximal]
    (hq : q ≠ ⊥) : Algebra.IsSmoothAt k q := by
  let S := Localization.AtPrime q
  have : IsDiscreteValuationRing S := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq S
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj q.primeCompl t
  have hu : Irreducible (algebraMap A S a) := hs ▸ (irreducible_mul_isUnit (IsLocalization.map_units S s)).mpr ht
  have ha : Transcendental k a := fun h ↦ hu.not_isUnit
    (((isAlgebraic_iff_isIntegral.mp h).map (IsScalarTower.toAlgHom k A S)).isUnit hu.ne_zero)
  let : Algebra k[X] A := (aeval (R := k) a).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun z => (aeval_C a z).symm
  have : Algebra.FiniteType k[X] A := .of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation k[X] A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.IsTorsionFree k[X] A := Module.isTorsionFree_iff_smul_eq_zero.mpr fun p x h ↦ by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun h => (transcendental_iff_injective.mp ha) (h.trans (map_zero _).symm)) id
  let : Field (A ⧸ q) := Ideal.Quotient.field q
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ q)
  have : Module.Finite k q.ResidueField := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom k (A ⧸ q) q.ResidueField).toLinearMap q.bijective_algebraMap_quotient_residueField.2
  have : IsScalarTower k k[X] S := IsScalarTower.to₁₂₄ k k[X] A S
  have htq : algebraMap k[X] S X = algebraMap A S a := by
    rw [IsScalarTower.algebraMap_apply k[X] A S]
    exact congrArg (algebraMap A S) (aeval_X a)
  have : Algebra.IsUnramifiedAt k[X] q := unramified_polynomial_of_uniformizer (k := k)
    (htq.symm ▸ hu.maximalIdeal_eq)
  have : Algebra.IsEtaleAt k[X] q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q
  have : Algebra.FormallyEtale k[X] S := ‹Algebra.IsEtaleAt k[X] q›
  exact Algebra.FormallySmooth.comp k k[X] S
/-- An affine normal curve of finite type over a perfect field is smooth.
The statement includes the dimension-zero case. -/
theorem smooth_of_dedekind (k A : Type*) [Field k] [PerfectField k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [IsDedekindDomain A] : Algebra.Smooth k A := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  by_cases hf : IsField A
  · let := hf.toField
    exact ⟨Algebra.FormallySmooth.of_perfectField, inferInstance⟩
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun x ↦ ?_), inferInstance⟩
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
  have hn : m ≠ ⊥ := fun h => hf (Ring.isField_iff_maximal_bot.mpr (h ▸ hm))
  have hs : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus k A := smoothAt_of_dedekind k A m hn
  exact ((PrimeSpectrum.le_iff_specializes x ⟨m, hm.isPrime⟩).mp hle).mem_open Algebra.isOpen_smoothLocus hs
end
end Submission.Lib.NormalLineModel
