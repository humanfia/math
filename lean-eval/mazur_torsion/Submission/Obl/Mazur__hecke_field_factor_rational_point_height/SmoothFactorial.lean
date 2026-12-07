import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SeriesFactorial
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.FactorialDescent
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.NormalSchemes
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.TensorProduct.MvPolynomial
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SmoothFactorial
open Algebra IsLocalRing
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K] {σ : Type}
private def translate (w : σ → K) : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (w i))
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i - MvPolynomial.C (w i))
    (by ext; simp) (by ext; simp)
variable [Algebra k K] [Finite σ]
private def centered (w : σ → K) : MvPolynomial σ k →+* MvPowerSeries σ K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((translate w).toRingHom.comp (MvPolynomial.map (algebraMap k K)))
private theorem centered_flat (w : σ → K) : (centered (k := k) w).Flat := by
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := k) (S := K)
  have h := RingHom.Flat.isStableUnderBaseChange k K (MvPolynomial σ k) (MvPolynomial σ K)
    (RingHom.Flat.of_isField (Field.toIsField k) _)
  let I := MvPolynomial.idealOfVars σ K
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv σ K).toRingEquiv
  have he : e.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom = algebraMap _ (AdicCompletion I _) := by
    apply RingHom.ext
    intro p
    exact MvPowerSeries.toAdicCompletion_coe p
  have hcoe := (RingHom.Flat.comp_iff_of_bijective_left (f := MvPolynomial.coeToMvPowerSeries.ringHom)
    (g := e.toRingHom) e.bijective).mp (he ▸ RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact (h.comp (.of_bijective (translate w).bijective)).comp hcoe
omit [Finite σ] in
private theorem centered_constant (w : σ → K) : MvPowerSeries.constantCoeff.comp (centered (k := k) w) =
    MvPolynomial.eval₂Hom (algebraMap k K) w := by
  apply MvPolynomial.ringHom_ext <;> intro i <;> simp [centered,translate]
variable (k) [Infinite k] {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra k R]
/-- The residue map of a formally étale local polynomial chart lifts through
the centered formal series ring. Unramifiedness makes the lift flat. -/
theorem of_chart (n : ℕ) [Algebra (MvPolynomial (Fin n) k) R]
    [IsScalarTower k (MvPolynomial (Fin n) k) R]
    [FormallyEtale (MvPolynomial (Fin n) k) R] [EssFiniteType (MvPolynomial (Fin n) k) R] :
    UniqueFactorizationMonoid R := by
  let P := MvPolynomial (Fin n) k
  let K := ResidueField R
  let B := MvPowerSeries (Fin n) K
  let a := (residue R).comp (algebraMap P R)
  let w (i : Fin n) := a (MvPolynomial.X i)
  let f := centered (k := k) w
  let : Algebra P B := f.toAlgebra
  let : Module P B := Algebra.toModule
  have eq : MvPowerSeries.constantCoeff.comp f = a := by
    rw [show f = centered (k := k) w from rfl,centered_constant]
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [MvPolynomial.eval₂Hom_C]
      change (algebraMap k K) r = (residue R) (algebraMap P R (algebraMap k P r))
      rw [← IsScalarTower.algebraMap_apply k P R]
      rfl
    · intro i
      simp [w]
  let m := maximalIdeal B
  have : IsAdicComplete m B := by change IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) K)) _; rw [SeriesFactorial.maximal_vars]; infer_instance
  have constant (x : B) : Ideal.Quotient.mk m x = Ideal.Quotient.mk m (MvPowerSeries.C (MvPowerSeries.constantCoeff x)) := by
    apply Ideal.Quotient.eq.mpr
    intro hu
    have h := MvPowerSeries.isUnit_iff_constantCoeff.mp hu
    simp only [map_sub,MvPowerSeries.constantCoeff_C,sub_self,not_isUnit_zero] at h
  let g : R →ₐ[P] B ⧸ m := {
    toRingHom := (Ideal.Quotient.mk m).comp (MvPowerSeries.C.comp (residue R))
    commutes' r := by
      change Ideal.Quotient.mk m (MvPowerSeries.C (a r)) = Ideal.Quotient.mk m (f r)
      rw [← RingHom.congr_fun eq r]
      exact (constant _).symm }
  obtain ⟨s,hs⟩ := FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete g
  let : Algebra R B := s.toRingHom.toAlgebra
  let : Module R B := Algebra.toModule
  have : IsScalarTower P R B := IsScalarTower.of_algebraMap_eq fun x ↦ (s.commutes x).symm
  have : Module.Flat P B := centered_flat (k := k) w
  have : Module.Flat R B := FormallyUnramified.flat_of_restrictScalars P R B
  have : IsLocalHom (algebraMap R B) := ⟨fun x hx ↦ by
    by_contra h
    have h₀ : residue R x = 0 := (residue_eq_zero_iff _).mpr h
    have hq := DFunLike.congr_fun hs x
    change Ideal.Quotient.mk m (s x) = Ideal.Quotient.mk m (MvPowerSeries.C (residue R x)) at hq
    rw [h₀,map_zero,map_zero,Ideal.Quotient.eq_zero_iff_mem] at hq
    exact hq hx⟩
  have : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsDomain B := NoZeroDivisors.to_isDomain _
  have : Infinite K := Infinite.of_injective _ (algebraMap k K).injective
  have : UniqueFactorizationMonoid B := SeriesFactorial.factorial K n
  exact FactorialDescent.factorial R B
/-- Localization of a smooth affine algebra over an infinite field is
factorial at each prime. The smooth chart can be chosen at that prime. -/
theorem at_prime (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (Q : Ideal A) [Q.IsPrime] (T : Type u) [CommRing T] [IsLocalRing T]
    [IsDomain T] [IsNoetherianRing T] [Algebra A T] [IsLocalization.AtPrime T Q] :
    UniqueFactorizationMonoid T := by
  obtain ⟨b,hb,n,alg,ht,hét⟩ := IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := Q)
  let B := Localization.Away b
  let P := MvPolynomial (Fin n) k
  have hle : Submonoid.powers b ≤ Q.primeCompl := Submonoid.powers_le.mpr hb
  let := IsLocalization.localizationAlgebraOfSubmonoidLe B T _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le B T _ _ hle
  let U := Q.primeCompl.map (algebraMap A B)
  have : IsLocalization U T := IsLocalization.isLocalization_of_submonoid_le B T _ _ hle
  let : Algebra P T := ((algebraMap B T).comp (algebraMap P B)).toAlgebra
  have : IsScalarTower P B T := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k T := ((algebraMap P T).comp (algebraMap k P)).toAlgebra
  have : IsScalarTower k P T := IsScalarTower.of_algebraMap_eq' rfl
  have : FormallyEtale B T := FormallyEtale.of_isLocalization U
  have : EssFiniteType B T := EssFiniteType.of_isLocalization T U
  have : FormallyEtale P T := FormallyEtale.comp P B T
  have : EssFiniteType P T := EssFiniteType.comp P B T
  exact of_chart k n
open AlgebraicGeometry CategoryTheory TopologicalSpace
/-- Every stalk on a smooth integral scheme over an infinite field is factorial. -/
theorem stalk {X : Scheme.{u}} [IsIntegral X] (g : X ⟶ Spec (.of k)) [AlgebraicGeometry.Smooth g] (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let f := Spec.preimage (hU.fromSpec ≫ g)
  let := f.hom.toAlgebra
  have : Algebra.Smooth k Γ(X,U) := by
    change f.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mp
    rw [Spec.map_preimage]
    infer_instance
  let z : U := ⟨x,hx⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf z
  have := hU.isLocalization_stalk z
  have := LocallyOfFiniteType.isLocallyNoetherian g
  exact at_prime k Γ(X,U) (hU.primeIdealOf z).asIdeal (X.presheaf.stalk z)
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SmoothFactorial
