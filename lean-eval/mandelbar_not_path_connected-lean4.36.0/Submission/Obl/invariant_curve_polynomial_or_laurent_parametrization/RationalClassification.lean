import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.ParameterDynamics
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.LaurentDynamics

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial FunctionField

section PolynomialComposition

variable {k : Type*} [Field k]

theorem ratFunc_aeval_polynomial (F Q : Polynomial k) :
    F.aeval (algebraMap (Polynomial k) (RatFunc k) Q) =
      algebraMap (Polynomial k) (RatFunc k) (F.comp Q) := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← RatFunc.aeval_X_left_eq_algebraMap,
    aeval_comp]

theorem ratFunc_endomorphism_polynomial (φ : RatFunc k →ₐ[k] RatFunc k)
    (P Q : Polynomial k) (hφ : φ RatFunc.X = algebraMap (Polynomial k) (RatFunc k) P) :
    φ (algebraMap (Polynomial k) (RatFunc k) Q) =
      algebraMap (Polynomial k) (RatFunc k) (Q.comp P) := by
  calc
    φ (algebraMap (Polynomial k) (RatFunc k) Q) = Q.aeval (φ RatFunc.X) := by
      rw [← RatFunc.aeval_X_left_eq_algebraMap, aeval_algHom_apply]
    _ = Q.aeval (algebraMap (Polynomial k) (RatFunc k) P) := by rw [hφ]
    _ = _ := ratFunc_aeval_polynomial Q P

end PolynomialComposition

/-- Once a parameter makes one iterate polynomial, the finite pole classification
produces the required polynomial or Laurent dynamical data. -/
theorem rational_polynomial_or_laurent
    (φ ψ : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ)
    [FiniteDimensional φ.fieldRange (RatFunc ℂ)] [FiniteDimensional ψ.fieldRange (RatFunc ℂ)]
    (U V : RatFunc ℂ) (hU : Transcendental ℂ U)
    (F G H J P : Polynomial ℂ)
    (hF : 0 < F.natDegree) (hG : 0 < G.natDegree)
    (hH : 0 < H.natDegree) (hJ : 0 < J.natDegree) (hP : 2 ≤ P.natDegree)
    (hφU : φ U = F.aeval U) (hφV : φ V = G.aeval V)
    (hψU : ψ U = H.aeval U) (hψV : ψ V = J.aeval V)
    (hψX : ψ RatFunc.X = algebraMap (Polynomial ℂ) (RatFunc ℂ) P)
    (hInf : 1 < (ratInftyPlace ℂ).valuation U) :
    (∃ P₀ Q₁ Q₂ : Polynomial ℂ,
      algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁ = U ∧
      algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₂ = V ∧
      0 < Q₁.natDegree ∧ F.comp Q₁ = Q₁.comp P₀ ∧ G.comp Q₂ = Q₂.comp P₀)
    ∨ LaurentSemiconjugacy F := by
  let S := poleSet ℂ (RatFunc ℂ) U ∪ poleSet ℂ (RatFunc ℂ) V
  have hS : S.Finite := (poleSet_finite ℂ (RatFunc ℂ) U).union
    (poleSet_finite ℂ (RatFunc ℂ) V)
  have hinfty : ratInftyPlace ℂ ∈ S := Or.inl hInf
  have htotφ : ∀ p, placePullback φ p ∈ S ↔ p ∈ S := fun p =>
    or_congr (placePullback_pole_iff φ p U F hF hφU)
      (placePullback_pole_iff φ p V G hG hφV)
  have htotψ : ∀ p, placePullback ψ p ∈ S ↔ p ∈ S := fun p =>
    or_congr (placePullback_pole_iff ψ p U H hH hψU)
      (placePullback_pole_iff ψ p V J hJ hψV)
  rcases rational_infinity_set_classification ψ P hP hψX S hS hinfty htotψ with hsingle | ⟨b, htwo⟩
  · have hregU : ∀ a : ℂ, (ratPointPlace ℂ a).valuation U ≤ 1 := by
      intro a
      by_contra! hp
      have hm : ratPointPlace ℂ a ∈ S := Or.inl hp
      rw [hsingle, Set.mem_singleton_iff] at hm
      exact ratPointPlace_ne_infty ℂ a hm
    have hregV : ∀ a : ℂ, (ratPointPlace ℂ a).valuation V ≤ 1 := by
      intro a
      by_contra! hp
      have hm : ratPointPlace ℂ a ∈ S := Or.inr hp
      rw [hsingle, Set.mem_singleton_iff] at hm
      exact ratPointPlace_ne_infty ℂ a hm
    obtain ⟨Q₁, hQ₁⟩ := ratFunc_polynomial_of_no_finite_poles ℂ U hregU
    obtain ⟨Q₂, hQ₂⟩ := ratFunc_polynomial_of_no_finite_poles ℂ V hregV
    have hregφ : ∀ a : ℂ, (ratPointPlace ℂ a).valuation (φ RatFunc.X) ≤ 1 := by
      intro a
      apply (placePullback_valuation_isEquiv φ (ratPointPlace ℂ a)).le_one_iff_le_one.mpr
      by_contra! hp
      have hq : placePullback φ (ratPointPlace ℂ a) = ratInftyPlace ℂ :=
        (ratPlace_eq_infty_iff ℂ _).mpr hp
      have hm := (htotφ (ratPointPlace ℂ a)).mp (hq ▸ hinfty)
      rw [hsingle, Set.mem_singleton_iff] at hm
      exact ratPointPlace_ne_infty ℂ a hm
    obtain ⟨P₀, hP₀⟩ := ratFunc_polynomial_of_no_finite_poles ℂ (φ RatFunc.X) hregφ
    have hdegQ₁ : 0 < Q₁.natDegree := by
      by_contra hdeg
      have heq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hdeg)
      apply hU
      rw [← hQ₁, heq, RatFunc.algebraMap_C]
      exact isAlgebraic_algebraMap (Q₁.coeff 0)
    refine Or.inl ⟨P₀, Q₁, Q₂, hQ₁, hQ₂, hdegQ₁, ?_, ?_⟩
    · apply RatFunc.algebraMap_injective ℂ
      rw [← ratFunc_endomorphism_polynomial φ P₀ Q₁ hP₀.symm, hQ₁, hφU,
        ← ratFunc_aeval_polynomial, hQ₁]
    · apply RatFunc.algebraMap_injective ℂ
      rw [← ratFunc_endomorphism_polynomial φ P₀ Q₂ hP₀.symm, hQ₂, hφV,
        ← ratFunc_aeval_polynomial, hQ₂]
  · apply Or.inr
    apply laurentSemiconjugacy_of_two_places φ U hU F b hφU
    · intro a hab
      by_contra! hp
      have hm : ratPointPlace ℂ a ∈ S := Or.inl hp
      rw [htwo, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hi | hf
      · exact ratPointPlace_ne_infty ℂ a hi
      · exact hab (ratPointPlace_injective ℂ hf)
    · simpa only [htwo] using htotφ

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
