import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.RationalDynamics

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open FunctionField Polynomial
open scoped WithZero

section Conjugation

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

noncomputable def conjugateEndomorphism (e : L ≃ₐ[k] K) (φ : K →ₐ[k] K) : L →ₐ[k] L :=
  e.symm.toAlgHom.comp (φ.comp e.toAlgHom)

theorem conjugateEndomorphism_apply (e : L ≃ₐ[k] K) (φ : K →ₐ[k] K) (x : L) :
    conjugateEndomorphism e φ x = e.symm (φ (e x)) := rfl

theorem conjugateEndomorphism_coordinate (e : L ≃ₐ[k] K) (φ : K →ₐ[k] K)
    (x : K) (F : Polynomial k) (hφ : φ x = F.aeval x) :
    conjugateEndomorphism e φ (e.symm x) = F.aeval (e.symm x) := by
  rw [conjugateEndomorphism_apply, e.apply_symm_apply, hφ]
  exact (aeval_algHom_apply e.symm.toAlgHom x F).symm

theorem transcendental_equiv (e : L ≃ₐ[k] K) (x : K) (hx : Transcendental k x) :
    Transcendental k (e.symm x) :=
  (isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).not.mpr hx

end Conjugation

section Parameter

variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
  [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
  [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K]
  [IsFullConstantField k K] [IsAlgClosed k] [CharZero K]

/-- A rational parameter can be chosen so that an iterate of the lifted map is polynomial
and infinity is a pole of the original chart coordinate. -/
theorem exists_polynomial_iterate_parameter (φ : K →ₐ[k] K)
    (F : Polynomial k) (hF : 2 ≤ F.natDegree)
    (hφ : φ (Chart.XK k K) = F.aeval (Chart.XK k K)) :
    ∃ (e : RatFunc k ≃ₐ[k] K) (n : ℕ) (P : Polynomial k),
      0 < n ∧ P.natDegree = F.natDegree ^ n ∧
      conjugateEndomorphism e (φ ^ n) RatFunc.X =
        algebraMap (Polynomial k) (RatFunc k) P ∧
      1 < (ratInftyPlace k).valuation (e.symm (Chart.XK k K)) := by
  classical
  let x := Chart.XK k K
  have hx : Transcendental k x := Chart.not_algebraic_XK k K
  let : FiniteDimensional (IntermediateField.adjoin k {x}) K :=
    Chart.finiteDimensional_rationalSubfield k K hx
  have hFpos : 0 < F.natDegree := by omega
  let (n : ℕ) : FiniteDimensional (φ ^ n).fieldRange K :=
    finite_selfmap_pow_of_coordinate φ x hx F hFpos hφ n
  let : FiniteDimensional φ.fieldRange K := by
    apply FiniteDimensional.of_finrank_pos
    rw [finrank_selfmap_of_coordinate k x hx φ F hφ]
    exact hFpos
  let S := poleSet k K x
  have hS : S.Finite := poleSet_finite k K x
  have htot : ∀ p, placePullback φ p ∈ S ↔ p ∈ S :=
    fun p => placePullback_pole_iff φ p x F hFpos hφ
  obtain ⟨n, hn, hfix⟩ := exists_iterate_fixed_of_finite_totally_invariant
    (placePullback φ) (placePullback_surjective φ) S hS htot
  let ψ := φ ^ n
  let H := F.comp^[n] X
  have hH : 0 < H.natDegree := by simp only [H, natDegree_iterate_comp, natDegree_X, mul_one]; positivity
  have hψx : ψ x = H.aeval x := selfmap_pow_coordinate φ x F hφ n
  have hψtot : ∀ p, placePullback ψ p ∈ S ↔ p ∈ S :=
    fun p => placePullback_pole_iff ψ p x H hH hψx
  obtain ⟨p, hp⟩ := Chart.exists_placeValuation_gt_one_of_not_algebraic k K
    (Chart.XK_ne_zero k K) hx
  rcases p with p | p
  · exact False.elim ((not_lt_of_ge (Place.finite_X_le_one k K p)) hp)
  let p₀ := chartToPlace k K (Sum.inr p)
  have hpS : p₀ ∈ S := by
    change 1 < p₀.valuation x
    simpa only [p₀, placeValuation_eq] using hp
  have hψfix : placePullback ψ p₀ = p₀ := by
    rw [placePullback_pow]
    exact hfix p₀ hpS
  have hψunique : ∀ q, placePullback ψ q = p₀ → q = p₀ := by
    obtain ⟨r, hr, hu⟩ := unique_preimage_of_finite_totally_invariant
      (placePullback ψ) (placePullback_surjective ψ) S hS hψtot p₀ hpS
    intro q hq
    exact (hu q hq).trans (hu p₀ hψfix).symm
  have hreg := regularSum_poles_eq_top k K φ x hx F hF hφ
  obtain ⟨z, hzp, hzrest⟩ := exists_simple_pole_at_infinity k K hreg p
  obtain ⟨hz, hgen⟩ := generator_of_single_simple_pole k K z (Sum.inr p) hzp hzrest
  let e := generatorEquiv z hz hgen
  have heX : e RatFunc.X = z := generatorEquiv_X z hz hgen
  have hez : e.symm z = RatFunc.X := e.symm_apply_eq.mpr heX.symm
  have hpz : p₀.valuation z = WithZero.exp (1 : ℤ) := by
    simpa only [p₀, placeValuation_eq] using hzp
  have hzother : ∀ q : Place k K, q ≠ p₀ → q.valuation z ≤ 1 := by
    intro q hq
    obtain ⟨w, rfl⟩ := (chartToPlace k K).surjective q
    rw [placeValuation_eq]
    exact hzrest w (fun hw => hq (congrArg (chartToPlace k K) hw))
  have hψregular : ∀ q : Place k K, q ≠ p₀ → q.valuation (ψ z) ≤ 1 := by
    intro q hq
    apply (placePullback_valuation_isEquiv ψ q).le_one_iff_le_one.mpr
    exact hzother _ (fun h => hq (hψunique q h))
  have hRregular : ∀ a : k, (ratPointPlace k a).valuation (e.symm (ψ z)) ≤ 1 := by
    intro a
    let q := placeComapEquiv e.symm (ratPointPlace k a)
    have hqz : q.valuation z ≤ 1 := by
      rw [placeComapEquiv_valuation, hez]
      exact ratPointPlace_X_le_one k a
    have hqne : q ≠ p₀ := by
      intro hq
      rw [hq, hpz] at hqz
      exact (not_le_of_gt (WithZero.one_lt_exp_iff.mpr (by omega))) hqz
    have h := hψregular q hqne
    rwa [placeComapEquiv_valuation] at h
  obtain ⟨P, hP⟩ := ratFunc_polynomial_of_no_finite_poles k (e.symm (ψ z)) hRregular
  have hψP : conjugateEndomorphism e ψ RatFunc.X =
      algebraMap (Polynomial k) (RatFunc k) P := by
    rw [conjugateEndomorphism_apply, heX, hP]
  let U := e.symm x
  have hU : Transcendental k U := transcendental_equiv e x hx
  let : FiniteDimensional (IntermediateField.adjoin k {U}) (RatFunc k) :=
    Chart.finiteDimensional_rationalSubfield k (RatFunc k) hU
  let : FiniteDimensional (IntermediateField.adjoin k {(RatFunc.X : RatFunc k)}) (RatFunc k) :=
    Chart.finiteDimensional_rationalSubfield k (RatFunc k) RatFunc.transcendental_X
  have hdegU := finrank_selfmap_of_coordinate k U hU (conjugateEndomorphism e ψ) H
    (conjugateEndomorphism_coordinate e ψ x H hψx)
  have hdegX := finrank_selfmap_of_coordinate k (RatFunc.X : RatFunc k) RatFunc.transcendental_X
    (conjugateEndomorphism e ψ) P (by rwa [RatFunc.aeval_X_left_eq_algebraMap])
  refine ⟨e, n, P, hn, ?_, hψP, ?_⟩
  · simpa only [H, natDegree_iterate_comp, natDegree_X, mul_one] using hdegX.symm.trans hdegU
  · have hepinfty : placeComapEquiv e p₀ = ratInftyPlace k := by
      apply (ratPlace_eq_infty_iff k _).mpr
      rw [placeComapEquiv_valuation, heX, hpz]
      exact WithZero.one_lt_exp_iff.mpr (by omega)
    rw [← hepinfty, placeComapEquiv_valuation, e.apply_symm_apply]
    exact hpS

end Parameter

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
