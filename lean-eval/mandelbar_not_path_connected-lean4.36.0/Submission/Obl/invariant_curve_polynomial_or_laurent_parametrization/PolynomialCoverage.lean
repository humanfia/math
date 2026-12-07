import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.PolynomialGeometry

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial IsDedekindDomain

/-- A subalgebra of k[t] containing a nonconstant polynomial has integral inclusion. -/
theorem polynomial_integral_of_nonconstant {k B : Type*} [Field k] [CommRing B]
    [Nontrivial B] [Algebra k B] (ι : B →ₐ[k] Polynomial k)
    (b : B) (P : Polynomial k) (hb : ι b = P) (hP : 0 < P.natDegree) :
    ι.toRingHom.IsIntegral := by
  let : Algebra B (Polynomial k) := ι.toRingHom.toAlgebra
  have hc (c : k) : algebraMap B (Polynomial k) (algebraMap k B c) = C c := ι.commutes c
  let Q := P * C P.leadingCoeff⁻¹
  let q := Q.map (algebraMap k B)
  have hQmonic : Q.Monic := monic_mul_leadingCoeff_inv (ne_zero_of_natDegree_gt hP)
  have hqmonic : q.Monic := hQmonic.map _
  have hqdeg : q.natDegree ≠ 0 := by
    rw [show q.natDegree = Q.natDegree from hQmonic.natDegree_map _]
    rw [natDegree_mul_leadingCoeff_inv _ (ne_zero_of_natDegree_gt hP)]
    exact hP.ne'
  have hqeval : q.aeval (X : Polynomial k) = P * C P.leadingCoeff⁻¹ := by
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap B (Polynomial k)).comp (algebraMap k B) = C := by
      apply RingHom.ext
      exact hc
    rw [hcomp, eval₂_C_X]
  have hX : IsIntegral B (X : Polynomial k) := by
    apply IsIntegral.of_aeval_monic hqmonic hqdeg
    rw [hqeval]
    have himage : algebraMap B (Polynomial k)
        (b * algebraMap k B P.leadingCoeff⁻¹) = P * C P.leadingCoeff⁻¹ := by
      rw [map_mul, hc]
      exact congrArg (fun u => u * C P.leadingCoeff⁻¹) hb
    rw [← himage]
    exact isIntegral_algebraMap
  change ∀ f : Polynomial k, IsIntegral B f
  intro f
  induction f using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    exact (hc c ▸ (isIntegral_algebraMap : IsIntegral B
      (algebraMap B (Polynomial k) (algebraMap k B c)))).mul (hX.pow n)

section Coverage

variable (R : Polynomial (Polynomial ℂ)) [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (e : RatFunc ℂ ≃ₐ[ℂ] CurveField R) (Q₁ Q₂ : Polynomial ℂ)
    (hQ₁ : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁) = curveX R)
    (hQ₂ : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₂) = curveY R)

include hQ₁ hQ₂

theorem curvePolynomialMap_of (A : Polynomial ℂ) :
    curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ (AdjoinRoot.of R A) = A.comp Q₁ :=
  AdjoinRoot.lift_of _

theorem curvePolynomialMap_root :
    curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ (AdjoinRoot.root R) = Q₂ :=
  AdjoinRoot.lift_root _

noncomputable def curvePolynomialAlgHom : AdjoinRoot R →ₐ[ℂ] Polynomial ℂ where
  __ := curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂
  commutes' c := by
    change curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ (AdjoinRoot.of R (C c)) = C c
    rw [curvePolynomialMap_of, C_comp]

/-- Integral parametrizations cover the singular affine points as well. -/
theorem polynomial_parameter_covers (hdeg : 0 < Q₁.natDegree)
    (u v : ℂ) (huv : R.evalEval u v = 0) :
    ∃ t : ℂ, Q₁.eval t = u ∧ Q₂.eval t = v := by
  classical
  let : IsDomain (AdjoinRoot R) := AdjoinRoot.isDomain_of_prime
    (Fact.out : Irreducible R).prime
  let f := curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂
  have hf : Function.Injective f := curvePolynomialMap_injective R e Q₁ Q₂ hQ₁ hQ₂
  have hint : f.IsIntegral := polynomial_integral_of_nonconstant
    (curvePolynomialAlgHom R e Q₁ Q₂ hQ₁ hQ₂) (AdjoinRoot.of R X) Q₁
    (by exact (curvePolynomialMap_of R e Q₁ Q₂ hQ₁ hQ₂ X).trans X_comp) hdeg
  let α : AdjoinRoot R →+* ℂ := AdjoinRoot.lift (evalRingHom u) v
    (by rwa [eval₂_evalRingHom])
  have hproper : (RingHom.ker α).map f ≠ ⊤ := by
    intro h
    exact RingHom.ker_ne_top α ((Ideal.map_eq_top_iff f hf hint).mp h)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal ((RingHom.ker α).map f) hproper
  have hx : Q₁ - C u ∈ M := by
    have ha : AdjoinRoot.of R X - AdjoinRoot.of R (C u) ∈ RingHom.ker α := by
      change α (AdjoinRoot.of R X - AdjoinRoot.of R (C u)) = 0
      simp [α, AdjoinRoot.lift_of]
    have h := hle (Ideal.mem_map_of_mem f ha)
    simpa only [map_sub, f, curvePolynomialMap_of, X_comp, C_comp] using h
  have hy : Q₂ - C v ∈ M := by
    have ha : AdjoinRoot.root R - AdjoinRoot.of R (C v) ∈ RingHom.ker α := by
      change α (AdjoinRoot.root R - AdjoinRoot.of R (C v)) = 0
      simp [α, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
    have h := hle (Ideal.mem_map_of_mem f ha)
    simpa only [map_sub, f, curvePolynomialMap_root, curvePolynomialMap_of, C_comp] using h
  have hMne : M ≠ ⊥ := by
    intro h
    have hz : Q₁ - C u = 0 := by simpa only [h, Ideal.mem_bot] using hx
    have hd := congrArg natDegree hz
    rw [natDegree_sub_C, natDegree_zero] at hd
    omega
  let q : HeightOneSpectrum (Polynomial ℂ) := ⟨M, hM.isPrime, hMne⟩
  obtain ⟨t, ht⟩ := linearPrime_surjective ℂ q
  have htM : (linearPrime ℂ t).asIdeal = M := congrArg HeightOneSpectrum.asIdeal ht
  rw [← htM, mem_linearPrime_iff] at hx hy
  refine ⟨t, ?_, ?_⟩
  · simpa only [eval_sub, eval_C, sub_eq_zero] using hx
  · simpa only [eval_sub, eval_C, sub_eq_zero] using hy

end Coverage

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
