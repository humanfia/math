import Submission.Lib.LevelThirteenChartPairs
namespace Submission.Obl.Mazur__x13_chart_pair_class_transport
open Polynomial Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
noncomputable section
/-- The integral chart has integral fibres over every field. A rational-function
root would be polynomial by integrality. Its product with its translate by the
cubic would then have degree two, which is impossible. -/
theorem chart_domain (K : Type*) [Field K] : IsDomain (Chart K) := by
  let F := FractionRing K[X]
  let i := algebraMap K[X] F
  have hi := IsFractionRing.injective K[X] F
  have hr : ∀ v : K[X], v * (v + hPoly K) ≠ gPoly K := by
    intro v hv
    have hg : gPoly K ≠ 0 := mul_ne_zero X_ne_zero (X_add_C_ne_zero 1)
    have hd : (gPoly K).natDegree = 2 := by unfold gPoly; compute_degree!
    have hh : (hPoly K).natDegree = 3 := by unfold hPoly; compute_degree!
    have h₁ := natDegree_le_of_dvd (show v ∣ gPoly K from ⟨_,hv.symm⟩) hg
    have h₂ := natDegree_le_of_dvd (show v+hPoly K ∣ gPoly K from ⟨v,hv.symm.trans (mul_comm ..)⟩) hg
    have h₃ := natDegree_sub_le (v+hPoly K) v
    rw [add_sub_cancel_left] at h₃
    omega
  have : Fact (∀ r : F, r^2 ≠ i (gPoly K) + i (-hPoly K) * r) := ⟨by
    intro r he
    have hn : IsIntegral K[X] r := by
      refine ⟨X^2 + C (hPoly K) * X - C (gPoly K), by monicity <;> norm_num, ?_⟩
      change aeval r (X^2 + C (hPoly K) * X - C (gPoly K)) = 0
      simp only [map_sub, map_add, map_pow, aeval_X, map_mul, aeval_C]
      dsimp [i] at he
      rw [map_neg] at he
      linear_combination he
    obtain ⟨v,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn
    apply hr v
    apply hi
    change i _ = i _
    simp only [map_mul,map_add]
    rw [map_neg] at he
    change (i v)^2 = _ at he
    linear_combination he⟩
  exact (QuadraticAlgebra.baseChange_injective F (gPoly K) (-hPoly K)).isDomain
    (QuadraticAlgebra.baseChange F (gPoly K) (-hPoly K))
theorem mapChart_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) : Function.Injective (mapChart f) := by
  intro a b h
  exact QuadraticAlgebra.ext ((Polynomial.map_injective f hf) (congrArg QuadraticAlgebra.re h))
    ((Polynomial.map_injective f hf) (congrArg QuadraticAlgebra.im h))
theorem integral_toAffine_injective : Function.Injective toAffine :=
  genericEquiv.symm.injective.comp (mapChart_injective _ Int.cast_injective)
theorem chart_int_domain : IsDomain (Chart ℤ) := by
  have := chart_domain ℚ
  exact (mapChart_injective _ (Int.cast_injective (α := ℚ))).isDomain (mapChart (Int.castRingHom ℚ))
attribute [local instance] chart_int_domain
private theorem two_dvd_poly_iff (p : ℤ[X]) :
    (2 : ℤ[X]) ∣ p ↔ p.map (Int.castRingHom (ZMod 2)) = 0 := by
  change C (2:ℤ) ∣ p ↔ _
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    ext n
    simpa only [coeff_map,Int.coe_castRingHom,coeff_zero] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff n) 2).mpr (h n)
  · intro h n
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [coeff_map,Int.coe_castRingHom,coeff_zero] using congrArg (·.coeff n) h
theorem two_dvd_chart_iff (a : Chart ℤ) :
    (2 : Chart ℤ) ∣ a ↔ mapChart (Int.castRingHom (ZMod 2)) a = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [map_mul,map_ofNat,show (2 : Chart (ZMod 2)) = 0 by
      apply QuadraticAlgebra.ext
      · exact CharP.cast_eq_zero (ZMod 2)[X] 2
      · rfl,zero_mul]
  · intro h
    obtain ⟨r,hr⟩ := (two_dvd_poly_iff a.re).mpr (congrArg QuadraticAlgebra.re h)
    obtain ⟨s,hs⟩ := (two_dvd_poly_iff a.im).mpr (congrArg QuadraticAlgebra.im h)
    refine ⟨⟨r,s⟩,?_⟩
    apply QuadraticAlgebra.ext
    · simpa [two_mul] using hr
    · simpa [two_mul] using hs
theorem chart_two_prime : Prime (2 : Chart ℤ) := by
  have := chart_domain (ZMod 2)
  refine ⟨?_,?_,fun a b h ↦ ?_⟩
  · exact fun h ↦ (by norm_num : (2 : ℤ[X]) ≠ 0) (congrArg QuadraticAlgebra.re h)
  · intro h
    have hz := (two_dvd_chart_iff 1).mp h.dvd
    simp at hz
  simpa only [two_dvd_chart_iff,map_mul,mul_eq_zero] using h
theorem chart_extract_twos {u : Chart ℤ} (hu : u ≠ 0) :
    ∃ (s : ℕ) (z : Chart ℤ), u = 2^s*z ∧ ¬(2 : Chart ℤ) ∣ z := by
  have : IsNoetherianRing (Chart ℤ) := isNoetherian_of_tower ℤ[X] inferInstance
  have : WfDvdMonoid (Chart ℤ) := IsNoetherianRing.wfDvdMonoid
  exact ⟨_, (FiniteMultiplicity.of_prime_left chart_two_prime hu).exists_eq_pow_mul_and_not_dvd⟩
theorem degree_toAffine_norm (z : Chart ℤ) : (toAffine z).norm.natDegree = z.norm.natDegree := by
  let e := genericEquiv.symm
  let q := Int.castRingHom ℚ
  have h := QuadraticAlgebra.norm_algHom e.toAlgHom e.injective (mapChart q z)
  have hz : (mapChart q z).norm = z.norm.map q := by
    rw [QuadraticAlgebra.norm_def ((mapChart q) z), QuadraticAlgebra.norm_def z]
    simp [mapChart, hPoly, gPoly, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_neg]
    rfl
  exact (congrArg natDegree (h.trans hz)).trans (natDegree_map_eq_of_injective Int.cast_injective _)
/-- Every rational affine element has a nonzero integer multiple in the integral chart. -/
theorem clear_chart {v : AffineRing} : ∃ (d : ℤ) (w : Chart ℤ), d ≠ 0 ∧ toAffine w = d • v := by
  let u := genericEquiv v
  let normalize := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (S := ℚ)
  obtain ⟨r,hr,he₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u.re
  obtain ⟨s,hs,he₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u.im
  let w : Chart ℤ := ⟨s • normalize u.re, r • normalize u.im⟩
  refine ⟨s*r, w, mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero hr), ?_⟩
  apply genericEquiv.injective
  change genericEquiv (genericEquiv.symm _) = _
  rw [AlgEquiv.apply_symm_apply, map_zsmul]
  apply QuadraticAlgebra.ext
  · change (Polynomial.mapRingHom (algebraMap ℤ ℚ)) (s • normalize u.re) = (s*r) • u.re
    rw [map_zsmul]
    change s • ((normalize u.re).map _) = _
    rw [he₁, mul_smul]
  · change (Polynomial.mapRingHom (algebraMap ℤ ℚ)) (r • normalize u.im) = (s*r) • u.im
    rw [map_zsmul]
    change r • ((normalize u.im).map _) = _
    rw [he₂, mul_comm s r, mul_smul]
theorem clear_chart_pair (a b : AffineRing) :
    ∃ (d : ℤ) (u w : Chart ℤ), d ≠ 0 ∧ toAffine u = (d : AffineRing)*a ∧
      toAffine w = (d : AffineRing)*b := by
  obtain ⟨r,u,hr,hu⟩ := clear_chart (v := a)
  obtain ⟨s,w,hs,hw⟩ := clear_chart (v := b)
  refine ⟨s*r, s • u, r • w, mul_ne_zero hs hr, ?_, ?_⟩
  · rw [map_zsmul, hu, ← mul_smul, zsmul_eq_mul]
  · rw [map_zsmul, hw, ← mul_smul, mul_comm r s, zsmul_eq_mul]
/-- Normalize a pair with the same rational ratio as a primitive congruent pair.
The special fibre is integral, so the primitive coordinate can be cancelled modulo
any power of two without losing precision. -/
theorem normalize_chart_pair {u w U W : Chart ℤ} {k m : ℕ}
    (hu : ¬(2 : Chart ℤ) ∣ u) (hU : U ≠ 0) (h : u*W = U*w)
    (hc : (2 : Chart ℤ)^k ∣ w - x^m*u) :
    ∃ (s : ℕ) (U₀ W₀ : Chart ℤ), U = 2^s*U₀ ∧ W = 2^s*W₀ ∧
      ¬(2 : Chart ℤ) ∣ U₀ ∧ (2 : Chart ℤ)^k ∣ W₀-x^m*U₀ := by
  obtain ⟨s,U₀,h₀,hprim⟩ := chart_extract_twos hU
  obtain ⟨c,hc⟩ := hc
  have hd : (2 : Chart ℤ)^(s+k) ∣ u*(W-x^m*U) := by
    refine ⟨U₀*c, ?_⟩
    rw [mul_sub, h, show u * (x^m*U) = U * (x^m*u) by ring, ← mul_sub, hc, h₀, pow_add]
    ring
  obtain ⟨q,hq⟩ := chart_two_prime.pow_dvd_of_dvd_mul_left _ hu hd
  refine ⟨s,U₀,x^m*U₀+2^k*q,h₀,?_,hprim,by simp⟩
  rw [h₀,pow_add] at hq
  linear_combination hq
end
end Submission.Obl.Mazur__x13_chart_pair_class_transport
