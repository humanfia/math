import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.IteratePlaces

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open FunctionField IsDedekindDomain
open scoped WithZero

section Principal

variable {A L : Type*} [CommRing A] [IsDedekindDomain A]
  [Field L] [Algebra A L] [IsFractionRing A L]

/-- A Dedekind domain with finitely many height-one primes is principal. -/
theorem principal_of_finite_heightOne [Finite (HeightOneSpectrum A)] :
    IsPrincipalIdealRing A := by
  apply IsPrincipalIdealRing.of_finite_maximals
  apply ((Set.finite_singleton (⊥ : Ideal A)).union
    (Set.finite_range (HeightOneSpectrum.asIdeal : HeightOneSpectrum A → Ideal A))).subset
  intro J hJ
  by_cases hzero : J = ⊥
  · exact Or.inl hzero
  · exact Or.inr ⟨⟨J, hJ.isPrime, hzero⟩, rfl⟩

/-- A prime generator has exactly one pole among the height-one places after inversion. -/
theorem exists_single_pole_on_heightOne [IsPrincipalIdealRing A] (p : HeightOneSpectrum A) :
    ∃ z : L, p.valuation L z = WithZero.exp (1 : ℤ) ∧
      ∀ q : HeightOneSpectrum A, q ≠ p → q.valuation L z ≤ 1 := by
  obtain ⟨π, hπ⟩ := Submodule.IsPrincipal.principal p.asIdeal
  have hπ0 : π ≠ 0 := by
    intro hzero
    apply p.ne_bot
    simpa only [hzero, Ideal.span_singleton_zero] using hπ
  refine ⟨(algebraMap A L π)⁻¹, ?_, ?_⟩
  · rw [map_inv₀, p.valuation_of_algebraMap, p.intValuation_singleton hπ0 hπ,
      ← WithZero.exp_neg]
    norm_num
  · intro q hq
    have hnot : π ∉ q.asIdeal := by
      intro hmem
      have hpq : p.asIdeal ≤ q.asIdeal := by
        rw [hπ]
        exact Ideal.span_le.mpr (by intro a ha; simpa using ha ▸ hmem)
      exact hq (HeightOneSpectrum.ext (p.isMaximal.eq_of_le q.isPrime.ne_top hpq).symm)
    rw [map_inv₀, q.valuation_of_algebraMap,
      (q.intValuation_eq_one_iff_mem_primeCompl π).mpr hnot, inv_one]

end Principal

section Infinity

variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
  [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
  [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K]

/-- The finite infinity chart has a principal ring of integers. -/
theorem infiniteIntegers_principal : IsPrincipalIdealRing (Chart.infiniteIntegers k K) := by
  let S := poleSet k K (Chart.XK k K)
  let hS : S.Finite := poleSet_finite k K (Chart.XK k K)
  let := hS.fintype
  let f : HeightOneSpectrum (Chart.infiniteIntegers k K) → S := fun p =>
    ⟨chartToPlace k K (Sum.inr p), by
      change 1 < (chartToPlace k K (Sum.inr p)).valuation (Chart.XK k K)
      rw [placeValuation_eq]
      exact Place.infinite_X_gt_one k K p⟩
  let : Finite (HeightOneSpectrum (Chart.infiniteIntegers k K)) :=
    Finite.of_injective f (by
      intro p q hpq
      exact Sum.inr_injective ((chartToPlace k K).injective (congrArg Subtype.val hpq)))
  exact principal_of_finite_heightOne

/-- Vanishing of the principal-parts obstruction realizes a simple pole at any infinity place. -/
theorem exists_simple_pole_at_infinity
    (hreg : regularSum k K (poleSet k K (Chart.XK k K)) = ⊤)
    (p : HeightOneSpectrum (Chart.infiniteIntegers k K)) :
    ∃ z : K, (Chart.placeValuation k K (Sum.inr p)) z = WithZero.exp (1 : ℤ) ∧
      ∀ q : Chart.PlaceA k K, q ≠ Sum.inr p → Chart.placeValuation k K q z ≤ 1 := by
  let : IsPrincipalIdealRing (Chart.infiniteIntegers k K) := infiniteIntegers_principal k K
  obtain ⟨f, hfp, hfq⟩ := exists_single_pole_on_heightOne (L := K) p
  have hf : f ∈ regularSum k K (poleSet k K (Chart.XK k K)) := by
    rw [hreg]
    trivial
  obtain ⟨z, hz, b, hb, hzb⟩ := Submodule.mem_sup.mp hf
  have hzexpr : z = f - b := eq_sub_iff_add_eq.mpr hzb
  have hbp : (Chart.placeValuation k K (Sum.inr p)) b ≤ 1 := by
    have h := hb (chartToPlace k K (Sum.inr p)) (by
      change 1 < (chartToPlace k K (Sum.inr p)).valuation (Chart.XK k K)
      rw [placeValuation_eq]
      exact Place.infinite_X_gt_one k K p)
    rwa [placeValuation_eq] at h
  refine ⟨z, ?_, ?_⟩
  · rw [hzexpr, Valuation.map_sub_eq_of_lt_left]
    · exact hfp
    · exact hbp.trans_lt (hfp.symm ▸ WithZero.one_lt_exp_iff.mpr (by omega))
  · intro q hq
    rcases q with q | q
    · have h := hz (chartToPlace k K (Sum.inl q)) (by
        change ¬1 < (chartToPlace k K (Sum.inl q)).valuation (Chart.XK k K)
        rw [placeValuation_eq]
        exact not_lt.mpr (Place.finite_X_le_one k K q))
      rwa [placeValuation_eq] at h
    · have hbq : (Chart.placeValuation k K (Sum.inr q)) b ≤ 1 := by
        have h := hb (chartToPlace k K (Sum.inr q)) (by
          change 1 < (chartToPlace k K (Sum.inr q)).valuation (Chart.XK k K)
          rw [placeValuation_eq]
          exact Place.infinite_X_gt_one k K q)
        rwa [placeValuation_eq] at h
      rw [hzexpr]
      exact (q.valuation K).map_sub_le (hfq q (fun heq => hq (congrArg Sum.inr heq))) hbq

variable [IsFullConstantField k K] [IsAlgClosed k]

/-- A single simple pole over algebraically closed constants generates the function field. -/
theorem generator_of_single_simple_pole (z : K) (p : Chart.PlaceA k K)
    (hp : Chart.placeValuation k K p z = WithZero.exp (1 : ℤ))
    (hrest : ∀ q : Chart.PlaceA k K, q ≠ p → Chart.placeValuation k K q z ≤ 1) :
    Transcendental k z ∧ IntermediateField.adjoin k {z} = ⊤ := by
  classical
  have hz : z ≠ 0 := by
    intro h
    have heq : (0 : ℤᵐ⁰) = WithZero.exp (1 : ℤ) := by simpa only [h, map_zero] using hp
    exact WithZero.exp_ne_zero heq.symm
  have ht : Transcendental k z := by
    apply Valuation.transcendental_of_ne_one (v := (chartToPlace k K p).valuation) k z hz
    rw [placeValuation_eq, hp]
    exact ne_of_gt (WithZero.one_lt_exp_iff.mpr (by omega))
  let D : Chart.DivisorA k K := Finsupp.single p 1
  have hD : 0 ≤ D := Finsupp.single_nonneg.mpr (by norm_num)
  have hzD : z ∈ Chart.RRspace k K D := by
    intro q
    by_cases hq : q = p
    · subst q
      simp [D, hp]
    · simpa [D, Finsupp.single_apply, hq] using hrest q hq
  have hpol := polarDivisor_le_of_mem_RRspace k K D hD z hzD
  have hdeg : Chart.deg k K D = 1 := by
    simp [D, Chart.deg_single, placeDegree_eq_one_of_isAlgClosed k K p]
  have hbound : (Module.finrank (Chart.rationalSubfield k K z) K : ℤ) ≤ 1 :=
    (Chart.finrankAdjoin_le_deg_polar k K ht).trans
      ((Chart.deg_mono k K hpol).trans_eq hdeg)
  let := Chart.finiteDimensional_rationalSubfield k K ht
  have hpos : 0 < Module.finrank (Chart.rationalSubfield k K z) K := Module.finrank_pos
  have heq : Module.finrank (Chart.rationalSubfield k K z) K = 1 := by omega
  exact ⟨ht, IntermediateField.finrank_eq_one_iff_eq_top.mp heq⟩

/-- The rationality conclusion for a function field whose chart coordinate transforms
by a polynomial of degree at least two. -/
theorem rational_of_polynomial_coordinate [CharZero K] (φ : K →ₐ[k] K)
    (F : Polynomial k) (hF : 2 ≤ F.natDegree)
    (hφ : φ (Chart.XK k K) = F.aeval (Chart.XK k K)) :
    Nonempty (RatFunc k ≃ₐ[k] K) := by
  have hreg := regularSum_poles_eq_top k K φ (Chart.XK k K)
    (Chart.not_algebraic_XK k K) F hF hφ
  obtain ⟨p, hp⟩ := Chart.exists_placeValuation_gt_one_of_not_algebraic k K
    (Chart.XK_ne_zero k K) (Chart.not_algebraic_XK k K)
  rcases p with p | p
  · exact False.elim ((not_lt_of_ge (Place.finite_X_le_one k K p)) hp)
  obtain ⟨z, hzp, hzrest⟩ := exists_simple_pole_at_infinity k K hreg p
  obtain ⟨hz, hgen⟩ := generator_of_single_simple_pole k K z (Sum.inr p) hzp hzrest
  exact ⟨(RatFunc.algEquivOfTranscendental z hz).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)⟩

end Infinity

/-- The function field of the invariant irreducible curve is rational. -/
theorem curveField_rational (F G : Polynomial ℂ) (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 2 ≤ F.natDegree) :
    Nonempty (RatFunc ℂ ≃ₐ[ℂ] CurveField R) := by
  let : CharZero (CurveField R) := ⟨fun m n h => Nat.cast_injective (R := ℂ)
    ((algebraMap ℂ (CurveField R)).injective (by simpa only [map_natCast] using h))⟩
  have hFpos : 0 < F.natDegree := by omega
  have hx : curveX R = Chart.XK ℂ (CurveField R) := by
    change algebraMap (Polynomial ℂ) (CurveField R) Polynomial.X =
      algebraMap (RatFunc ℂ) (CurveField R) RatFunc.X
    rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (CurveField R),
      RatFunc.algebraMap_X]
  apply rational_of_polynomial_coordinate ℂ (CurveField R)
    (curveFieldAlgEndomorphism F G R hdiv hFpos) F hF
  rw [← hx]
  exact curveFieldAlgEndomorphism_X F G R hdiv hFpos

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
