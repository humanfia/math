import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.OnePrimeInertia
/-! Adapted from the merged o035 branch x0178, PadicPrime.lean.
p-adic field and unramified away from p is therefore rational. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
open NumberField Ideal IsLocalRing
open scoped NumberField
noncomputable section
/-- A number field embedded in the fraction field of a DVR with uniformizer
p has a prime above p with ramification index one. -/
theorem exists_unramified_prime_of_trait_embedding {E : Type*} [Field E] [NumberField E]
    (p : ℕ) [hp : Fact p.Prime] (V : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {F : Type*} [Field F] [Algebra V F] [IsFractionRing V F] (hπ : Irreducible (p : V)) (j : E →+* F) :
    ∃ P : Ideal (𝓞 E), P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧ P.ramificationIdx ℤ = 1 := by
  let v := algebraMap V F
  let z := j.comp (algebraMap (𝓞 E) E)
  let z' := z.codRestrict v.range fun x => IsIntegrallyClosed.isIntegral_iff.mp
    ((IsIntegral.map j.toIntAlgHom (RingOfIntegers.isIntegral_coe x)).tower_top (A := V))
  let ev := RingEquiv.ofBijective v.rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective V F (congrArg Subtype.val h), v.rangeRestrict_surjective⟩
  let e := ev.symm.toRingHom.comp z'
  let := e.toAlgebra
  have : Module.IsTorsionFree (𝓞 E) V := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (ev.symm.injective.comp fun _ _ h => (j.injective.comp (IsFractionRing.injective (𝓞 E) E)) (congrArg Subtype.val h))
  let m := maximalIdeal V
  let p₀ := Ideal.span {(p : ℤ)}
  have hp₀ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
  have hp₁ : p₀.IsPrime := (Ideal.span_singleton_prime hp₀).mpr (Nat.prime_iff_prime_int.mp hp.out)
  have hm : m.LiesOver p₀ := by
    constructor
    apply (hp₁.isMaximal (Ideal.span_singleton_eq_bot.not.mpr hp₀)).eq_of_le
    · exact Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    · apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change (algebraMap ℤ V) (p : ℤ) ∈ maximalIdeal V
      rw [map_natCast, hπ.maximalIdeal_eq]
      exact Ideal.subset_span (Set.mem_singleton _)
  have hmap : p₀.map (algebraMap ℤ V) = m := by
    dsimp only [m]
    rw [hπ.maximalIdeal_eq]
    simp only [p₀, Ideal.map_span, Set.image_singleton, map_natCast]
  have hm0 : m ≠ ⊥ := by
    dsimp only [m]
    rw [hπ.maximalIdeal_eq, ne_eq, Ideal.span_singleton_eq_bot]
    exact hπ.ne_zero
  have he : m.ramificationIdx ℤ = 1 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p₀ m (hmap ▸ hm0), hmap]
    exact multiplicity_self (FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hm0 inferInstance) hm0)
  let P := m.under (𝓞 E)
  refine ⟨P, inferInstance, Ideal.LiesOver.tower_bot m P p₀, Nat.eq_one_of_dvd_one ?_⟩
  rw [← he]
  exact Ideal.ramificationIdx_below_dvd P m
/-- A Galois number field unramified away from p and embedded in the fraction
field of a DVR with uniformizer p has degree one. -/
theorem finrank_one_of_trait_embedding {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (p : ℕ) [hp : Fact p.Prime] (V : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {F : Type*} [Field F] [Algebra V F] [IsFractionRing V F] (hπ : Irreducible (p : V)) (j : E →+* F)
    (h : ∀ q : ℕ, q.Prime → q ≠ p → Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(q : ℤ)})) :
    Module.finrank ℚ E = 1 := by
  by_contra hn
  obtain ⟨q, hq, hu⟩ := NumberField.exists_not_isUnramifiedIn (𝒪 := 𝓞 E) hn
  by_cases hqp : q = p
  · subst q
    obtain ⟨P, hP, hPl, hPe⟩ := exists_unramified_prime_of_trait_embedding p V hπ j
    apply hu
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro Q hQ hover
    have : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp.out)
    exact (Ideal.ramificationIdx_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) Q P Gal(E/ℚ)).trans hPe
  · exact hu (h q hq hqp)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
