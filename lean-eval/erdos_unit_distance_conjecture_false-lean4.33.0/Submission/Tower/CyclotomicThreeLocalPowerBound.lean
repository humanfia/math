import Submission.Tower.CyclotomicThreeDiscriminant
import Submission.External.CFT.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.SupportedIdeleIndex

/-!
# Local cubic power classes above three

This file constructs a finite support containing every finite place above
three and proves that, after adjoining the cube roots of unity to a cubic
number field, the product of the local cube-power quotient cardinalities on
that support is at most `3 ^ 18`.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

namespace Submission.Tower

open GlobalClassFieldTheory.ClassFieldAxiom

set_option linter.style.haveILetI false
set_option linter.deprecated false

/-- The finite places above three can be chosen with cardinality bounded by
the absolute degree. -/
theorem exists_finitePlaceSupport_over_three
    (K : Type) [Field K] [NumberField K] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣ Ideal.span {((3 : ℕ) : 𝓞 K)} → v ∈ S) ∧
      S.card ≤ Module.finrank ℚ K := by
  classical
  let p : Ideal ℤ := Ideal.span ({(3 : ℤ)} : Set ℤ)
  have hp0 : p ≠ ⊥ := by
    simp [p]
  letI : p.IsMaximal := by
    simpa [p] using (Int.ideal_span_isMaximal_of_prime 3)
  have hmap :
      Ideal.map (algebraMap ℤ (𝓞 K)) p =
        Ideal.span {((3 : ℕ) : 𝓞 K)} := by
    simp [p, Ideal.map_span]
  let V :=
    {v : HeightOneSpectrum (𝓞 K) //
      v.asIdeal ∣ Ideal.map (algebraMap ℤ (𝓞 K)) p}
  let e : V ≃ p.primesOver (𝓞 K) :=
    IsDedekindDomain.HeightOneSpectrum.equivPrimesOver (𝓞 K) hp0
  letI : Fintype V := Fintype.ofEquiv (p.primesOver (𝓞 K)) e.symm
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    Finset.univ.map (Function.Embedding.subtype fun v =>
      v.asIdeal ∣ Ideal.map (algebraMap ℤ (𝓞 K)) p)
  refine ⟨S, ?_, ?_⟩
  · intro v hv
    have hv' :
        v.asIdeal ∣ Ideal.map (algebraMap ℤ (𝓞 K)) p := by
      rwa [hmap]
    exact Finset.mem_map.2 ⟨⟨v, hv'⟩, Finset.mem_univ _, rfl⟩
  · have hScard : S.card = Fintype.card V := by
      simp [S, V]
    have hVcard : Fintype.card V = Fintype.card (p.primesOver (𝓞 K)) :=
      Fintype.card_congr e
    let s : Finset (Ideal (𝓞 K)) :=
      IsDedekindDomain.primesOverFinset p (𝓞 K)
    let e' : ↥s ≃ p.primesOver (𝓞 K) :=
      { toFun := fun P =>
          ⟨P.1, (IsDedekindDomain.mem_primesOverFinset_iff hp0
            (𝓞 K)).1 P.2⟩
        invFun := fun P =>
          ⟨P.1, (IsDedekindDomain.mem_primesOverFinset_iff hp0
            (𝓞 K)).2 P.2⟩
        left_inv := by intro P; rfl
        right_inv := by intro P; rfl }
    have hcard_eq : s.card = Fintype.card (p.primesOver (𝓞 K)) := by
      simpa using Fintype.card_congr e'
    rw [hScard, hVcard, ← hcard_eq]
    exact Ideal.card_primesOverFinset_le_finrank
      (R := ℤ) (S := 𝓞 K) (K := ℚ) (L := K) hp0

/-- On a support containing all places above three, the product of the actual
local cube-power quotient cardinalities has a closed form. -/
theorem finitePlace_cubicPowerQuotient_product_eq
    (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣ Ideal.span {((3 : ℕ) : 𝓞 K)} → v ∈ S)
    (hmu : (primitiveRoots 3 K).Nonempty) :
    (∏ v : ↥S,
        Nat.card
          ((v.1.adicCompletion K)ˣ ⧸
            (powMonoidHom 3 :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range)) =
      3 ^ (2 * S.card + Module.finrank ℚ K) := by
  let n : ℕ+ := ⟨3, by norm_num⟩
  calc
    (∏ v : ↥S,
        Nat.card
          ((v.1.adicCompletion K)ˣ ⧸
            (powMonoidHom 3 :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range)) =
        ∏ v : ↥S,
          3 * (3 * finitePlaceNthPowerDefect (K := K) n v.1) := by
      apply Finset.prod_congr rfl
      intro v _
      simpa [n] using
        card_finitePlace_nthPowerQuotient_eq_defect
          (K := K) n hmu v.1
    _ = (∏ _v : ↥S, 3 ^ 2) *
          ∏ v : ↥S,
            finitePlaceNthPowerDefect (K := K) n v.1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      ring
    _ = 3 ^ (2 * S.card) * 3 ^ Module.finrank ℚ K := by
      rw [prod_finitePlaceNthPowerDefect (K := K) n S]
      · norm_num [n, pow_mul]
      · simpa [n] using hS
    _ = 3 ^ (2 * S.card + Module.finrank ℚ K) := by
      rw [pow_add]

/-- Any support of at most six places above three has local cube-power product
at most `3 ^ 18` after the cubic cyclotomic base change. -/
theorem cyclotomicThree_finitePlace_cubicPowerQuotient_product_le
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (S : Finset (HeightOneSpectrum (𝓞 (CyclotomicField 3 F))))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 (CyclotomicField 3 F)),
        v.asIdeal ∣
            Ideal.span {((3 : ℕ) : 𝓞 (CyclotomicField 3 F))} →
          v ∈ S)
    (hcard : S.card ≤ 6) :
    (∏ v : ↥S,
        Nat.card
          ((v.1.adicCompletion (CyclotomicField 3 F))ˣ ⧸
            (powMonoidHom 3 :
              (v.1.adicCompletion (CyclotomicField 3 F))ˣ →*
                (v.1.adicCompletion (CyclotomicField 3 F))ˣ).range)) ≤
      3 ^ 18 := by
  let K := CyclotomicField 3 F
  have hmu : (primitiveRoots 3 K).Nonempty := by
    refine ⟨IsCyclotomicExtension.zeta 3 F K, ?_⟩
    exact (mem_primitiveRoots (by norm_num : 0 < 3)).2
      (IsCyclotomicExtension.zeta_spec 3 F K)
  rw [finitePlace_cubicPowerQuotient_product_eq K S hS hmu,
    cyclotomicThree_absolute_finrank F hcubic]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- There is a canonical finite support above three on which the product of
the local cube-power quotient cardinalities is at most `3 ^ 18`. -/
theorem exists_cyclotomicThree_finitePlaceSupport_product_le
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 (CyclotomicField 3 F))),
      (∀ v : HeightOneSpectrum (𝓞 (CyclotomicField 3 F)),
        v.asIdeal ∣
            Ideal.span {((3 : ℕ) : 𝓞 (CyclotomicField 3 F))} →
          v ∈ S) ∧
      (∏ v : ↥S,
          Nat.card
            ((v.1.adicCompletion (CyclotomicField 3 F))ˣ ⧸
              (powMonoidHom 3 :
                (v.1.adicCompletion (CyclotomicField 3 F))ˣ →*
                  (v.1.adicCompletion (CyclotomicField 3 F))ˣ).range)) ≤
        3 ^ 18 := by
  obtain ⟨S, hS, hcard⟩ :=
    exists_finitePlaceSupport_over_three (CyclotomicField 3 F)
  refine ⟨S, hS, ?_⟩
  apply cyclotomicThree_finitePlace_cubicPowerQuotient_product_le
    F hcubic S hS
  simpa [cyclotomicThree_absolute_finrank F hcubic] using hcard

end Submission.Tower
