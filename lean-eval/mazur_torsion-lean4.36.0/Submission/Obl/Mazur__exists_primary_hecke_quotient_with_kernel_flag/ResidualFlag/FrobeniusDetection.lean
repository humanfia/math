import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.DegreeOnePrimes
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (G : Type*) [Group G] [MulSemiringAction G (𝓞 L)] [SMulCommClass G (𝓞 K) (𝓞 L)]
private theorem norm_eq_of_frob_one (Q : PrimeIdeal L) (h : IsArithFrobAt (𝓞 K) (1:G) Q.asIdeal) :
    Q.asIdeal.absNorm = (Q.asIdeal.under (𝓞 K)).absNorm := by
  let P := Q.asIdeal.under (𝓞 K)
  let : P.IsMaximal := (Q.under (𝓞 K)).isMaximal
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q.asIdeal
  let := Fintype.ofFinite ((𝓞 K) ⧸ P)
  have H : FiniteField.frobeniusAlgHom ((𝓞 K) ⧸ P) ((𝓞 L) ⧸ Q.asIdeal) = 1 := by
    ext1 x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    change (Ideal.Quotient.mk Q.asIdeal y)^Fintype.card ((𝓞 K) ⧸ P) = Ideal.Quotient.mk Q.asIdeal y
    simpa -congrConsts only [Nat.card_eq_fintype_card, MulSemiringAction.toAlgHom_apply, one_smul] using (h.mk_apply y).symm
  have hf : Q.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal P Q.asIdeal, ← FiniteField.orderOf_frobeniusAlgHom, H, orderOf_one]
  simpa -congrConsts only [hf, pow_one] using (Ideal.absNorm_pow_inertiaDeg P Q.asIdeal).symm
private theorem frob_of_stabilizes_of_frob_one (Q : PrimeIdeal L)
    (h : IsArithFrobAt (𝓞 K) (1:G) Q.asIdeal) (g : G) (hg : g • Q.asIdeal = Q.asIdeal) :
    IsArithFrobAt (𝓞 K) g Q.asIdeal := by
  let P := Q.asIdeal.under (𝓞 K)
  let := Fintype.ofFinite ((𝓞 K) ⧸ P)
  let := Fintype.ofFinite ((𝓞 L) ⧸ Q.asIdeal)
  have he := norm_eq_of_frob_one K L G Q h
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard] at he
  have hc : Fintype.card ((𝓞 K) ⧸ P) = Fintype.card ((𝓞 L) ⧸ Q.asIdeal) := by
    simpa -congrConsts only [Nat.card_eq_fintype_card] using he.symm
  let e := Ideal.Quotient.stabilizerHom Q.asIdeal P G ⟨g,hg⟩
  have hsurj := ((Fintype.bijective_iff_injective_and_card (algebraMap ((𝓞 K) ⧸ P) ((𝓞 L) ⧸ Q.asIdeal))).mpr
    ⟨Ideal.algebraMap_quotient_injective,hc⟩).2
  have hh (x) : e x = x := by
    obtain ⟨v,rfl⟩ := hsurj x
    exact e.commutes v
  intro x
  apply Ideal.Quotient.eq.mp
  rw [map_pow]
  exact (hh (Ideal.Quotient.mk Q.asIdeal x)).trans (by simpa -congrConsts using h.mk_apply x)
variable [Finite G] [Nontrivial G] [Algebra.IsInvariant (𝓞 K) (𝓞 L) G]
/-- In any nontrivial Galois extension there is a nonidentity Frobenius above
a prime of the base of absolute degree one, away from any finite set. -/
theorem exists_nontrivial_relative_frob (bad : Finset ℕ) :
    ∃ (Q : PrimeIdeal L) (g : G), (Q.asIdeal.under (𝓞 K)).inertiaDeg ℤ = 1 ∧
      (rationalPrime L Q).val ∉ bad ∧ g ≠ 1 ∧ IsArithFrobAt (𝓞 K) g Q.asIdeal := by
  classical
  let res : PrimeIdeal L → PrimeIdeal K := HeightOneSpectrum.under (𝓞 K)
  obtain ⟨P,hdeg,hbad,hpair⟩ := exists_degree_one_without_two_lifts K L bad res
  obtain ⟨I,hm,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P.asIdeal
  let Q : PrimeIdeal L := ⟨I, hm.isPrime, Ideal.ne_bot_of_mem_primesOver P.ne_bot ⟨hm.isPrime,hl⟩⟩
  have hQ : res Q = P := HeightOneSpectrum.ext_iff.mpr hl.over.symm
  have hb (T : PrimeIdeal L) (ht : res T = P) : (rationalPrime L T).val ∉ bad := by
    have hs : P.asIdeal.under ℤ = T.asIdeal.under ℤ := by
      rw [← ht]
      exact Ideal.under_under T.asIdeal
    simpa -congrConsts only [rationalPrime, ← hs] using hbad
  by_contra hn
  have hall (T : PrimeIdeal L) (ht : res T = P) (g : G) (hg : IsArithFrobAt (𝓞 K) g T.asIdeal) : g = 1 := by
    by_contra H
    exact hn ⟨T,g,(show (res T).asIdeal.inertiaDeg ℤ = 1 from ht ▸ hdeg),hb T ht,H,hg⟩
  have h1 (T : PrimeIdeal L) (ht : res T = P) : IsArithFrobAt (𝓞 K) (1:G) T.asIdeal := by
    obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) G T.asIdeal
    exact hall T ht g hg ▸ hg
  obtain ⟨g,hg⟩ := exists_ne (1:G)
  have hnQ : g • Q.asIdeal ≠ Q.asIdeal := fun eq ↦ hg (hall Q hQ g (frob_of_stabilizes_of_frob_one K L G Q (h1 Q hQ) g eq))
  let I' := g • Q.asIdeal
  have hl' : I'.LiesOver P.asIdeal := ⟨hl.over.trans (Ideal.under_smul (𝓞 K) Q.asIdeal g).symm⟩
  let Q' : PrimeIdeal L := ⟨I', Ideal.IsPrime.smul g, Ideal.ne_bot_of_mem_primesOver P.ne_bot ⟨Ideal.IsPrime.smul g,hl'⟩⟩
  have hQ' : res Q' = P := HeightOneSpectrum.ext_iff.mpr hl'.over.symm
  let f : Bool ↪ PrimeIdeal L := ⟨fun i ↦ if i then Q' else Q, by
    intro i j hij
    have e : Q' ≠ Q := fun h ↦ hnQ (congrArg HeightOneSpectrum.asIdeal h)
    cases i <;> cases j <;> simp_all -congrConsts⟩
  apply hpair ⟨f,?_⟩
  intro i
  have ht : res (f i) = P := by cases i <;> assumption
  refine ⟨ht,?_⟩
  rw [← ht]
  exact norm_eq_of_frob_one K L G _ (h1 _ ht)
/-- Every nontrivial subgroup of a finite Galois group of a number field
over ℚ contains a nonidentity arithmetic Frobenius outside any finite set
of rational primes. -/
theorem exists_subgroup_frob (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (H : Subgroup Gal(E/ℚ)) [Nontrivial H] (bad : Finset ℕ) :
    ∃ (Q : PrimeIdeal E) (g : H), (rationalPrime E Q).val ∉ bad ∧
      g ≠ 1 ∧ IsArithFrobAt ℤ (g.val : Gal(E/ℚ)) Q.asIdeal := by
  let F : IntermediateField ℚ E := FixedPoints.intermediateField H
  let : IsGaloisGroup H F E := IsGaloisGroup.subgroup Gal(E/ℚ) ℚ E H
  let : MulSemiringAction H (𝓞 E) := RingOfIntegers.instMulSemiringAction E
  let : IsGaloisGroup H (𝓞 F) (𝓞 E) := IsGaloisGroup.of_isFractionRing H (𝓞 F) (𝓞 E) F E
  let : SMulCommClass H (𝓞 F) (𝓞 E) := IsGaloisGroup.commutes
  let : Algebra.IsInvariant (𝓞 F) (𝓞 E) H := IsGaloisGroup.isInvariant
  obtain ⟨Q,g,hf,hbad,hg,hF⟩ := exists_nontrivial_relative_frob F E H bad
  refine ⟨Q,g,hbad,hg,?_⟩
  have he : Nat.card ((𝓞 F) ⧸ Q.asIdeal.under (𝓞 F)) = Nat.card (ℤ ⧸ Q.asIdeal.under ℤ) := by
    rw [← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard]
    have h := Ideal.absNorm_pow_inertiaDeg ((Q.asIdeal.under (𝓞 F)).under ℤ) (Q.asIdeal.under (𝓞 F))
    rw [hf,pow_one,Ideal.under_under] at h
    exact h.symm
  intro x
  have h := hF x
  change g.val • x - x ^ Nat.card ((𝓞 F) ⧸ Q.asIdeal.under (𝓞 F)) ∈ Q.asIdeal at h
  change g.val • x - x ^ Nat.card (ℤ ⧸ Q.asIdeal.under ℤ) ∈ Q.asIdeal
  exact he ▸ h
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
