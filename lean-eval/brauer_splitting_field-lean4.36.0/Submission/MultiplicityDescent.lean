import Submission.BrauerCertificate

namespace Submission.Helpers

open scoped BigOperators TensorProduct

noncomputable section

section DescendedCharacters

variable {G : Type} [Group G] [Fintype G]

/-- A complex class function is realized by a representation descending to
the exponent cyclotomic field. -/
def IsDescendedCharacter (chi : G → ℂ) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (_ : FiniteDimensional ℂ U) (tau : Representation ℂ G U),
    Descends (cyclotomicEmbedding G) tau ∧ tau.character = chi

/-- The zero character is realized by the zero representation. -/
theorem isDescendedCharacter_zero :
    IsDescendedCharacter (G := G) 0 := by
  let K := CyclotomicField (Monoid.exponent G) ℚ
  let W := Fin 0 → K
  let U := Fin 0 → ℂ
  let sigma : Representation K G W := Representation.trivial K G W
  let tau : Representation ℂ G U := Representation.trivial ℂ G U
  have htau : Descends (cyclotomicEmbedding G) tau := by
    letI : Algebra K ℂ := (cyclotomicEmbedding G).toAlgebra
    refine ⟨W, inferInstance, inferInstance, sigma,
      LinearEquiv.ofSubsingleton (ℂ ⊗[K] W) U, ?_⟩
    intro g x
    exact Subsingleton.elim _ _
  refine ⟨U, inferInstance, inferInstance, inferInstance, tau, htau, ?_⟩
  funext g
  simp only [tau, Representation.character, Pi.zero_apply]
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 0))]
  simp [Matrix.trace]

/-- Descended characters are closed under addition. -/
theorem IsDescendedCharacter.add
    {chi psi : G → ℂ}
    (hchi : IsDescendedCharacter chi)
    (hpsi : IsDescendedCharacter psi) :
    IsDescendedCharacter (chi + psi) := by
  rcases hchi with ⟨U, instAddU, instModuleU, instFiniteU, tau, htau, hcharTau⟩
  rcases hpsi with
    ⟨T, instAddT, instModuleT, instFiniteT, upsilon, hupsilon, hcharUpsilon⟩
  letI : AddCommGroup U := instAddU
  letI : Module ℂ U := instModuleU
  letI : FiniteDimensional ℂ U := instFiniteU
  letI : AddCommGroup T := instAddT
  letI : Module ℂ T := instModuleT
  letI : FiniteDimensional ℂ T := instFiniteT
  refine ⟨U × T, inferInstance, inferInstance, inferInstance,
    tau.prod upsilon, Descends.prod (cyclotomicEmbedding G) tau upsilon
      htau hupsilon, ?_⟩
  rw [Representation.character_prod, hcharTau, hcharUpsilon]

/-- Descended characters are closed under natural multiples. -/
theorem IsDescendedCharacter.nsmul
    {chi : G → ℂ} (hchi : IsDescendedCharacter chi) (n : ℕ) :
    IsDescendedCharacter (n • chi) := by
  induction n with
  | zero =>
      simpa using isDescendedCharacter_zero (G := G)
  | succ n ih =>
      convert ih.add hchi using 1
      funext g
      simp [add_mul]

/-- A finite sum of descended characters is descended. -/
theorem isDescendedCharacter_finset_sum
    {ι : Type} (s : Finset ι) (chi : ι → G → ℂ)
    (hchi : ∀ i ∈ s, IsDescendedCharacter (chi i)) :
    IsDescendedCharacter (∑ i ∈ s, chi i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using isDescendedCharacter_zero (G := G)
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hchi i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hchi j (Finset.mem_insert_of_mem hj))

end DescendedCharacters

section GCDDescent

variable {G V : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Once every monomial multiplicity is realized by a descended isotypic
block, gcd one of those multiplicities forces the irreducible representation
itself to descend. -/
theorem Descends.of_brauerMultiplicityGCD_eq_one
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hgcd : brauerMultiplicityGCD rho = 1)
    (hblock : ∀ a : BrauerAtom G,
      IsDescendedCharacter
        (brauerMultiplicity rho a • rho.character)) :
    Descends (cyclotomicEmbedding G) rho := by
  classical
  obtain ⟨c, hc⟩ :=
    exists_brauerMultiplicity_int_combination rho hgcd
  let m : BrauerAtom G → ℕ := brauerMultiplicity rho
  let p : BrauerAtom G → ℕ := fun a => (c a).toNat
  let q : BrauerAtom G → ℕ := fun a => (-c a).toNat
  have hc_split (a : BrauerAtom G) :
      c a = (p a : ℤ) - (q a : ℤ) := by
    cases hca : c a with
    | ofNat n =>
        cases n with
        | zero => simp [p, q, hca]
        | succ n => simp [p, q, hca]
    | negSucc n =>
        simp [p, q, hca, Int.negSucc_eq]
  have hcounts :
      1 + ∑ a, q a * m a = ∑ a, p a * m a := by
    have hc' :
        ((∑ a, p a * m a : ℕ) : ℤ) -
            ((∑ a, q a * m a : ℕ) : ℤ) =
          1 := by
      simp only [Nat.cast_sum, Nat.cast_mul]
      calc
        (∑ a, (p a : ℤ) * (m a : ℤ)) -
              ∑ a, (q a : ℤ) * (m a : ℤ) =
            ∑ a, (m a : ℤ) * c a := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro a _
              rw [hc_split]
              ring
        _ = 1 := by simpa [m] using hc
    omega
  have hnegative :
      IsDescendedCharacter
        (∑ a, q a • (m a • rho.character)) := by
    simpa using isDescendedCharacter_finset_sum
      (G := G) Finset.univ
      (fun a => q a • (m a • rho.character))
      (fun a _ => (hblock a).nsmul (q a))
  have hpositive :
      IsDescendedCharacter
        (∑ a, p a • (m a • rho.character)) := by
    simpa using isDescendedCharacter_finset_sum
      (G := G) Finset.univ
      (fun a => p a • (m a • rho.character))
      (fun a _ => (hblock a).nsmul (p a))
  have hnegative_character :
      (∑ a, q a • (m a • rho.character)) =
        (∑ a, q a * m a) • rho.character := by
    simpa [mul_assoc] using
      (Finset.sum_nsmul_assoc Finset.univ
        (fun a => q a * m a) rho.character)
  have hpositive_character :
      (∑ a, p a • (m a • rho.character)) =
        (∑ a, p a * m a) • rho.character := by
    simpa [mul_assoc] using
      (Finset.sum_nsmul_assoc Finset.univ
        (fun a => p a * m a) rho.character)
  rcases hnegative with
    ⟨U, instAddU, instModuleU, instFiniteU, tau, htau, hcharTau⟩
  rcases hpositive with
    ⟨T, instAddT, instModuleT, instFiniteT, upsilon, hupsilon,
      hcharUpsilon⟩
  letI : AddCommGroup U := instAddU
  letI : Module ℂ U := instModuleU
  letI : FiniteDimensional ℂ U := instFiniteU
  letI : AddCommGroup T := instAddT
  letI : Module ℂ T := instModuleT
  letI : FiniteDimensional ℂ T := instFiniteT
  apply Descends.of_character_stable
    (cyclotomicEmbedding G) rho tau upsilon
  · rw [Representation.character_prod, hcharTau, hcharUpsilon,
      hnegative_character, hpositive_character, ← hcounts,
      add_nsmul, one_nsmul]
  · exact htau
  · exact hupsilon

end GCDDescent

end

end Submission.Helpers
