import Submission.CoherentBrauerLift
import Submission.TwoModularSystem
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Localization.Cardinality

namespace Submission

open Cardinal

instance brauerWittRingCharZero : CharZero BrauerWittRing := by
  rw [CharZero.charZero_iff_forall_prime_ne_zero]
  intro prime hprime
  by_cases hprimeTwo : prime = 2
  · simpa [hprimeTwo] using WittVector.p_nonzero 2 BrauerField
  · intro hzero
    have hresidue : (prime : BrauerField) = 0 := by
      simpa using congrArg brauerWittReduction hzero
    have htwoDvd : 2 ∣ prime :=
      (CharP.cast_eq_zero_iff BrauerField 2 prime).mp hresidue
    rcases (Nat.dvd_prime hprime).mp htwoDvd with htwoOne | htwoPrime
    · omega
    · exact hprimeTwo htwoPrime.symm

abbrev BrauerWittFractionField := FractionRing BrauerWittRing

abbrev BrauerWittAlgebraicClosure :=
  AlgebraicClosure BrauerWittFractionField

private def brauerWittRingCoefficientsEquiv :
    BrauerWittRing ≃ (ℕ → BrauerField) where
  toFun x := x.coeff
  invFun coefficients := WittVector.mk 2 coefficients
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private theorem brauerField_cardinalMk : #BrauerField = ℵ₀ := by
  apply le_antisymm
  · calc
      #BrauerField ≤ max #(ZMod 2) ℵ₀ :=
        Algebra.IsAlgebraic.cardinalMk_le_max (ZMod 2) BrauerField
      _ = ℵ₀ := by simp
  · exact aleph0_le_mk BrauerField

theorem brauerWittRing_cardinalMk : #BrauerWittRing = 𝔠 := by
  rw [mk_congr brauerWittRingCoefficientsEquiv, mk_pi,
    prod_const, brauerField_cardinalMk, mk_nat]
  simp only [lift_id]
  exact aleph0_power_aleph0

theorem brauerWittFractionField_cardinalMk :
    #BrauerWittFractionField = 𝔠 := by
  rw [FractionRing.cardinalMk, brauerWittRing_cardinalMk]

theorem brauerWittAlgebraicClosure_cardinalMk :
    #BrauerWittAlgebraicClosure = 𝔠 := by
  apply le_antisymm
  · calc
      #BrauerWittAlgebraicClosure ≤
          max #BrauerWittFractionField ℵ₀ :=
        Algebra.IsAlgebraic.cardinalMk_le_max BrauerWittFractionField
          BrauerWittAlgebraicClosure
      _ = 𝔠 := by
        rw [brauerWittFractionField_cardinalMk]
        exact max_eq_left aleph0_le_continuum
  · rw [← brauerWittFractionField_cardinalMk]
    exact mk_le_of_injective
      (algebraMap BrauerWittFractionField
        BrauerWittAlgebraicClosure).injective

private theorem nonempty_brauerWittAlgebraicClosureEquivComplex :
    Nonempty (BrauerWittAlgebraicClosure ≃+* ℂ) := by
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [brauerWittAlgebraicClosure_cardinalMk]
    exact aleph0_lt_continuum
  · apply Cardinal.eq.mp
    exact brauerWittAlgebraicClosure_cardinalMk.trans mk_complex.symm

noncomputable def brauerWittAlgebraicClosureEquivComplex :
    BrauerWittAlgebraicClosure ≃+* ℂ :=
  Classical.choice nonempty_brauerWittAlgebraicClosureEquivComplex

noncomputable def brauerWittComplexEmbedding : BrauerWittRing →+* ℂ :=
  brauerWittAlgebraicClosureEquivComplex.toRingHom.comp
    ((algebraMap BrauerWittFractionField
      BrauerWittAlgebraicClosure).comp
        (algebraMap BrauerWittRing BrauerWittFractionField))

theorem brauerWittComplexEmbedding_injective :
    Function.Injective brauerWittComplexEmbedding :=
  brauerWittAlgebraicClosureEquivComplex.injective.comp
    ((algebraMap BrauerWittFractionField
      BrauerWittAlgebraicClosure).injective.comp
        (IsFractionRing.injective BrauerWittRing
          BrauerWittFractionField))

noncomputable def brauerWittGroupAlgebraComplexification
    (G : Type*) [Group G] :
    MonoidAlgebra BrauerWittRing G →+* MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G brauerWittComplexEmbedding

theorem brauerWittGroupAlgebraComplexification_injective
    (G : Type*) [Group G] :
    Function.Injective (brauerWittGroupAlgebraComplexification G) := by
  intro x y hxy
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  apply brauerWittComplexEmbedding_injective
  have hcoeff := congrArg (fun z : MonoidAlgebra ℂ G ↦ z.coeff g) hxy
  simpa [brauerWittGroupAlgebraComplexification,
    MonoidAlgebra.coeff_mapRingHom] using hcoeff

noncomputable def brauerWittRootLift (n : ℕ) :
    rootsOfUnity n BrauerField →* ℂˣ :=
  (Units.map brauerWittComplexEmbedding).comp
    ((Units.map (WittVector.teichmuller 2)).comp
      (rootsOfUnity n BrauerField).subtype)

theorem brauerWittRootLift_injective (n : ℕ) :
    Function.Injective (brauerWittRootLift n) := by
  have hteichmuller : Function.Injective
      (WittVector.teichmuller 2 : BrauerField →* BrauerWittRing) := by
    intro x y hxy
    have hcoeff := congrArg (fun z : BrauerWittRing ↦ z.coeff 0) hxy
    simpa using hcoeff
  exact (Units.map_injective brauerWittComplexEmbedding_injective).comp
    ((Units.map_injective hteichmuller).comp
      (rootsOfUnity n BrauerField).subtype_injective)

private noncomputable def brauerWittRootsHom (n : ℕ) :
    rootsOfUnity n BrauerField →* rootsOfUnity n ℂ where
  toFun root := ⟨brauerWittRootLift n root, by
    change (brauerWittRootLift n root) ^ n = 1
    rw [← map_pow]
    have hroot : root ^ n = 1 := by
      apply Subtype.ext
      exact root.prop
    rw [hroot, map_one]⟩
  map_one' := Subtype.ext (map_one (brauerWittRootLift n))
  map_mul' root other := Subtype.ext
    (map_mul (brauerWittRootLift n) root other)

private theorem brauerWittRootsHom_injective (n : ℕ) :
    Function.Injective (brauerWittRootsHom n) := by
  intro root other h
  apply brauerWittRootLift_injective n
  exact congrArg Subtype.val h

noncomputable def brauerWittOddRootsEquiv (n : ℕ) (hn : Odd n) :
    rootsOfUnity n BrauerField ≃* rootsOfUnity n ℂ := by
  letI : NeZero n := ⟨(Odd.pos hn).ne'⟩
  apply MulEquiv.ofBijective (brauerWittRootsHom n)
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨brauerWittRootsHom_injective n, ?_⟩
  exact Nat.card_congr
    (Classical.choice (exists_oddRootsEquiv n hn)).toEquiv

@[simp]
theorem brauerWittOddRootsEquiv_apply (n : ℕ) (hn : Odd n)
    (root : rootsOfUnity n BrauerField) :
    ((brauerWittOddRootsEquiv n hn root : rootsOfUnity n ℂ) : ℂˣ) =
      brauerWittRootLift n root :=
  rfl

noncomputable def coherentWittOddRootsEquiv : CoherentOddRootsEquiv where
  equiv := brauerWittOddRootsEquiv
  compatible := by
    intro m n hm hn hmn root
    apply Subtype.ext
    rfl

end Submission
