import Submission.IsolatedPrincipalColumnOrthogonality

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite
local instance principalDegreeColumnOrthogonalityDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α
local instance principalDegreeColumnOrthogonalityDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem ordinaryTwoRegular_decomposition_expansion
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) :
    ordinaryTwoRegularClassFunction χ =
      ∑ φ : BrauerIrrep G,
        decompositionNumberAtOne χ φ •
          (⟨φ.character, brauerCharacter_conj φ.rep⟩ :
            BrauerClassFunctions G) := by
  symm
  simpa [decompositionNumberAtOne, brauerCharacterBasis,
    brauerIrrepClassFunction] using
    (Module.Basis.sum_repr (brauerCharacterBasis G)
      (ordinaryTwoRegularClassFunction χ))

theorem decomposition_formula_at_one
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (g : TwoRegularElements G) :
    χ.character (g : G) =
      ∑ φ : BrauerIrrep G,
        decompositionNumberAtOne χ φ * φ.character g := by
  have hexpansion := congrArg
    (fun f : BrauerClassFunctions G ↦ f.1 g)
    (ordinaryTwoRegular_decomposition_expansion χ)
  simpa [ordinaryTwoRegularClassFunction, Finset.sum_apply,
    smul_eq_mul] using hexpansion

theorem involution_not_isConj_twoRegular
    {G : Type*} [Group G] [Finite G]
    (a : G) (ha1 : a ≠ 1) (ha2 : a * a = 1)
    (g : TwoRegularElements G) :
    ¬ IsConj a (g : G) := by
  intro hconj
  have hg2 : (g : G) * (g : G) = 1 := by
    have hpow := hconj.pow 2
    rw [pow_two, ha2, isConj_one_right, pow_two] at hpow
    exact hpow
  have hgOrderDvd : orderOf (g : G) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by simpa only [pow_two] using hg2)
  have hgOrder : orderOf (g : G) = 1 :=
    g.property.coprime_two_right.eq_one_of_dvd hgOrderDvd
  have hg1 : (g : G) = 1 := orderOf_eq_one_iff.mp hgOrder
  exact ha1 (isConj_one_left.mp (by simpa only [hg1] using hconj))

theorem ordinaryDegreeColumn_twoRegularClassFunction_eq_zero
    {G : Type*} [Group G] [Finite G]
    (a : G) (ha1 : a ≠ 1) (ha2 : a * a = 1) :
    (∑ χ : OrdinaryIrrep G,
      star (χ.character a) • ordinaryTwoRegularClassFunction χ) = 0 := by
  apply Subtype.ext
  funext g
  have hnonconj : ¬ IsConj (g : G) a := by
    intro hconj
    exact involution_not_isConj_twoRegular a ha1 ha2 g hconj.symm
  have hzero := ordinaryCharacter_second_orthogonality_zero
    (g : G) a hnonconj
  simpa [ordinaryTwoRegularClassFunction, Finset.sum_apply,
    smul_eq_mul, mul_comm] using hzero

theorem decompositionNumberAtOne_column_eq_zero
    {G : Type*} [Group G] [Finite G]
    (a : G) (ha1 : a ≠ 1) (ha2 : a * a = 1)
    (φ : BrauerIrrep G) :
    ∑ χ : OrdinaryIrrep G,
      decompositionNumberAtOne χ φ * star (χ.character a) = 0 := by
  have hfunction := ordinaryDegreeColumn_twoRegularClassFunction_eq_zero
    a ha1 ha2
  have hcoordinate := congrArg
    (fun f : BrauerClassFunctions G ↦
      (brauerCharacterBasis G).repr f φ) hfunction
  simpa [decompositionNumberAtOne, map_sum, mul_comm] using hcoordinate

theorem decompositionNumberAtOne_eq_zero_of_block_ne
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G)
    (hne : Quotient.mk' (Sum.inl χ : BlockVertex G) ≠
      Quotient.mk' (Sum.inr φ : BlockVertex G)) :
    decompositionNumberAtOne χ φ = 0 := by
  by_contra hd
  apply hne
  exact Quotient.sound
    (Relation.EqvGen.rel _ _
      (show BlockAdjacent (Sum.inl χ : BlockVertex G) (Sum.inr φ) from hd))

theorem principal_decompositionNumberAtOne_column_eq_zero
    {G : Type*} [Group G] [Finite G]
    (a : G) (ha1 : a ≠ 1) (ha2 : a * a = 1)
    (φ : BrauerIrrep G)
    (hφ : Quotient.mk' (Sum.inr φ : BlockVertex G) = principalBlock G) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      decompositionNumberAtOne χ.1 φ * star (χ.1.character a) = 0 := by
  let p : OrdinaryIrrep G → Prop := fun χ ↦
    Quotient.mk' (Sum.inl χ : BlockVertex G) = principalBlock G
  let f : OrdinaryIrrep G → ℂ := fun χ ↦
    decompositionNumberAtOne χ φ * star (χ.character a)
  calc
    ∑ χ : PrincipalOrdinaryIrrep G,
        decompositionNumberAtOne χ.1 φ * star (χ.1.character a) =
        ∑ χ ∈ Finset.univ.filter p, f χ := by
          rw [Finset.sum_subtype (p := p)
            (Finset.univ.filter p) (by simp)]
          rfl
    _ = ∑ χ : OrdinaryIrrep G, f χ := by
      apply Finset.sum_subset (Finset.filter_subset p Finset.univ)
      intro χ _ hχ
      have hχNonprincipal :
          Quotient.mk' (Sum.inl χ : BlockVertex G) ≠ principalBlock G := by
        simpa [p] using hχ
      have hblockNe : Quotient.mk' (Sum.inl χ : BlockVertex G) ≠
          Quotient.mk' (Sum.inr φ : BlockVertex G) := by
        intro hblock
        exact hχNonprincipal (hblock.trans hφ)
      have hd := decompositionNumberAtOne_eq_zero_of_block_ne χ φ hblockNe
      simp only [f, hd, zero_mul]
    _ = 0 := decompositionNumberAtOne_column_eq_zero a ha1 ha2 φ

theorem principalBlock_degree_column_orthogonality
    {G : Type*} [Group G] [Finite G]
    (a : G) (ha1 : a ≠ 1) (ha2 : a * a = 1) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      χ.1.character a * star (χ.1.character 1) = 0 := by
  let oneRegular : TwoRegularElements G := ⟨1, isTwoRegular_one⟩
  have hformula (χ : PrincipalOrdinaryIrrep G) :
      χ.1.character 1 =
        ∑ φ : BrauerIrrep G,
          decompositionNumberAtOne χ.1 φ * φ.character oneRegular := by
    simpa only [oneRegular] using decomposition_formula_at_one χ.1 oneRegular
  have hforward :
      ∑ χ : PrincipalOrdinaryIrrep G,
        χ.1.character 1 * star (χ.1.character a) = 0 := by
    calc
      ∑ χ : PrincipalOrdinaryIrrep G,
          χ.1.character 1 * star (χ.1.character a) =
          ∑ χ : PrincipalOrdinaryIrrep G,
            ∑ φ : BrauerIrrep G,
              (decompositionNumberAtOne χ.1 φ *
                star (χ.1.character a)) * φ.character oneRegular := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [hformula χ, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro φ _
            ring
      _ = ∑ φ : BrauerIrrep G,
          (∑ χ : PrincipalOrdinaryIrrep G,
            decompositionNumberAtOne χ.1 φ *
              star (χ.1.character a)) * φ.character oneRegular := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro φ _
            rw [Finset.sum_mul]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro φ _
        by_cases hφ : Quotient.mk' (Sum.inr φ : BlockVertex G) =
            principalBlock G
        · rw [principal_decompositionNumberAtOne_column_eq_zero
            a ha1 ha2 φ hφ, zero_mul]
        · have hlocal :
              ∑ χ : PrincipalOrdinaryIrrep G,
                decompositionNumberAtOne χ.1 φ *
                  star (χ.1.character a) = 0 := by
            apply Finset.sum_eq_zero
            intro χ _
            have hblockNe : Quotient.mk' (Sum.inl χ.1 : BlockVertex G) ≠
                Quotient.mk' (Sum.inr φ : BlockVertex G) := by
              intro hblock
              exact hφ (hblock.symm.trans χ.2)
            have hd := decompositionNumberAtOne_eq_zero_of_block_ne
              χ.1 φ hblockNe
            rw [hd, zero_mul]
          rw [hlocal, zero_mul]
  have hconjugate := congrArg star hforward
  simpa only [star_sum, star_mul, star_star, star_zero] using hconjugate

end

end Submission
