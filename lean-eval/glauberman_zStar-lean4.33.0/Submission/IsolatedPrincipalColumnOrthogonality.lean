import Submission.IsolatedPrincipalDecomposition
import Submission.PrincipalGeneralizedDecompositionSupport
import Submission.OrdinaryCharacters

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite
local instance isolatedPrincipalColumnOrthogonalityDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α
local instance isolatedPrincipalColumnOrthogonalityDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem involution_not_isConj_mul_twoRegularCentralizer
    {G : Type} [Group G] [Finite G]
    (a b : G) (ha2 : a * a = 1) (hb2 : b * b = 1)
    (hab : ¬ IsConj a b)
    (v : TwoRegularElements
      (Subgroup.centralizer (Subgroup.zpowers b : Set G))) :
    ¬ IsConj a (b * (v : G)) := by
  intro hconj
  have hproductSquare : (b * (v : G)) * (b * (v : G)) = 1 := by
    have hpow := hconj.pow 2
    rw [pow_two, ha2, isConj_one_right, pow_two] at hpow
    exact hpow
  have hvb : (v : G) * b = b * (v : G) :=
    ((Subgroup.mem_centralizer_iff.mp v.1.property) b
      (Subgroup.mem_zpowers b)).symm
  have hv2 : (v : G) * (v : G) = 1 := by
    have hrewrite :
        (b * (v : G)) * (b * (v : G)) =
          (b * b) * ((v : G) * (v : G)) := by
      calc
        (b * (v : G)) * (b * (v : G)) =
            b * ((v : G) * b) * (v : G) := by group
        _ = b * (b * (v : G)) * (v : G) := by rw [hvb]
        _ = (b * b) * ((v : G) * (v : G)) := by group
    rw [hrewrite, hb2, one_mul] at hproductSquare
    exact hproductSquare
  have hvOdd : Odd (orderOf (v : G)) := by
    simpa only [IsTwoRegular, Subgroup.orderOf_coe] using v.property
  have hvOrderDvd : orderOf (v : G) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by simpa only [pow_two] using hv2)
  have hvOrder : orderOf (v : G) = 1 :=
    hvOdd.coprime_two_right.eq_one_of_dvd hvOrderDvd
  have hv1 : (v : G) = 1 := orderOf_eq_one_iff.mp hvOrder
  exact hab (by simpa only [hv1, mul_one] using hconj)

theorem ordinaryColumn_sectionClassFunction_eq_zero
    {G : Type} [Group G] [Finite G]
    (a b : G) (ha2 : a * a = 1) (hb2 : b * b = 1)
    (hab : ¬ IsConj a b) :
    (∑ χ : OrdinaryIrrep G,
      star (χ.character a) • ordinarySectionClassFunction χ b) = 0 := by
  apply Subtype.ext
  funext v
  have hnonconj : ¬ IsConj (b * (v : G)) a := by
    intro hconj
    exact involution_not_isConj_mul_twoRegularCentralizer
      a b ha2 hb2 hab v hconj.symm
  have hzero := ordinaryCharacter_second_orthogonality_zero
    (b * (v : G)) a hnonconj
  simpa [ordinarySectionClassFunction, Finset.sum_apply,
    smul_eq_mul, mul_comm] using hzero

theorem generalizedDecomposition_column_eq_zero
    {G : Type} [Group G] [Finite G]
    (a b : G) (ha2 : a * a = 1) (hb2 : b * b = 1)
    (hab : ¬ IsConj a b)
    (φ : BrauerIrrep
      (Subgroup.centralizer (Subgroup.zpowers b : Set G))) :
    ∑ χ : OrdinaryIrrep G,
      generalizedDecompositionNumber χ b φ * star (χ.character a) = 0 := by
  have hfunction := ordinaryColumn_sectionClassFunction_eq_zero
    a b ha2 hb2 hab
  have hcoordinate := congrArg
    (fun f : BrauerClassFunctions
        (Subgroup.centralizer (Subgroup.zpowers b : Set G)) ↦
      (brauerCharacterBasis
        (Subgroup.centralizer (Subgroup.zpowers b : Set G))).repr f φ)
    hfunction
  simpa [generalizedDecompositionNumber, map_sum, mul_comm] using hcoordinate

theorem principal_generalizedDecomposition_column_eq_zero
    {G : Type} [Group G] [Finite G]
    (a b : G) (ha2 : a * a = 1) (hb2 : b * b = 1)
    (hab : ¬ IsConj a b)
    (hbP : IsPGroup 2 (Subgroup.zpowers b))
    (φ : BrauerIrrep
      (Subgroup.centralizer (Subgroup.zpowers b : Set G)))
    (hφ : Quotient.mk' (Sum.inr φ :
        BlockVertex (Subgroup.centralizer (Subgroup.zpowers b : Set G))) =
      principalBlock (Subgroup.centralizer (Subgroup.zpowers b : Set G))) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      generalizedDecompositionNumber χ.1 b φ * star (χ.1.character a) = 0 := by
  let p : OrdinaryIrrep G → Prop := fun χ ↦
    Quotient.mk' (Sum.inl χ : BlockVertex G) = principalBlock G
  let f : OrdinaryIrrep G → ℂ := fun χ ↦
    generalizedDecompositionNumber χ b φ * star (χ.character a)
  calc
    ∑ χ : PrincipalOrdinaryIrrep G,
        generalizedDecompositionNumber χ.1 b φ * star (χ.1.character a) =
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
      have hd : generalizedDecompositionNumber χ b φ = 0 :=
        generalizedDecompositionNumber_eq_zero_of_not_principalBlock_principalLocal
          (G := G) χ hχNonprincipal b hb2 hbP φ hφ
      simp only [f, hd, zero_mul]
    _ = 0 := generalizedDecomposition_column_eq_zero a b ha2 hb2 hab φ

theorem principalBlock_column_orthogonality_of_isolated_involution
    {G : Type} [Group G] [Finite G]
    (a b : G) (ha2 : a * a = 1)
    (hb1 : b ≠ 1) (hb2 : b * b = 1)
    (hisolated : ∀ g : G,
      (g * b * g⁻¹) * b = b * (g * b * g⁻¹) → g * b * g⁻¹ = b)
    (hab : ¬ IsConj a b)
    (hbP : IsPGroup 2 (Subgroup.zpowers b)) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      χ.1.character a * star (χ.1.character b) = 0 := by
  let oneRegular : TwoRegularElements
      (Subgroup.centralizer (Subgroup.zpowers b : Set G)) :=
    ⟨1, isTwoRegular_one⟩
  have hformula (χ : PrincipalOrdinaryIrrep G) :
      χ.1.character b =
        ∑ φ : BrauerIrrep
            (Subgroup.centralizer (Subgroup.zpowers b : Set G)),
          generalizedDecompositionNumber χ.1 b φ * φ.character oneRegular := by
    simpa only [oneRegular, Subgroup.coe_one, mul_one] using
      (generalizedDecomposition_formula χ.1 b hbP oneRegular)
  have hforward :
      ∑ χ : PrincipalOrdinaryIrrep G,
        χ.1.character b * star (χ.1.character a) = 0 := by
    calc
      ∑ χ : PrincipalOrdinaryIrrep G,
          χ.1.character b * star (χ.1.character a) =
          ∑ χ : PrincipalOrdinaryIrrep G,
            ∑ φ : BrauerIrrep
                (Subgroup.centralizer (Subgroup.zpowers b : Set G)),
              (generalizedDecompositionNumber χ.1 b φ *
                star (χ.1.character a)) * φ.character oneRegular := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [hformula χ, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro φ _
            ring
      _ = ∑ φ : BrauerIrrep
            (Subgroup.centralizer (Subgroup.zpowers b : Set G)),
          (∑ χ : PrincipalOrdinaryIrrep G,
            generalizedDecompositionNumber χ.1 b φ *
              star (χ.1.character a)) * φ.character oneRegular := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro φ _
            rw [Finset.sum_mul]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro φ _
        by_cases hφ : Quotient.mk' (Sum.inr φ :
            BlockVertex
              (Subgroup.centralizer (Subgroup.zpowers b : Set G))) =
          principalBlock (Subgroup.centralizer (Subgroup.zpowers b : Set G))
        · rw [principal_generalizedDecomposition_column_eq_zero
            a b ha2 hb2 hab hbP φ hφ, zero_mul]
        · have hlocal :
              ∑ χ : PrincipalOrdinaryIrrep G,
                generalizedDecompositionNumber χ.1 b φ *
                  star (χ.1.character a) = 0 := by
            apply Finset.sum_eq_zero
            intro χ _
            have hd : generalizedDecompositionNumber χ.1 b φ = 0 :=
              secondMain_principalBlock_decompositionNumber_eq_zero_of_isolated_involution
                (G := G) χ b hb1 hb2 hisolated hbP φ hφ
            rw [hd, zero_mul]
          rw [hlocal, zero_mul]
  have hconjugate := congrArg star hforward
  simpa only [star_sum, star_mul, star_star, star_zero] using hconjugate

end

end Submission
