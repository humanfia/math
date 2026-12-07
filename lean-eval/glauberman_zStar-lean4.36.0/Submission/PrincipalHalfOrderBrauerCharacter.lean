import Submission.SecondInvolutionCharacterColumns
import Submission.InvolutionProduct

namespace Submission

noncomputable section

theorem involutionProduct_pow_half_succ_mem_halfOrderCentralizer_public
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    involutionProduct t P X g ^
        (halfOrderExponent t P X ht1 ht2 g + 1) ∈
      halfOrderCentralizer t P X ht1 ht2 g := by
  rw [halfOrderCentralizer, Subgroup.mem_centralizer_iff]
  intro z hz
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact ((Commute.pow_pow_self (involutionProduct t P X g)
    (halfOrderExponent t P X ht1 ht2 g + 1)
    (halfOrderExponent t P X ht1 ht2 g)).zpow_right i).symm.eq

noncomputable def involutionProductSuccessorInHalfOrderCentralizer
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    halfOrderCentralizer t P X ht1 ht2 g :=
  ⟨involutionProduct t P X g ^
      (halfOrderExponent t P X ht1 ht2 g + 1),
    involutionProduct_pow_half_succ_mem_halfOrderCentralizer_public
      t P X ht1 ht2 g⟩

theorem involutionProductSuccessorInHalfOrderCentralizer_mem_oddCore
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    involutionProductSuccessorInHalfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g ∈
      oddCore (halfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g) := by
  simpa only [involutionProductSuccessorInHalfOrderCentralizer] using
    (involutionProduct_pow_half_succ_mem_oddCore
      hsmaller t P hcounter hcore X g R hRweak)

noncomputable def involutionProductSuccessorTwoRegular
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    TwoRegularElements
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) :=
  ⟨involutionProductSuccessorInHalfOrderCentralizer
      t P X hcounter.1 hcounter.2.1 g,
    Odd.of_dvd_nat
      (odd_card_oddCore
        (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
      (Subgroup.orderOf_dvd_natCard
        (oddCore (halfOrderCentralizer
          t P X hcounter.1 hcounter.2.1 g))
        (involutionProductSuccessorInHalfOrderCentralizer_mem_oddCore
          hsmaller t P hcounter hcore X g R hRweak))⟩

@[simp]
theorem involutionProductSuccessorTwoRegular_coe
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    (((involutionProductSuccessorTwoRegular
        hsmaller t P hcounter hcore X g R hRweak :
          halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) : G)) =
      involutionProduct t P X g ^
        (halfOrderExponent t P X hcounter.1 hcounter.2.1 g + 1) := rfl

theorem involutionProductSuccessorTwoRegular_mem_oddCore
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    (involutionProductSuccessorTwoRegular
        hsmaller t P hcounter hcore X g R hRweak :
      halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) ∈
      oddCore (halfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g) :=
  involutionProductSuccessorInHalfOrderCentralizer_mem_oddCore
    hsmaller t P hcounter hcore X g R hRweak

theorem principalBlock_brauerCharacter_involutionProduct_pow_eq_one
    {G : Type} [Group G] [Fintype G]
    (_hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (_hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (_hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R)
    (φ : PrincipalBrauerIrrep
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (v : TwoRegularElements
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (_hv : ((v : halfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g) : G) =
      involutionProduct t P X g ^
        (halfOrderExponent t P X hcounter.1 hcounter.2.1 g + 1))
    (hvO : (v : halfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g) ∈
      oddCore (halfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g)) :
    φ.1.character v = φ.1.character ⟨1, isTwoRegular_one⟩ := by
  exact principalBlock_brauerCharacter_eq_one_on_oddCore φ v hvO

theorem principalBlock_character_involutionProduct_eq_halfOrderPower_of_support
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R)
    (χ : PrincipalOrdinaryIrrep G)
    (hsupport : ∀ φ : BrauerIrrep
        (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g),
      Quotient.mk' (Sum.inr φ : BlockVertex
          (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g)) ≠
        principalBlock
          (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) →
      generalizedDecompositionNumber χ.1
        (halfOrderPower t P X hcounter.1 hcounter.2.1 g) φ = 0) :
    χ.1.character (involutionProduct t P X g) =
      χ.1.character
        (halfOrderPower t P X hcounter.1 hcounter.2.1 g) := by
  let u := halfOrderPower t P X hcounter.1 hcounter.2.1 g
  let v := involutionProductSuccessorTwoRegular
    hsmaller t P hcounter hcore X g R hRweak
  let oneRegular : TwoRegularElements
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) :=
    ⟨1, isTwoRegular_one⟩
  have huP : IsPGroup 2 (Subgroup.zpowers u) :=
    second_involution_zpowers_isPGroup u
      (halfOrderPower_ne_one t P X hcounter.1 hcounter.2.1 g)
      (halfOrderPower_sq t P X hcounter.1 hcounter.2.1 g)
  have huv : u * (v : G) = involutionProduct t P X g := by
    change involutionProduct t P X g ^
          halfOrderExponent t P X hcounter.1 hcounter.2.1 g *
        involutionProduct t P X g ^
          (halfOrderExponent t P X hcounter.1 hcounter.2.1 g + 1) =
      involutionProduct t P X g
    rw [← pow_add]
    have horder := orderOf_involutionProduct_eq_two_mul_halfOrderExponent
      t P X hcounter.1 hcounter.2.1 g
    calc
      involutionProduct t P X g ^
          (halfOrderExponent t P X hcounter.1 hcounter.2.1 g +
            (halfOrderExponent t P X hcounter.1 hcounter.2.1 g + 1)) =
          involutionProduct t P X g ^
            (orderOf (involutionProduct t P X g) + 1) := by
              rw [horder]
              congr 1
              omega
      _ = involutionProduct t P X g := by
        rw [pow_succ, pow_orderOf_eq_one, one_mul]
  have hformulaV := generalizedDecomposition_formula χ.1 u huP v
  rw [huv] at hformulaV
  have hformulaOne := generalizedDecomposition_formula χ.1 u huP oneRegular
  have huOne : u * (oneRegular : G) = u := by
    change u * (1 : G) = u
    exact mul_one u
  change χ.1.character (involutionProduct t P X g) = χ.1.character u
  rw [← huOne, hformulaV, hformulaOne]
  apply Finset.sum_congr rfl
  intro φ _
  by_cases hφ : Quotient.mk' (Sum.inr φ : BlockVertex
        (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g)) =
      principalBlock
        (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g)
  · have hcharacter :=
      principalBlock_brauerCharacter_involutionProduct_pow_eq_one
        hsmaller t P hcounter hcore X g R hRweak ⟨φ, hφ⟩ v
          (involutionProductSuccessorTwoRegular_coe
            hsmaller t P hcounter hcore X g R hRweak)
          (involutionProductSuccessorTwoRegular_mem_oddCore
            hsmaller t P hcounter hcore X g R hRweak)
    exact congrArg
      (fun value : ℂ ↦ generalizedDecompositionNumber χ.1 u φ * value)
      hcharacter
  · have hd : generalizedDecompositionNumber χ.1 u φ = 0 := by
      exact hsupport φ hφ
    rw [hd, zero_mul, zero_mul]

end

end Submission
