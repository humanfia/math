import Submission.PrincipalThirdMain
import Submission.ConditionalFinalCharacterSum
import Submission.ClassSum
import Submission.ShiftedFusion

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem ordinaryIrrep_character_eq_of_isConj
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) {a b : G}
    (hab : IsConj a b) : χ.character a = χ.character b := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hab
  exact (FDRep.char_conj χ.rep a g).symm

theorem principalBlock_character_product_eq
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (w : G) (hwP : w ∈ P)
    (hw1 : w ≠ 1) (hw2 : w * w = 1) (hwt : w ≠ t)
    (χ : PrincipalOrdinaryIrrep G) (g : G) :
    χ.1.character (t * w) = χ.1.character (t * (g * w * g⁻¹)) := by
  let X : SecondInvolutionWitness t P :=
    ⟨w, hwP, hw1, hw2,
      second_involution_not_isConj t w P hcounter.2.2.1 hwP hwt⟩
  obtain ⟨R, hRweak⟩ := exists_halfOrderCentralizer_sylow
    hsmaller t P hcounter hcore X g
  have hhalf := principalBlock_character_involutionProduct_eq_halfOrderPower
    hsmaller t P hcounter hcore X g R hRweak χ
  have hconj := isConj_involution_mul_second_halfOrderPower_of_counterexample
    hsmaller t P hcounter hcore X g R hRweak
  have hconjCharacter : χ.1.character (t * X.1) =
      χ.1.character
        (halfOrderPower t P X hcounter.1 hcounter.2.1 g) :=
    ordinaryIrrep_character_eq_of_isConj χ.1 hconj
  change χ.1.character (t * X.1) =
    χ.1.character (involutionProduct t P X g)
  exact hconjCharacter.trans hhalf.symm

theorem principalBlock_character_mul_eq_degree_mul_product
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P)
    (χ : PrincipalOrdinaryIrrep G) :
    χ.1.character t * χ.1.character X.1 =
      χ.1.character 1 * χ.1.character (t * X.1) := by
  apply character_mul_eq_degree_mul_of_class_product_constant χ.1 t X.1
  intro a b ha hb
  obtain ⟨r, hr⟩ := isConj_iff.mp ha
  obtain ⟨s, hs⟩ := isConj_iff.mp hb
  let g := r⁻¹ * s
  have hproduct : r * (t * (g * X.1 * g⁻¹)) * r⁻¹ = a * b := by
    dsimp only [g]
    rw [← hr, ← hs]
    group
  calc
    χ.1.character (a * b) =
        χ.1.character (r * (t * (g * X.1 * g⁻¹)) * r⁻¹) := by rw [hproduct]
    _ = χ.1.character (t * (g * X.1 * g⁻¹)) :=
      FDRep.char_conj χ.1.rep (t * (g * X.1 * g⁻¹)) r
    _ = χ.1.character (t * X.1) :=
      (principalBlock_character_product_eq hsmaller t P hcounter hcore
        X.1 X.2.1 X.2.2.1 X.2.2.2.1
        (fun hxt ↦ X.2.2.2.2 (by
          simpa only [hxt] using IsConj.refl t)) χ g).symm

theorem principalBlock_product_mul_involution_eq_degree_mul_second
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P)
    (χ : PrincipalOrdinaryIrrep G) :
    χ.1.character (t * X.1) * χ.1.character t =
      χ.1.character 1 * χ.1.character X.1 := by
  have hcomm : t * X.1 = X.1 * t :=
    weaklyClosedIn_commute_of_mem t X.1 P hcounter.2.2.1 X.2.1
  have hXt : X.1 ≠ t := by
    intro hXt
    exact X.2.2.2.2 (by simpa only [hXt] using IsConj.refl t)
  let w := t * X.1
  have hwP : w ∈ P := P.mul_mem hcounter.2.2.1.1 X.2.1
  have hw1 : w ≠ 1 := by
    intro hw
    have hw' : t * X.1 = 1 := hw
    apply hXt
    calc
      X.1 = t * (t * X.1) := by rw [← mul_assoc, hcounter.2.1, one_mul]
      _ = t := by rw [hw', mul_one]
  have hw2 : w * w = 1 := by
    dsimp only [w]
    calc
      (t * X.1) * (t * X.1) = (t * t) * (X.1 * X.1) := by
        rw [mul_assoc, ← mul_assoc X.1 t X.1, ← hcomm]
        group
      _ = 1 := by rw [hcounter.2.1, X.2.2.2.1, one_mul]
  have hwt : w ≠ t := by
    intro hwt
    have hwt' : t * X.1 = t := hwt
    apply X.2.2.1
    calc
      X.1 = t * (t * X.1) := by rw [← mul_assoc, hcounter.2.1, one_mul]
      _ = 1 := by rw [hwt', hcounter.2.1]
  let Y : SecondInvolutionWitness t P :=
    ⟨w, hwP, hw1, hw2,
      second_involution_not_isConj t w P hcounter.2.2.1 hwP hwt⟩
  have hfirst := principalBlock_character_mul_eq_degree_mul_product
    hsmaller t P hcounter hcore Y χ
  calc
    χ.1.character (t * X.1) * χ.1.character t =
        χ.1.character t * χ.1.character (t * X.1) := mul_comm _ _
    _ = χ.1.character 1 * χ.1.character X.1 := by
      simpa only [Y, w, ← mul_assoc, hcounter.2.1, one_mul] using hfirst

theorem principalBlock_character_second_eq_zero_or_involution_sq
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P)
    (χ : PrincipalOrdinaryIrrep G) :
    χ.1.character X.1 = 0 ∨
      χ.1.character t ^ 2 = χ.1.character 1 ^ 2 := by
  apply character_second_eq_zero_or_involution_sq_of_product_relations
    χ.1 t X.1
  · exact principalBlock_character_mul_eq_degree_mul_product
      hsmaller t P hcounter hcore X χ
  · exact principalBlock_product_mul_involution_eq_degree_mul_second
      hsmaller t P hcounter hcore X χ

end

end Submission
