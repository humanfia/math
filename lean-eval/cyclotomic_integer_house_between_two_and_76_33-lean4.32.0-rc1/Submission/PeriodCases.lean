import Submission.PeriodHigher
import Submission.PeriodBounds
import Submission.UniformPeriod

namespace Submission.PeriodCases

open NumberField
open scoped ZMod

theorem algebraicPeriodOrbit_card_le_four_of_fourth_certificate
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (S : Finset (ZMod p))
    (hnonempty : S.Nonempty) (hproper : S.card < p)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) p m S) <
      (76 : ℝ) / 33)
    (hsmall : PeriodEnergy.belowHouseFourthMomentThreshold S →
      (PeriodEnergy.nonzeroDilationOrbit S).card ≤ 4) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) p m S).card ≤ 4 := by
  exact UniformPeriod.algebraicPeriodOrbit_card_le_four_of_small_dilation_orbit
    p m hpm S hnonempty hproper hhouse hsmall

theorem algebraicPeriodOrbit_card_le_four_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {3 * m} ℚ K]
    (hpm : Nat.Coprime 3 m) (S : Finset (ZMod 3))
    (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card ∈ PeriodFinite.cardsThree)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) 3 m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) 3 m S).card ≤ 4 := by
  letI : NeZero 3 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
    3 m hpm S
  · apply Finset.card_pos.mp
    simp [PeriodFinite.cardsThree] at hcard
    omega
  · simp [PeriodFinite.cardsThree] at hcard
    omega
  · exact hhouse
  · exact PeriodFinite.small_orbit_three S hneg hcard

theorem algebraicPeriodOrbit_card_le_four_five
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (S : Finset (ZMod 5))
    (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card ∈ PeriodFinite.cardsFive)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) 5 m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) 5 m S).card ≤ 4 := by
  letI : NeZero 5 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
    5 m hpm S
  · apply Finset.card_pos.mp
    simp [PeriodFinite.cardsFive] at hcard
    omega
  · simp [PeriodFinite.cardsFive] at hcard
    omega
  · exact hhouse
  · exact PeriodFinite.small_orbit_five S hneg hcard

theorem algebraicPeriodOrbit_card_le_four_seven
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) (S : Finset (ZMod 7))
    (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card ∈ PeriodFinite.cardsSeven)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) 7 m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) 7 m S).card ≤ 4 := by
  letI : NeZero 7 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
    7 m hpm S
  · apply Finset.card_pos.mp
    simp [PeriodFinite.cardsSeven] at hcard
    omega
  · simp [PeriodFinite.cardsSeven] at hcard
    omega
  · exact hhouse
  · exact PeriodFinite.small_orbit_seven S hneg hcard

theorem algebraicPeriodOrbit_card_le_four_eleven
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) (S : Finset (ZMod 11))
    (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 3 ∨ S.card ∈ PeriodHigher.cardsElevenHigher)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) 11 m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) 11 m S).card ≤ 4 := by
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hnonempty : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS
    rcases hcard with hcard | hcard <;>
      simp [hS, PeriodHigher.cardsElevenHigher] at hcard
  have hproper : S.card < 11 := by
    rcases hcard with hcard | hcard
    · omega
    · simp [PeriodHigher.cardsElevenHigher] at hcard
      omega
  rcases hcard with hthree | hhigher
  · apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
      11 m hpm S hnonempty hproper hhouse
    exact PeriodFinite.small_orbit_eleven_card_three S hneg hthree
  · let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
    have hupper (q : ZMod 11) (hq : q ≠ 0) :
        ‖PeriodEnergy.periodValue (Cassels.phaseRoot_isPrimitive 11 m ι) S q‖ <
          (76 : ℝ) / 33 :=
      PeriodOrbit.periodValue_norm_lt_of_algebraicPeriod_house_lt
        11 m hpm S hhouse ι q hq
    have hthreshold :=
      PeriodHigher.belowHouseTwentySecondMomentThreshold_of_period_norm_lt
        (Cassels.phaseRoot_isPrimitive 11 m ι) S hnonempty hproper hupper
    exact (PeriodOrbit.algebraicPeriodOrbit_card_le_nonzeroDilationOrbit_card
      (K := K) 11 m S).trans
        (PeriodHigher.small_dilation_orbit_eleven S hneg hhigher hthreshold)

theorem algebraicPeriodOrbit_card_le_four_thirteen
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {13 * m} ℚ K]
    (hpm : Nat.Coprime 13 m) (S : Finset (ZMod 13))
    (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card ∈ PeriodFinite.cardsThirteen)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) 13 m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) 13 m S).card ≤ 4 := by
  letI : NeZero 13 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
    13 m hpm S
  · apply Finset.card_pos.mp
    simp [PeriodFinite.cardsThirteen] at hcard
    omega
  · simp [PeriodFinite.cardsThirteen] at hcard
    omega
  · exact hhouse
  · exact PeriodFinite.small_orbit_thirteen S hneg hcard

theorem algebraicPeriodOrbit_card_le_four_seventeen
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {17 * m} ℚ K]
    (hpm : Nat.Coprime 17 m) (S : Finset (ZMod 17))
    (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card ∈ PeriodFinite.cardsSeventeen)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) 17 m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) 17 m S).card ≤ 4 := by
  letI : NeZero 17 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
    17 m hpm S
  · apply Finset.card_pos.mp
    simp [PeriodFinite.cardsSeventeen] at hcard
    omega
  · simp [PeriodFinite.cardsSeventeen] at hcard
    omega
  · exact hhouse
  · exact PeriodFinite.small_orbit_seventeen S hneg hcard

theorem algebraicPeriodOrbit_card_le_four_nineteen
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {19 * m} ℚ K]
    (hpm : Nat.Coprime 19 m) (S : Finset (ZMod 19))
    (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card ∈ PeriodFinite.cardsNineteen)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) 19 m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) 19 m S).card ≤ 4 := by
  letI : NeZero 19 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
    19 m hpm S
  · apply Finset.card_pos.mp
    simp [PeriodFinite.cardsNineteen] at hcard
    omega
  · simp [PeriodFinite.cardsNineteen] at hcard
    omega
  · exact hhouse
  · exact PeriodFinite.small_orbit_nineteen S hneg hcard

theorem algebraicPeriodOrbit_card_le_four_twentyThree
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {23 * m} ℚ K]
    (hpm : Nat.Coprime 23 m) (S : Finset (ZMod 23))
    (hneg : PeriodEnergy.NegationStable S) (hcard : S.card = 4)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) 23 m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) 23 m S).card ≤ 4 := by
  letI : NeZero 23 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
    23 m hpm S (Finset.card_pos.mp (by omega)) (by omega) hhouse
  exact PeriodFinite.small_orbit_twentyThree S hneg hcard

theorem algebraicPeriodOrbit_card_le_four_of_card_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (S : Finset (ZMod p))
    (hneg : PeriodEnergy.NegationStable S) (hcard : S.card = 3)
    (hproper : S.card < p)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) p m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) p m S).card ≤ 4 := by
  by_cases hp : 11 ≤ p
  · apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
      p m hpm S (Finset.card_pos.mp (by omega)) hproper hhouse
    intro hthreshold
    exact
      (PeriodBounds.not_belowHouseFourthMomentThreshold_of_negationStable_card_three_of_eleven_le
        S hneg hcard hp hthreshold).elim
  · have hpPrime : p.Prime := Fact.out
    have hp_le : p ≤ 10 := by omega
    interval_cases p
    all_goals norm_num at hpPrime
    all_goals try omega
    · exact algebraicPeriodOrbit_card_le_four_five m hpm S hneg
        (by simp [PeriodFinite.cardsFive, hcard]) hhouse
    · exact algebraicPeriodOrbit_card_le_four_seven m hpm S hneg
        (by simp [PeriodFinite.cardsSeven, hcard]) hhouse

theorem algebraicPeriodOrbit_card_le_four_of_card_four
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (S : Finset (ZMod p))
    (hneg : PeriodEnergy.NegationStable S) (hcard : S.card = 4)
    (hproper : S.card < p)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) p m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) p m S).card ≤ 4 := by
  by_cases hp : 29 ≤ p
  · apply algebraicPeriodOrbit_card_le_four_of_fourth_certificate
      p m hpm S (Finset.card_pos.mp (by omega)) hproper hhouse
    intro hthreshold
    exact
      (PeriodBounds.not_belowHouseFourthMomentThreshold_of_card_four_of_twentyNine_le
        S hcard hp hthreshold).elim
  · have hpPrime : p.Prime := Fact.out
    have hp_le : p ≤ 28 := by omega
    interval_cases p
    all_goals norm_num at hpPrime
    all_goals try omega
    · exact algebraicPeriodOrbit_card_le_four_five m hpm S hneg
        (by simp [PeriodFinite.cardsFive, hcard]) hhouse
    · exact algebraicPeriodOrbit_card_le_four_seven m hpm S hneg
        (by simp [PeriodFinite.cardsSeven, hcard]) hhouse
    · exact algebraicPeriodOrbit_card_le_four_eleven m hpm S hneg
        (Or.inr (by simp [PeriodHigher.cardsElevenHigher, hcard])) hhouse
    · exact algebraicPeriodOrbit_card_le_four_thirteen m hpm S hneg
        (by simp [PeriodFinite.cardsThirteen, hcard]) hhouse
    · exact algebraicPeriodOrbit_card_le_four_seventeen m hpm S hneg
        (by simp [PeriodFinite.cardsSeventeen, hcard]) hhouse
    · exact algebraicPeriodOrbit_card_le_four_nineteen m hpm S hneg
        (by simp [PeriodFinite.cardsNineteen, hcard]) hhouse
    · exact algebraicPeriodOrbit_card_le_four_twentyThree m hpm S hneg
        hcard hhouse

theorem algebraicPeriodOrbit_card_le_four_of_card_five_of_le_nineteen
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (S : Finset (ZMod p))
    (hneg : PeriodEnergy.NegationStable S) (hcard : S.card = 5)
    (hproper : S.card < p) (hp : p ≤ 19)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) p m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) p m S).card ≤ 4 := by
  have hpPrime : p.Prime := Fact.out
  interval_cases p
  all_goals norm_num at hpPrime
  all_goals try omega
  · exact algebraicPeriodOrbit_card_le_four_seven m hpm S hneg
      (by simp [PeriodFinite.cardsSeven, hcard]) hhouse
  · exact algebraicPeriodOrbit_card_le_four_eleven m hpm S hneg
      (Or.inr (by simp [PeriodHigher.cardsElevenHigher, hcard])) hhouse
  · exact algebraicPeriodOrbit_card_le_four_thirteen m hpm S hneg
      (by simp [PeriodFinite.cardsThirteen, hcard]) hhouse
  · exact algebraicPeriodOrbit_card_le_four_seventeen m hpm S hneg
      (by simp [PeriodFinite.cardsSeventeen, hcard]) hhouse
  · exact algebraicPeriodOrbit_card_le_four_nineteen m hpm S hneg
      (by simp [PeriodFinite.cardsNineteen, hcard]) hhouse

theorem algebraicPeriodOrbit_card_le_four_of_card_six_or_seven_of_le_thirteen
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (S : Finset (ZMod p))
    (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 6 ∨ S.card = 7)
    (hproper : S.card < p) (hp : p ≤ 13)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) p m S) <
      (76 : ℝ) / 33) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) p m S).card ≤ 4 := by
  have hpPrime : p.Prime := Fact.out
  interval_cases p
  all_goals norm_num at hpPrime
  all_goals try omega
  · rcases hcard with hcard | hcard
    · exact algebraicPeriodOrbit_card_le_four_seven m hpm S hneg
        (by simp [PeriodFinite.cardsSeven, hcard]) hhouse
    · omega
  · exact algebraicPeriodOrbit_card_le_four_eleven m hpm S hneg
      (Or.inr (by rcases hcard with hcard | hcard <;>
        simp [PeriodHigher.cardsElevenHigher, hcard])) hhouse
  · exact algebraicPeriodOrbit_card_le_four_thirteen m hpm S hneg
      (by rcases hcard with hcard | hcard <;>
          simp [PeriodFinite.cardsThirteen, hcard]) hhouse

end Submission.PeriodCases
