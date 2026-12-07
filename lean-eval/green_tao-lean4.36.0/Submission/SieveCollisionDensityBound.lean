import Submission.SieveCollisionSupport

noncomputable section

open scoped BigOperators

namespace Submission.SieveCollisionDensityBound

open Finset
open Submission.LinearForms
open Submission.SieveCollisionSupport
open Submission.SieveEffective
open Submission.SieveEulerLocalProduct
open Submission.SieveExceptionalPrime
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocal
open Submission.SieveLocalEstimate
open Submission.SieveLocalPrime
open Submission.SievePrimewise
open Submission.SieveQuotientAverage

theorem abs_prod_sub_prod_le_sum_erase
    {ι : Type*} [DecidableEq ι] (support : Finset ι)
    (first second majorant : ι → ℝ)
    (hFirstNonnegative : ∀ index ∈ support, 0 ≤ first index)
    (hSecondNonnegative : ∀ index ∈ support, 0 ≤ second index)
    (hFirstBound : ∀ index ∈ support, first index ≤ majorant index)
    (hSecondBound : ∀ index ∈ support, second index ≤ majorant index) :
    |(∏ index ∈ support, first index) - ∏ index ∈ support, second index| ≤
      ∑ index ∈ support,
        |first index - second index| *
          ∏ other ∈ support.erase index, majorant other := by
  induction support using Finset.induction_on with
  | empty => simp
  | @insert selected support hSelected ih =>
      have hMajorantNonnegative : ∀ index ∈ support, 0 ≤ majorant index := by
        intro index hIndex
        exact (hFirstNonnegative index (mem_insert_of_mem hIndex)).trans
          (hFirstBound index (mem_insert_of_mem hIndex))
      have hFirstProductNonnegative :
          0 ≤ ∏ index ∈ support, first index :=
        Finset.prod_nonneg fun index hIndex =>
          hFirstNonnegative index (mem_insert_of_mem hIndex)
      have hFirstProductBound :
          (∏ index ∈ support, first index) ≤
            ∏ index ∈ support, majorant index :=
        Finset.prod_le_prod₀
          (fun index hIndex => hFirstNonnegative index (mem_insert_of_mem hIndex))
          (fun index hIndex => hFirstBound index (mem_insert_of_mem hIndex))
      have hInduction := ih
        (fun index hIndex => hFirstNonnegative index (mem_insert_of_mem hIndex))
        (fun index hIndex => hSecondNonnegative index (mem_insert_of_mem hIndex))
        (fun index hIndex => hFirstBound index (mem_insert_of_mem hIndex))
        (fun index hIndex => hSecondBound index (mem_insert_of_mem hIndex))
      have hSelectedSecondNonnegative : 0 ≤ second selected :=
        hSecondNonnegative selected (mem_insert_self selected support)
      have hSelectedSecondBound : second selected ≤ majorant selected :=
        hSecondBound selected (mem_insert_self selected support)
      have hSelectedMajorantNonnegative : 0 ≤ majorant selected :=
        hSelectedSecondNonnegative.trans hSelectedSecondBound
      have hFirstTerm :
          |first selected - second selected| *
              (∏ index ∈ support, first index) ≤
            |first selected - second selected| *
              ∏ index ∈ support, majorant index :=
        mul_le_mul_of_nonneg_left hFirstProductBound (abs_nonneg _)
      have hSecondTerm :
          second selected *
              |(∏ index ∈ support, first index) -
                ∏ index ∈ support, second index| ≤
            majorant selected *
              ∑ index ∈ support,
                |first index - second index| *
                  ∏ other ∈ support.erase index, majorant other := by
        exact mul_le_mul hSelectedSecondBound hInduction
          (abs_nonneg _) hSelectedMajorantNonnegative
      rw [prod_insert hSelected, prod_insert hSelected]
      calc
        |first selected * (∏ index ∈ support, first index) -
            second selected * ∏ index ∈ support, second index| =
            |(first selected - second selected) *
                (∏ index ∈ support, first index) +
              second selected *
                ((∏ index ∈ support, first index) -
                  ∏ index ∈ support, second index)| := by ring_nf
        _ ≤ |(first selected - second selected) *
                (∏ index ∈ support, first index)| +
              |second selected *
                ((∏ index ∈ support, first index) -
                  ∏ index ∈ support, second index)| :=
          abs_add_le _ _
        _ = |first selected - second selected| *
              (∏ index ∈ support, first index) +
            second selected *
              |(∏ index ∈ support, first index) -
                ∏ index ∈ support, second index| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hFirstProductNonnegative,
            abs_of_nonneg hSelectedSecondNonnegative]
        _ ≤ |first selected - second selected| *
              (∏ index ∈ support, majorant index) +
            majorant selected *
              ∑ index ∈ support,
                |first index - second index| *
                  ∏ other ∈ support.erase index, majorant other :=
          add_le_add hFirstTerm hSecondTerm
        _ = ∑ index ∈ insert selected support,
              |first index - second index| *
                ∏ other ∈ (insert selected support).erase index,
                  majorant other := by
          rw [sum_insert hSelected, erase_insert hSelected]
          congr 1
          rw [mul_sum]
          apply Finset.sum_congr rfl
          intro index hIndex
          have hIndexNe : index ≠ selected := by
            intro hEqual
            subst index
            exact hSelected hIndex
          rw [erase_insert_of_ne (Ne.symm hIndexNe), prod_insert]
          · ring
          · intro hMember
            exact hSelected (Finset.mem_of_mem_erase hMember)

noncomputable def assignmentPrimeLocalDensity
    {arity forms : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) (prime : ℕ) : ℝ :=
  if hPrime : prime.Prime then
    sieveConfigurationDensity hPrime.pos wModulus residue family
      (primePowerAssignment prime assignment)
  else
    1

noncomputable def assignmentPrimeIndependentDensity
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) (prime : ℕ) : ℝ :=
  ((1 : ℝ) / prime) ^ (primeSelectedIndices prime assignment).card

def collisionPrimeSupport {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) : Finset ℕ :=
  (assignmentLcm assignment).primeFactors.filter fun prime =>
    2 ≤ (primeSelectedIndices prime assignment).card

theorem assignmentLocalDensity_eq_primeProduct
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    assignmentLocalDensity wModulus residue family assignment
        (mem_squarefreeDivisorAssignments.mp hAssignment).1 =
      ∏ prime ∈ (assignmentLcm assignment).primeFactors,
        assignmentPrimeLocalDensity wModulus residue family assignment prime := by
  have hDivisorAssignment :=
    (mem_squarefreeDivisorAssignments.mp hAssignment).1
  unfold assignmentLocalDensity
  rw [sieveConfigurationDensity_primewise family assignment hDivisorAssignment,
    ← Finset.prod_coe_sort (assignmentLcm assignment).primeFactors
      (assignmentPrimeLocalDensity wModulus residue family assignment)]
  apply Finset.prod_congr rfl
  intro prime hPrimeMember
  have hPrime := Nat.prime_of_mem_primeFactors prime.property
  rw [squarefree_primeLocalDensity_eq_primeDensity family assignment hAssignment
    prime]
  simp only [assignmentPrimeLocalDensity, hPrime, dite_true]

theorem independentAssignmentDensity_eq_primeProduct
    {forms level wModulus : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hCoprime : AssignmentWCoprime wModulus assignment) :
    independentAssignmentDensity wModulus assignment =
      ∏ prime ∈ (assignmentLcm assignment).primeFactors,
        assignmentPrimeIndependentDensity assignment prime := by
  have hAssignmentPositive := assignmentLcm_pos
    (mem_squarefreeDivisorAssignments.mp hAssignment).1
  rw [independentAssignmentDensity_eq_one_div_assignmentLcm hCoprime]
  calc
    1 / (assignmentLcm assignment : ℝ) =
        1 / ((∏ prime ∈ (assignmentLcm assignment).primeFactors,
          prime ^ (assignmentLcm assignment).factorization prime : ℕ) : ℝ) := by
      rw [← Nat.prod_primeFactors_pow_factorization hAssignmentPositive.ne']
    _ = ∏ prime ∈ (assignmentLcm assignment).primeFactors,
          1 / ((prime : ℝ) ^ (assignmentLcm assignment).factorization prime) := by
      push_cast
      rw [Finset.prod_div_distrib]
      simp
    _ = ∏ prime ∈ (assignmentLcm assignment).primeFactors,
          ((1 : ℝ) / prime) ^
            (assignmentLcm assignment).factorization prime := by
      apply Finset.prod_congr rfl
      intro prime hPrime
      rw [one_div_pow]
    _ = ∏ prime ∈ (assignmentLcm assignment).primeFactors,
          assignmentPrimeIndependentDensity assignment prime := by
      apply Finset.prod_congr rfl
      intro prime hPrimeMember
      rw [assignmentLcm_factorization_eq_selectedCard hAssignment
        (Nat.prime_of_mem_primeFactors hPrimeMember)]
      rfl

lemma assignmentPrimeLocalDensity_nonnegative
    {arity forms wModulus residue prime : ℕ}
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) :
    0 ≤ assignmentPrimeLocalDensity wModulus residue family assignment prime := by
  unfold assignmentPrimeLocalDensity
  split_ifs
  · exact simultaneousDivisibilityDensity_nonnegative _ _ _
  · norm_num

lemma assignmentPrimeIndependentDensity_nonnegative
    {forms prime : ℕ} (assignment : Fin forms → ℕ × ℕ) :
    0 ≤ assignmentPrimeIndependentDensity assignment prime := by
  unfold assignmentPrimeIndependentDensity
  positivity

theorem assignmentPrimeLocalDensity_le_majorant
    {arity forms level ambient bound w residue prime : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors) :
    assignmentPrimeLocalDensity (primorial w) residue family assignment prime ≤
      primeLocalCardinalityBound prime assignment := by
  have hPrime := Nat.prime_of_mem_primeFactors hPrimeMember
  rw [assignmentPrimeLocalDensity, dif_pos hPrime]
  simpa only [primeLocalCardinalityBound] using
    primeDensity_le_cardinality_bound_primorial hPrime hBound hResidue family
      hBounded hAmbient assignment hAssignment

theorem assignmentPrimeIndependentDensity_le_majorant
    {forms level prime : ℕ} (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors) :
    assignmentPrimeIndependentDensity assignment prime ≤
      primeLocalCardinalityBound prime assignment := by
  have hPrime := Nat.prime_of_mem_primeFactors hPrimeMember
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment
    ⟨prime, hPrimeMember⟩
  have hCardPositive : 0 < (primeSelectedIndices prime assignment).card :=
    Finset.card_pos.mpr hSelected
  have hBaseNonnegative : 0 ≤ (1 : ℝ) / prime := by positivity
  have hPrimePositive : (0 : ℝ) < prime := by exact_mod_cast hPrime.pos
  have hBaseOne : (1 : ℝ) / prime ≤ 1 := by
    apply (div_le_one₀ hPrimePositive).2
    exact_mod_cast hPrime.one_le
  unfold assignmentPrimeIndependentDensity primeLocalCardinalityBound
  rw [if_neg (by omega : (primeSelectedIndices prime assignment).card ≠ 0)]
  by_cases hOne : (primeSelectedIndices prime assignment).card = 1
  · rw [if_pos hOne, hOne, pow_one]
  · rw [if_neg hOne]
    exact pow_le_pow_of_le_one hBaseNonnegative hBaseOne (by omega)

theorem assignmentPrimeLocalDensity_eq_independent_of_card_eq_one
    {arity forms level ambient bound w residue prime : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hCoprime : AssignmentWCoprime (primorial w) assignment)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors)
    (hCard : (primeSelectedIndices prime assignment).card = 1) :
    assignmentPrimeLocalDensity (primorial w) residue family assignment prime =
      assignmentPrimeIndependentDensity assignment prime := by
  have hPrime := Nat.prime_of_mem_primeFactors hPrimeMember
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment
    ⟨prime, hPrimeMember⟩
  have hPrimeW := prime_not_dvd_modulus_of_assignmentWCoprime
    hCoprime hPrime hSelected
  have hLarge := exceptionalPrimeBound_lt_of_not_dvd_primorial
    hPrime hBound hPrimeW
  have hFamilyPrime := admissibleFamilyMod_of_large_prime
    family hBounded hAmbient hLarge
  rw [assignmentPrimeLocalDensity, dif_pos hPrime,
    assignmentPrimeIndependentDensity, hCard, pow_one]
  exact primeDensity_eq_one_div_of_selected_card_eq_one
    hPrime hPrimeW family hFamilyPrime assignment hAssignment hCard

theorem assignmentPrimeDensityDifference_le_collision
    {arity forms level ambient bound w residue prime : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hCoprime : AssignmentWCoprime (primorial w) assignment)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors) :
    |assignmentPrimeLocalDensity (primorial w) residue family assignment prime -
        assignmentPrimeIndependentDensity assignment prime| ≤
      if 2 ≤ (primeSelectedIndices prime assignment).card then
        2 * ((1 : ℝ) / prime) ^ 2
      else
        0 := by
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment
    ⟨prime, hPrimeMember⟩
  have hCardPositive : 0 < (primeSelectedIndices prime assignment).card :=
    Finset.card_pos.mpr hSelected
  by_cases hCollision : 2 ≤ (primeSelectedIndices prime assignment).card
  · rw [if_pos hCollision]
    have hCardZero : (primeSelectedIndices prime assignment).card ≠ 0 := by omega
    have hCardOne : (primeSelectedIndices prime assignment).card ≠ 1 := by omega
    have hActualNonnegative := assignmentPrimeLocalDensity_nonnegative
      family assignment (prime := prime) (wModulus := primorial w) (residue := residue)
    have hIndependentNonnegative :=
      assignmentPrimeIndependentDensity_nonnegative assignment (prime := prime)
    have hActualBound := assignmentPrimeLocalDensity_le_majorant
      hBound hResidue family hBounded hAmbient assignment hAssignment hPrimeMember
    have hIndependentBound := assignmentPrimeIndependentDensity_le_majorant
      assignment hAssignment hPrimeMember
    have hMajorant : primeLocalCardinalityBound prime assignment =
        ((1 : ℝ) / prime) ^ 2 := by
      simp only [primeLocalCardinalityBound, hCardZero, hCardOne, if_false]
    rw [hMajorant] at hActualBound hIndependentBound
    calc
      |assignmentPrimeLocalDensity (primorial w) residue family assignment prime -
          assignmentPrimeIndependentDensity assignment prime| ≤
          |assignmentPrimeLocalDensity (primorial w) residue family assignment prime| +
            |assignmentPrimeIndependentDensity assignment prime| := abs_sub _ _
      _ = assignmentPrimeLocalDensity (primorial w) residue family assignment prime +
            assignmentPrimeIndependentDensity assignment prime := by
        rw [abs_of_nonneg hActualNonnegative,
          abs_of_nonneg hIndependentNonnegative]
      _ ≤ ((1 : ℝ) / prime) ^ 2 + ((1 : ℝ) / prime) ^ 2 :=
        add_le_add hActualBound hIndependentBound
      _ = 2 * ((1 : ℝ) / prime) ^ 2 := by ring
  · rw [if_neg hCollision]
    have hCard : (primeSelectedIndices prime assignment).card = 1 := by omega
    rw [assignmentPrimeLocalDensity_eq_independent_of_card_eq_one hBound family
      hBounded hAmbient assignment hAssignment hCoprime hPrimeMember hCard,
      sub_self, abs_zero]

theorem assignmentDensityDifference_le_collisionPrimeSum
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hCoprime : AssignmentWCoprime (primorial w) assignment) :
    |assignmentLocalDensity (primorial w) residue family assignment
          (mem_squarefreeDivisorAssignments.mp hAssignment).1 -
        independentAssignmentDensity (primorial w) assignment| ≤
      ∑ prime ∈ collisionPrimeSupport assignment,
        (2 * ((1 : ℝ) / prime) ^ 2) *
          ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
            primeLocalCardinalityBound other assignment := by
  rw [assignmentLocalDensity_eq_primeProduct family assignment hAssignment,
    independentAssignmentDensity_eq_primeProduct hAssignment hCoprime]
  calc
    |(∏ prime ∈ (assignmentLcm assignment).primeFactors,
          assignmentPrimeLocalDensity (primorial w) residue family assignment prime) -
        ∏ prime ∈ (assignmentLcm assignment).primeFactors,
          assignmentPrimeIndependentDensity assignment prime| ≤
        ∑ prime ∈ (assignmentLcm assignment).primeFactors,
          |assignmentPrimeLocalDensity (primorial w) residue family assignment prime -
              assignmentPrimeIndependentDensity assignment prime| *
            ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
              primeLocalCardinalityBound other assignment := by
      apply abs_prod_sub_prod_le_sum_erase
      · intro prime hPrime
        exact assignmentPrimeLocalDensity_nonnegative family assignment
      · intro prime hPrime
        exact assignmentPrimeIndependentDensity_nonnegative assignment
      · intro prime hPrime
        exact assignmentPrimeLocalDensity_le_majorant hBound hResidue family
          hBounded hAmbient assignment hAssignment hPrime
      · intro prime hPrime
        exact assignmentPrimeIndependentDensity_le_majorant assignment hAssignment hPrime
    _ ≤ ∑ prime ∈ (assignmentLcm assignment).primeFactors,
          (if 2 ≤ (primeSelectedIndices prime assignment).card then
              2 * ((1 : ℝ) / prime) ^ 2
            else
              0) *
            ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
              primeLocalCardinalityBound other assignment := by
      apply Finset.sum_le_sum
      intro prime hPrimeMember
      apply mul_le_mul_of_nonneg_right
      · exact assignmentPrimeDensityDifference_le_collision hBound hResidue family
          hBounded hAmbient assignment hAssignment hCoprime hPrimeMember
      · exact Finset.prod_nonneg fun other hOther =>
          primeLocalCardinalityBound_nonnegative assignment
    _ = ∑ prime ∈ collisionPrimeSupport assignment,
          (2 * ((1 : ℝ) / prime) ^ 2) *
            ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
              primeLocalCardinalityBound other assignment := by
      unfold collisionPrimeSupport
      rw [Finset.sum_filter]
      simp only [ite_mul, zero_mul]

end Submission.SieveCollisionDensityBound
