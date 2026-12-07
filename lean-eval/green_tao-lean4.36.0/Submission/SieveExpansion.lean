import Submission.SieveMajorant

open scoped BigOperators ArithmeticFunction.Moebius

namespace Submission.SieveExpansion

open Finset
open Submission.FiniteAverage
open Submission.SieveMajorant

def divisorSupport (level : ℕ) : Finset ℕ :=
  Icc 1 level

def divisorPairSupport (level : ℕ) : Finset (ℕ × ℕ) :=
  divisorSupport level ×ˢ divisorSupport level

def divisorAssignments (level forms : ℕ) : Finset (Fin forms → ℕ × ℕ) :=
  Fintype.piFinset fun _ => divisorPairSupport level

noncomputable def sieveCoefficient (level divisor : ℕ) : ℝ :=
  (ArithmeticFunction.moebius divisor : ℝ) *
    Real.log ((level : ℝ) / divisor)

def divisibilityIndicator (divisor value : ℕ) : ℝ :=
  if divisor ∣ value then 1 else 0

noncomputable def divisorPairCoefficient (level : ℕ) (pair : ℕ × ℕ) : ℝ :=
  sieveCoefficient level pair.1 * sieveCoefficient level pair.2

def divisorPairIndicator (pair : ℕ × ℕ) (value : ℕ) : ℝ :=
  divisibilityIndicator pair.1 value * divisibilityIndicator pair.2 value

lemma mem_divisorSupport {level divisor : ℕ} :
    divisor ∈ divisorSupport level ↔ 1 ≤ divisor ∧ divisor ≤ level := by
  simp [divisorSupport]

lemma divisorSupport_filter_eq {level value : ℕ} (hValue : 0 < value) :
    (divisorSupport level).filter (fun divisor => divisor ∣ value) =
      value.divisors.filter (fun divisor => divisor ≤ level) := by
  ext divisor
  simp only [mem_filter, mem_divisorSupport, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, hLevel⟩, hDivisor⟩
    exact ⟨⟨hDivisor, hValue.ne'⟩, hLevel⟩
  · rintro ⟨⟨hDivisor, _⟩, hLevel⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hDivisor hValue, hLevel⟩, hDivisor⟩

lemma truncatedDivisorSum_eq_indicatorSum {level value : ℕ} (hValue : 0 < value) :
    truncatedDivisorSum level value =
      ∑ divisor ∈ divisorSupport level,
        sieveCoefficient level divisor * divisibilityIndicator divisor value := by
  unfold truncatedDivisorSum
  rw [← divisorSupport_filter_eq hValue, sum_filter]
  apply sum_congr rfl
  intro divisor hDivisor
  by_cases hDvd : divisor ∣ value
  · simp [hDvd, sieveCoefficient, divisibilityIndicator]
  · simp [hDvd, divisibilityIndicator]

lemma truncatedDivisorSum_sq_eq_pairSum {level value : ℕ} (hValue : 0 < value) :
    truncatedDivisorSum level value ^ 2 =
      ∑ pair ∈ divisorPairSupport level,
        divisorPairCoefficient level pair * divisorPairIndicator pair value := by
  rw [sq, truncatedDivisorSum_eq_indicatorSum hValue,
    Finset.sum_mul_sum, divisorPairSupport, Finset.sum_product]
  apply sum_congr rfl
  intro pair hPair
  simp only [divisorPairCoefficient, divisorPairIndicator]
  ring_nf

noncomputable def assignmentCoefficient {forms : ℕ} (level : ℕ)
    (assignment : Fin forms → ℕ × ℕ) : ℝ :=
  ∏ index, divisorPairCoefficient level (assignment index)

def assignmentIndicator {forms : ℕ} (assignment : Fin forms → ℕ × ℕ)
    (values : Fin forms → ℕ) : ℝ :=
  ∏ index, divisorPairIndicator (assignment index) (values index)

lemma divisibilityIndicator_nonnegative (divisor value : ℕ) :
    0 ≤ divisibilityIndicator divisor value := by
  unfold divisibilityIndicator
  split <;> norm_num

lemma divisibilityIndicator_le_one (divisor value : ℕ) :
    divisibilityIndicator divisor value ≤ 1 := by
  unfold divisibilityIndicator
  split <;> norm_num

lemma divisorPairIndicator_nonnegative (pair : ℕ × ℕ) (value : ℕ) :
    0 ≤ divisorPairIndicator pair value := by
  exact mul_nonneg (divisibilityIndicator_nonnegative _ _)
    (divisibilityIndicator_nonnegative _ _)

lemma divisorPairIndicator_le_one (pair : ℕ × ℕ) (value : ℕ) :
    divisorPairIndicator pair value ≤ 1 := by
  exact mul_le_one₀ (divisibilityIndicator_le_one _ _)
    (divisibilityIndicator_nonnegative _ _) (divisibilityIndicator_le_one _ _)

lemma divisorPairIndicator_eq_lcmIndicator (pair : ℕ × ℕ) (value : ℕ) :
    divisorPairIndicator pair value =
      divisibilityIndicator (pair.1.lcm pair.2) value := by
  by_cases hFirst : pair.1 ∣ value
  · by_cases hSecond : pair.2 ∣ value
    · simp [divisorPairIndicator, divisibilityIndicator, hFirst, hSecond,
        Nat.lcm_dvd hFirst hSecond]
    · have hLcm : ¬pair.1.lcm pair.2 ∣ value := by
        intro hDivisor
        exact hSecond ((Nat.dvd_lcm_right pair.1 pair.2).trans hDivisor)
      simp [divisorPairIndicator, divisibilityIndicator, hFirst, hSecond, hLcm]
  · have hLcm : ¬pair.1.lcm pair.2 ∣ value := by
      intro hDivisor
      exact hFirst ((Nat.dvd_lcm_left pair.1 pair.2).trans hDivisor)
    simp [divisorPairIndicator, divisibilityIndicator, hFirst, hLcm]

lemma assignmentIndicator_nonnegative {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (values : Fin forms → ℕ) :
    0 ≤ assignmentIndicator assignment values := by
  apply Finset.prod_nonneg
  intro index hIndex
  exact divisorPairIndicator_nonnegative _ _

lemma assignmentIndicator_le_one {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (values : Fin forms → ℕ) :
    assignmentIndicator assignment values ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro index hIndex
    exact divisorPairIndicator_nonnegative _ _
  · intro index hIndex
    exact divisorPairIndicator_le_one _ _

lemma product_truncatedDivisorSum_sq_eq_assignmentSum
    {forms level : ℕ} {values : Fin forms → ℕ}
    (hValues : ∀ index, 0 < values index) :
    (∏ index, truncatedDivisorSum level (values index) ^ 2) =
      ∑ assignment ∈ divisorAssignments level forms,
        assignmentCoefficient level assignment * assignmentIndicator assignment values := by
  simp_rw [truncatedDivisorSum_sq_eq_pairSum (hValues _)]
  rw [Finset.prod_univ_sum]
  rw [divisorAssignments]
  apply sum_congr rfl
  intro assignment hAssignment
  rw [assignmentCoefficient, assignmentIndicator, Finset.prod_mul_distrib]

lemma configurationAverage_finset_sum {arity modulus : ℕ} (hModulus : 0 < modulus)
    {ι : Type*} [DecidableEq ι] (support : Finset ι)
    (function : ι → (Fin arity → ZMod modulus) → ℝ) :
    configurationAverage hModulus (fun point => ∑ index ∈ support, function index point) =
      ∑ index ∈ support, configurationAverage hModulus (function index) := by
  induction support using Finset.induction_on with
  | empty => simp
  | @insert index support hIndex ih =>
      simp only [sum_insert hIndex]
      rw [configurationAverage_add, ih]

noncomputable def simultaneousDivisibilityDensity
    {arity forms modulus : ℕ} (hModulus : 0 < modulus)
    (assignment : Fin forms → ℕ × ℕ)
    (values : (Fin arity → ZMod modulus) → Fin forms → ℕ) : ℝ :=
  configurationAverage hModulus fun point =>
    assignmentIndicator assignment (values point)

lemma simultaneousDivisibilityDensity_nonnegative
    {arity forms modulus : ℕ} (hModulus : 0 < modulus)
    (assignment : Fin forms → ℕ × ℕ)
    (values : (Fin arity → ZMod modulus) → Fin forms → ℕ) :
    0 ≤ simultaneousDivisibilityDensity hModulus assignment values := by
  apply configurationAverage_nonneg
  intro point
  exact assignmentIndicator_nonnegative _ _

lemma simultaneousDivisibilityDensity_le_one
    {arity forms modulus : ℕ} (hModulus : 0 < modulus)
    (assignment : Fin forms → ℕ × ℕ)
    (values : (Fin arity → ZMod modulus) → Fin forms → ℕ) :
    simultaneousDivisibilityDensity hModulus assignment values ≤ 1 := by
  calc
    simultaneousDivisibilityDensity hModulus assignment values ≤
        configurationAverage hModulus (fun _ : Fin arity → ZMod modulus => 1) := by
      apply configurationAverage_mono
      intro point
      exact assignmentIndicator_le_one _ _
    _ = 1 := configurationAverage_const hModulus 1

noncomputable def majorantNormalizer (modulus level : ℕ) : ℝ :=
  ((Nat.totient modulus : ℝ) / modulus) / Real.log level

lemma product_envelopingMajorantValue_eq_assignmentSum
    {forms modulus level : ℕ} {values : Fin forms → ℕ}
    (hValues : ∀ index, 0 < values index) :
    (∏ index, envelopingMajorantValue modulus level (values index)) =
      majorantNormalizer modulus level ^ forms *
        ∑ assignment ∈ divisorAssignments level forms,
          assignmentCoefficient level assignment * assignmentIndicator assignment values := by
  simp only [envelopingMajorantValue, majorantNormalizer]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, card_univ, Fintype.card_fin]
  rw [product_truncatedDivisorSum_sq_eq_assignmentSum hValues]

noncomputable def wTrickedFormValue {arity forms ambient : ℕ}
    (modulus residue : ℕ) (family : Fin forms → Submission.LinearForms.AffineForm arity)
    (point : Fin arity → ZMod ambient) (index : Fin forms) : ℕ :=
  modulus * ((family index).evalMod point).val + residue

noncomputable def sieveConfigurationDensity
    {arity forms ambient : ℕ} (hAmbient : 0 < ambient)
    (modulus residue : ℕ) (family : Fin forms → Submission.LinearForms.AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) : ℝ :=
  simultaneousDivisibilityDensity hAmbient assignment
    (wTrickedFormValue modulus residue family)

theorem envelopingMajorant_configurationAverage_eq_assignmentSum
    {arity forms ambient modulus residue level : ℕ} (hAmbient : 0 < ambient)
    (hResidue : 0 < residue)
    (family : Fin forms → Submission.LinearForms.AffineForm arity) :
    configurationAverage (arity := arity) hAmbient
      (fun point : Fin arity → ZMod ambient =>
      ∏ index, envelopingMajorant modulus residue level ((family index).evalMod point)) =
      majorantNormalizer modulus level ^ forms *
        ∑ assignment ∈ divisorAssignments level forms,
          assignmentCoefficient level assignment *
            sieveConfigurationDensity hAmbient modulus residue family assignment := by
  have hPointwise : ∀ point : Fin arity → ZMod ambient,
      (∏ index,
        envelopingMajorant modulus residue level ((family index).evalMod point)) =
        majorantNormalizer modulus level ^ forms *
          ∑ assignment ∈ divisorAssignments level forms,
            assignmentCoefficient level assignment *
              assignmentIndicator assignment
                (wTrickedFormValue modulus residue family point) := by
    intro point
    simpa only [envelopingMajorant, wTrickedFormValue] using
      product_envelopingMajorantValue_eq_assignmentSum
        (values := wTrickedFormValue modulus residue family point) (by
          intro index
          exact Nat.add_pos_right _ hResidue)
  simp_rw [hPointwise]
  rw [configurationAverage_smul,
    configurationAverage_finset_sum hAmbient (divisorAssignments level forms)]
  apply congrArg (fun value => majorantNormalizer modulus level ^ forms * value)
  apply sum_congr rfl
  intro assignment hAssignment
  rw [configurationAverage_smul]
  rfl

lemma divisorPair_bounds {level : ℕ} {pair : ℕ × ℕ}
    (hPair : pair ∈ divisorPairSupport level) :
    1 ≤ pair.1 ∧ pair.1 ≤ level ∧ 1 ≤ pair.2 ∧ pair.2 ≤ level := by
  rcases mem_product.mp hPair with ⟨hFirst, hSecond⟩
  exact ⟨(mem_divisorSupport.mp hFirst).1, (mem_divisorSupport.mp hFirst).2,
    (mem_divisorSupport.mp hSecond).1, (mem_divisorSupport.mp hSecond).2⟩

lemma assignment_bounds {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ divisorAssignments level forms) (index : Fin forms) :
    1 ≤ (assignment index).1 ∧ (assignment index).1 ≤ level ∧
      1 ≤ (assignment index).2 ∧ (assignment index).2 ≤ level := by
  apply divisorPair_bounds
  exact Fintype.mem_piFinset.mp hAssignment index

def assignmentLcm {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) : ℕ :=
  ∏ index, (assignment index).1.lcm (assignment index).2

lemma pair_lcm_le_level_sq {level : ℕ} {pair : ℕ × ℕ}
    (hPair : pair ∈ divisorPairSupport level) :
    pair.1.lcm pair.2 ≤ level ^ 2 := by
  obtain ⟨hFirstOne, hFirstLevel, hSecondOne, hSecondLevel⟩ := divisorPair_bounds hPair
  calc
    pair.1.lcm pair.2 ≤ pair.1 * pair.2 :=
      Nat.le_of_dvd (Nat.mul_pos hFirstOne hSecondOne) (Nat.lcm_dvd_mul pair.1 pair.2)
    _ ≤ level * level := Nat.mul_le_mul hFirstLevel hSecondLevel
    _ = level ^ 2 := by simp [pow_two]

lemma assignmentLcm_le_level_pow {level forms : ℕ}
    {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    assignmentLcm assignment ≤ level ^ (2 * forms) := by
  unfold assignmentLcm
  calc
    (∏ index, (assignment index).1.lcm (assignment index).2) ≤
        ∏ _index : Fin forms, level ^ 2 := by
      apply Finset.prod_le_prod₀
      · intro index hIndex
        exact Nat.zero_le _
      intro index hIndex
      exact pair_lcm_le_level_sq (Fintype.mem_piFinset.mp hAssignment index)
    _ = (level ^ 2) ^ forms := by simp
    _ = level ^ (2 * forms) := by rw [pow_mul]

end Submission.SieveExpansion
