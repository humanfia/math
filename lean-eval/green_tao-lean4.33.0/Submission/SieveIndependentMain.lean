import Submission.SieveSignedPattern

open scoped BigOperators

namespace Submission.SieveIndependentMain

open Finset
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveSignedPattern

def PairSquarefree (pair : ℕ × ℕ) : Prop :=
  Squarefree pair.1 ∧ Squarefree pair.2

def PairWCoprime (wModulus : ℕ) (pair : ℕ × ℕ) : Prop :=
  wModulus.Coprime pair.1 ∧ wModulus.Coprime pair.2

def AssignmentWCoprime {forms : ℕ} (wModulus : ℕ)
    (assignment : Fin forms → ℕ × ℕ) : Prop :=
  ∀ index, PairWCoprime wModulus (assignment index)

noncomputable def squarefreeDivisorPairSupport (level : ℕ) : Finset (ℕ × ℕ) :=
  by
    classical
    exact (divisorPairSupport level).filter PairSquarefree

lemma mem_squarefreeDivisorPairSupport {level : ℕ} {pair : ℕ × ℕ} :
    pair ∈ squarefreeDivisorPairSupport level ↔
      pair ∈ divisorPairSupport level ∧ PairSquarefree pair := by
  simp [squarefreeDivisorPairSupport]

noncomputable def wCoprimeSquarefreeDivisorPairSupport
    (level wModulus : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (squarefreeDivisorPairSupport level).filter (PairWCoprime wModulus)

lemma mem_wCoprimeSquarefreeDivisorPairSupport
    {level wModulus : ℕ} {pair : ℕ × ℕ} :
    pair ∈ wCoprimeSquarefreeDivisorPairSupport level wModulus ↔
      pair ∈ squarefreeDivisorPairSupport level ∧ PairWCoprime wModulus pair := by
  simp [wCoprimeSquarefreeDivisorPairSupport]

theorem squarefreeDivisorAssignments_eq_piFinset (level forms : ℕ) :
    squarefreeDivisorAssignments level forms =
      Fintype.piFinset fun _ : Fin forms => squarefreeDivisorPairSupport level := by
  classical
  ext assignment
  simp only [mem_squarefreeDivisorAssignments, divisorAssignments,
    Fintype.mem_piFinset, mem_squarefreeDivisorPairSupport,
    PairSquarefree, AssignmentSquarefree]
  constructor
  · rintro ⟨hSupport, hSquarefree⟩ index
    exact ⟨hSupport index, hSquarefree index⟩
  · intro hAssignment
    exact ⟨fun index => (hAssignment index).1,
      fun index => (hAssignment index).2⟩

noncomputable def wCoprimeSquarefreeDivisorAssignments
    (level forms wModulus : ℕ) : Finset (Fin forms → ℕ × ℕ) := by
  classical
  exact (squarefreeDivisorAssignments level forms).filter
    (AssignmentWCoprime wModulus)

lemma mem_wCoprimeSquarefreeDivisorAssignments
    {level forms wModulus : ℕ} {assignment : Fin forms → ℕ × ℕ} :
    assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus ↔
      assignment ∈ squarefreeDivisorAssignments level forms ∧
        AssignmentWCoprime wModulus assignment := by
  simp [wCoprimeSquarefreeDivisorAssignments]

theorem wCoprimeSquarefreeDivisorAssignments_eq_piFinset
    (level forms wModulus : ℕ) :
    wCoprimeSquarefreeDivisorAssignments level forms wModulus =
      Fintype.piFinset fun _ : Fin forms =>
        wCoprimeSquarefreeDivisorPairSupport level wModulus := by
  classical
  ext assignment
  simp only [mem_wCoprimeSquarefreeDivisorAssignments,
    mem_squarefreeDivisorAssignments, divisorAssignments,
    Fintype.mem_piFinset, mem_wCoprimeSquarefreeDivisorPairSupport,
    mem_squarefreeDivisorPairSupport, PairSquarefree, AssignmentSquarefree,
    AssignmentWCoprime]
  constructor
  · rintro ⟨⟨hSupport, hSquarefree⟩, hCoprime⟩ index
    exact ⟨⟨hSupport index, hSquarefree index⟩, hCoprime index⟩
  · intro hAssignment
    exact ⟨⟨fun index => (hAssignment index).1.1,
        fun index => (hAssignment index).1.2⟩,
      fun index => (hAssignment index).2⟩

noncomputable def independentPairDensity (wModulus : ℕ) (pair : ℕ × ℕ) : ℝ :=
  by
    classical
    exact if PairWCoprime wModulus pair then
      1 / (pair.1.lcm pair.2 : ℝ)
    else
      0

lemma independentPairDensity_one (pair : ℕ × ℕ) :
    independentPairDensity 1 pair = 1 / (pair.1.lcm pair.2 : ℝ) := by
  simp [independentPairDensity, PairWCoprime]

lemma independentPairDensity_one_one (wModulus : ℕ) :
    independentPairDensity wModulus (1, 1) = 1 := by
  simp [independentPairDensity, PairWCoprime]

lemma independentPairDensity_eq_zero_of_not_coprime
    {wModulus : ℕ} {pair : ℕ × ℕ} (hPair : ¬PairWCoprime wModulus pair) :
    independentPairDensity wModulus pair = 0 := by
  simp [independentPairDensity, hPair]

noncomputable def independentAssignmentDensity
    {forms : ℕ} (wModulus : ℕ) (assignment : Fin forms → ℕ × ℕ) : ℝ :=
  ∏ index, independentPairDensity wModulus (assignment index)

lemma independentAssignmentDensity_eq_zero_of_not_coprime
    {forms wModulus : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : ¬AssignmentWCoprime wModulus assignment) :
    independentAssignmentDensity wModulus assignment = 0 := by
  classical
  obtain ⟨index, hIndex⟩ := not_forall.mp hAssignment
  unfold independentAssignmentDensity
  apply Finset.prod_eq_zero (Finset.mem_univ index)
  exact independentPairDensity_eq_zero_of_not_coprime hIndex

lemma independentAssignmentDensity_eq_one_div_assignmentLcm
    {forms wModulus : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : AssignmentWCoprime wModulus assignment) :
    independentAssignmentDensity wModulus assignment =
      1 / (assignmentLcm assignment : ℝ) := by
  unfold independentAssignmentDensity assignmentLcm
  simp_rw [independentPairDensity, if_pos (hAssignment _)]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const_one]
  push_cast
  rfl

noncomputable def independentSignedMainTerm (level forms wModulus : ℕ) : ℝ :=
  ∑ assignment ∈ squarefreeDivisorAssignments level forms,
    assignmentCoefficient level assignment *
      independentAssignmentDensity wModulus assignment

noncomputable def oneFormSelbergFactor (level wModulus : ℕ) : ℝ :=
  ∑ pair ∈ squarefreeDivisorPairSupport level,
    divisorPairCoefficient level pair * independentPairDensity wModulus pair

theorem oneFormSelbergFactor_eq_wCoprime_sum (level wModulus : ℕ) :
    oneFormSelbergFactor level wModulus =
      ∑ pair ∈ wCoprimeSquarefreeDivisorPairSupport level wModulus,
        divisorPairCoefficient level pair *
          (1 / (pair.1.lcm pair.2 : ℝ)) := by
  classical
  unfold oneFormSelbergFactor wCoprimeSquarefreeDivisorPairSupport
  calc
    (∑ pair ∈ squarefreeDivisorPairSupport level,
        divisorPairCoefficient level pair * independentPairDensity wModulus pair) =
        ∑ pair ∈ (squarefreeDivisorPairSupport level).filter (PairWCoprime wModulus),
          divisorPairCoefficient level pair * independentPairDensity wModulus pair := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro pair hPair hNotPair
      have hNotCoprime : ¬PairWCoprime wModulus pair := by
        intro hCoprime
        exact hNotPair (Finset.mem_filter.mpr ⟨hPair, hCoprime⟩)
      rw [independentPairDensity_eq_zero_of_not_coprime hNotCoprime, mul_zero]
    _ = ∑ pair ∈ (squarefreeDivisorPairSupport level).filter (PairWCoprime wModulus),
        divisorPairCoefficient level pair * (1 / (pair.1.lcm pair.2 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro pair hPair
      rw [Finset.mem_filter] at hPair
      rw [independentPairDensity, if_pos hPair.2]

theorem independentSignedMainTerm_eq_pow (level forms wModulus : ℕ) :
    independentSignedMainTerm level forms wModulus =
      oneFormSelbergFactor level wModulus ^ forms := by
  classical
  rw [independentSignedMainTerm, squarefreeDivisorAssignments_eq_piFinset]
  calc
    (∑ assignment ∈ Fintype.piFinset
        (fun _ : Fin forms => squarefreeDivisorPairSupport level),
        assignmentCoefficient level assignment *
          independentAssignmentDensity wModulus assignment) =
        ∑ assignment ∈ Fintype.piFinset
          (fun _ : Fin forms => squarefreeDivisorPairSupport level),
          ∏ index,
            (divisorPairCoefficient level (assignment index) *
              independentPairDensity wModulus (assignment index)) := by
      apply Finset.sum_congr rfl
      intro assignment hAssignment
      rw [assignmentCoefficient, independentAssignmentDensity,
        Finset.prod_mul_distrib]
    _ = ∏ _index : Fin forms,
        ∑ pair ∈ squarefreeDivisorPairSupport level,
          divisorPairCoefficient level pair * independentPairDensity wModulus pair := by
      exact Finset.sum_prod_piFinset (ι := Fin forms) (R := ℝ)
        (squarefreeDivisorPairSupport level)
        (fun _ pair => divisorPairCoefficient level pair *
          independentPairDensity wModulus pair)
    _ = oneFormSelbergFactor level wModulus ^ forms := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        oneFormSelbergFactor]

@[simp] theorem independentSignedMainTerm_zero (level wModulus : ℕ) :
    independentSignedMainTerm level 0 wModulus = 1 := by
  rw [independentSignedMainTerm_eq_pow]
  simp

noncomputable def signedAssignmentInteractionError
    {arity forms : ℕ} (level wModulus residue : ℕ)
    (family : Fin forms → Submission.LinearForms.AffineForm arity) : ℝ :=
  ∑ assignment ∈ squarefreeDivisorAssignments level forms,
    assignmentCoefficient level assignment *
      (totalAssignmentLocalDensity level wModulus residue family assignment -
        independentAssignmentDensity wModulus assignment)

lemma totalAssignmentLocalDensity_eq_zero_of_not_coprime
    {arity forms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hNotCoprime : ¬AssignmentWCoprime wModulus assignment) :
    totalAssignmentLocalDensity level wModulus residue family assignment = 0 := by
  have hDivisorAssignment := (mem_squarefreeDivisorAssignments.mp hAssignment).1
  rw [totalAssignmentLocalDensity_eq family assignment hDivisorAssignment]
  apply Submission.SieveLocal.assignmentLocalDensity_eq_zero_of_not_coprime
    hResidue family assignment hDivisorAssignment
  obtain ⟨index, hIndex⟩ := not_forall.mp hNotCoprime
  exact ⟨index, not_and_or.mp hIndex⟩

theorem signedAssignmentLocalTerm_eq_wCoprime_sum
    {arity forms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (family : Fin forms → Submission.LinearForms.AffineForm arity) :
    signedAssignmentLocalTerm level wModulus residue family =
      ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
        assignmentCoefficient level assignment *
          totalAssignmentLocalDensity level wModulus residue family assignment := by
  classical
  unfold signedAssignmentLocalTerm wCoprimeSquarefreeDivisorAssignments
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro assignment hAssignment hNotAssignment
  ·
    have hNotCoprime : ¬AssignmentWCoprime wModulus assignment := by
      intro hCoprime
      exact hNotAssignment (Finset.mem_filter.mpr ⟨hAssignment, hCoprime⟩)
    rw [totalAssignmentLocalDensity_eq_zero_of_not_coprime hResidue family assignment
      hAssignment hNotCoprime, mul_zero]

theorem signedAssignmentInteractionError_eq_wCoprime_sum
    {arity forms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (family : Fin forms → Submission.LinearForms.AffineForm arity) :
    signedAssignmentInteractionError level wModulus residue family =
      ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
        assignmentCoefficient level assignment *
          (totalAssignmentLocalDensity level wModulus residue family assignment -
            independentAssignmentDensity wModulus assignment) := by
  classical
  unfold signedAssignmentInteractionError wCoprimeSquarefreeDivisorAssignments
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro assignment hAssignment hNotAssignment
  ·
    have hNotCoprime : ¬AssignmentWCoprime wModulus assignment := by
      intro hCoprime
      exact hNotAssignment (Finset.mem_filter.mpr ⟨hAssignment, hCoprime⟩)
    rw [totalAssignmentLocalDensity_eq_zero_of_not_coprime hResidue family assignment
        hAssignment hNotCoprime,
      independentAssignmentDensity_eq_zero_of_not_coprime hNotCoprime]
    ring

noncomputable def signedAssignmentInteractionAbsoluteBound
    {arity forms : ℕ} (level wModulus residue : ℕ)
    (family : Fin forms → Submission.LinearForms.AffineForm arity) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
    |assignmentCoefficient level assignment| *
      |totalAssignmentLocalDensity level wModulus residue family assignment -
        independentAssignmentDensity wModulus assignment|

theorem abs_signedAssignmentInteractionError_le
    {arity forms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (family : Fin forms → Submission.LinearForms.AffineForm arity) :
    |signedAssignmentInteractionError level wModulus residue family| ≤
      signedAssignmentInteractionAbsoluteBound level wModulus residue family := by
  rw [signedAssignmentInteractionError_eq_wCoprime_sum hResidue family]
  unfold signedAssignmentInteractionAbsoluteBound
  calc
    |∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
        assignmentCoefficient level assignment *
          (totalAssignmentLocalDensity level wModulus residue family assignment -
            independentAssignmentDensity wModulus assignment)| ≤
        ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
          |assignmentCoefficient level assignment *
            (totalAssignmentLocalDensity level wModulus residue family assignment -
              independentAssignmentDensity wModulus assignment)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
        |assignmentCoefficient level assignment| *
          |totalAssignmentLocalDensity level wModulus residue family assignment -
            independentAssignmentDensity wModulus assignment| := by
      apply Finset.sum_congr rfl
      intro assignment hAssignment
      rw [abs_mul]

theorem abs_normalized_signedAssignmentInteractionError_le
    {arity forms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    (hNormalizer : 0 ≤ majorantNormalizer wModulus level) :
    |majorantNormalizer wModulus level ^ forms *
        signedAssignmentInteractionError level wModulus residue family| ≤
      majorantNormalizer wModulus level ^ forms *
        signedAssignmentInteractionAbsoluteBound level wModulus residue family := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hNormalizer forms)]
  exact mul_le_mul_of_nonneg_left
    (abs_signedAssignmentInteractionError_le hResidue family)
    (pow_nonneg hNormalizer forms)

theorem signedAssignmentLocalTerm_eq_independent_add_error
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → Submission.LinearForms.AffineForm arity) :
    signedAssignmentLocalTerm level wModulus residue family =
      independentSignedMainTerm level forms wModulus +
        signedAssignmentInteractionError level wModulus residue family := by
  unfold signedAssignmentLocalTerm independentSignedMainTerm
    signedAssignmentInteractionError
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro assignment hAssignment
  ring

theorem normalized_signedAssignmentLocalTerm_sub_one_le
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    (scalarError interactionError : ℝ)
    (hScalar :
      |majorantNormalizer wModulus level * oneFormSelbergFactor level wModulus - 1| ≤
        scalarError)
    (hInteraction :
      |majorantNormalizer wModulus level ^ forms *
          signedAssignmentInteractionError level wModulus residue family| ≤ interactionError) :
    |majorantNormalizer wModulus level ^ forms *
          signedAssignmentLocalTerm level wModulus residue family - 1| ≤
      scalarError * forms *
          max |majorantNormalizer wModulus level * oneFormSelbergFactor level wModulus| 1 ^
            (forms - 1) +
        interactionError := by
  rw [signedAssignmentLocalTerm_eq_independent_add_error family,
    independentSignedMainTerm_eq_pow]
  have hPower := abs_pow_sub_pow_le
    (majorantNormalizer wModulus level * oneFormSelbergFactor level wModulus) 1 forms
  simp only [abs_one, one_pow] at hPower
  have hScaleNonnegative :
      0 ≤ (forms : ℝ) *
        max |majorantNormalizer wModulus level * oneFormSelbergFactor level wModulus| 1 ^
          (forms - 1) := by
    positivity
  have hPowerError :
      |(majorantNormalizer wModulus level * oneFormSelbergFactor level wModulus) ^ forms -
          1| ≤
        scalarError * forms *
          max |majorantNormalizer wModulus level * oneFormSelbergFactor level wModulus| 1 ^
            (forms - 1) := by
    exact hPower.trans (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hScalar hScaleNonnegative)
  calc
    |majorantNormalizer wModulus level ^ forms *
          (oneFormSelbergFactor level wModulus ^ forms +
            signedAssignmentInteractionError level wModulus residue family) - 1| =
        |((majorantNormalizer wModulus level * oneFormSelbergFactor level wModulus) ^
              forms - 1) +
          majorantNormalizer wModulus level ^ forms *
            signedAssignmentInteractionError level wModulus residue family| := by
      rw [mul_add, mul_pow]
      ring_nf
    _ ≤ |(majorantNormalizer wModulus level * oneFormSelbergFactor level wModulus) ^
            forms - 1| +
          |majorantNormalizer wModulus level ^ forms *
            signedAssignmentInteractionError level wModulus residue family| :=
      abs_add_le _ _
    _ ≤ scalarError * forms *
          max |majorantNormalizer wModulus level * oneFormSelbergFactor level wModulus| 1 ^
            (forms - 1) +
        interactionError := add_le_add hPowerError hInteraction

end Submission.SieveIndependentMain
