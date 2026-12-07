import Submission.SieveEffective
import Submission.SieveCanonical

open scoped BigOperators

namespace Submission.SieveQuotientAverage

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCanonical
open Submission.SieveDensityCRT
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveLattice
open Submission.SieveLocal
open Submission.SievePrimewise

lemma residueClassCount_eq_div
    {count modulus residue : ℕ} (hModulus : 0 < modulus)
    (hDvd : modulus ∣ count) :
    residueClassCount count modulus residue = count / modulus := by
  rw [residueClassCount, Nat.count_modEq_card count hModulus residue]
  simp [Nat.mod_eq_zero_of_dvd hDvd]

lemma wTrickDivisibilityCount_one_eq_div
    {count modulus residue : ℕ} (hModulus : 0 < modulus)
    (hDvd : modulus ∣ count) :
    wTrickDivisibilityCount count 1 residue modulus = count / modulus := by
  rw [wTrickDivisibilityCount_eq_residueClassCount count 1 residue modulus
    hModulus (Nat.coprime_one_left modulus)]
  exact residueClassCount_eq_div hModulus hDvd

lemma zmodAverage_canonicalReduction_indicator_eq
    {ambient localModulus : ℕ} (hAmbient : 0 < ambient)
    (hLocal : 0 < localModulus) (hDvd : localModulus ∣ ambient)
    (residue : ZMod localModulus) :
    zmodAverage hAmbient (fun value =>
        if (value.val : ZMod localModulus) = residue then 1 else 0) =
      1 / localModulus := by
  letI : NeZero localModulus := ⟨hLocal.ne'⟩
  have hResidue : residue.val < localModulus := ZMod.val_lt residue
  have hFunction :
      (fun value : ZMod ambient =>
        if (value.val : ZMod localModulus) = residue then 1 else 0) =
      fun value => divisibilityIndicator localModulus
        (value.val + (localModulus - residue.val)) := by
    funext value
    rw [divisibilityIndicator_add_complement hLocal residue.val value.val hResidue,
      residue.natCast_zmod_val]
  rw [hFunction, zmodAverage_val_eq_natIntervalAverage hAmbient
      (fun value => divisibilityIndicator localModulus
        (value + (localModulus - residue.val)))]
  have hOne :
      (fun value => divisibilityIndicator localModulus
        (value + (localModulus - residue.val))) =
      fun value => divisibilityIndicator localModulus
        (1 * value + (localModulus - residue.val)) := by
    funext value
    rw [one_mul]
  rw [hOne,
    natIntervalAverage_divisibilityIndicator_eq,
    wTrickDivisibilityCount_one_eq_div hLocal hDvd]
  have hAmbientReal : (0 : ℝ) < ambient := by positivity
  have hLocalReal : (0 : ℝ) < localModulus := by positivity
  have hCancel : ambient / localModulus * localModulus = ambient :=
    Nat.div_mul_cancel hDvd
  field_simp
  exact_mod_cast hCancel

lemma zmodAverage_castHom
    {small large : ℕ} (hSmall : 0 < small) (hLarge : 0 < large)
    (hDvd : small ∣ large) (function : ZMod small → ℝ) :
    zmodAverage hLarge
        (fun value => function (ZMod.castHom hDvd (ZMod small) value)) =
      zmodAverage hSmall function := by
  letI : NeZero small := ⟨hSmall.ne'⟩
  letI : NeZero large := ⟨hLarge.ne'⟩
  have hCastFunction :
      (fun value : ZMod large =>
        function (ZMod.castHom hDvd (ZMod small) value)) =
      fun value => function (value.val : ZMod small) := by
    funext value
    rw [castHom_eq_natCast_val hLarge hDvd]
  rw [hCastFunction, zmodAverage_comp_fintype_eq_sum_indicators hLarge
    (fun value : ZMod large => (value.val : ZMod small)) function]
  have hSmallExpansion : zmodAverage hSmall function =
      ∑ targetValue, function targetValue *
        zmodAverage hSmall (fun value =>
          if value = targetValue then 1 else 0) := by
    change zmodAverage hSmall (fun value => function (id value)) =
      ∑ targetValue, function targetValue *
        zmodAverage hSmall (fun value =>
          if id value = targetValue then 1 else 0)
    exact zmodAverage_comp_fintype_eq_sum_indicators hSmall id function
  rw [hSmallExpansion]
  apply Finset.sum_congr rfl
  intro targetValue hTarget
  rw [zmodAverage_canonicalReduction_indicator_eq hLarge hSmall hDvd,
    zmodAverage_singleton_indicator hSmall]

lemma configurationAverage_castHom
    {arity small large : ℕ} (hSmall : 0 < small) (hLarge : 0 < large)
    (hDvd : small ∣ large)
    (function : (Fin arity → ZMod small) → ℝ) :
    configurationAverage hLarge
        (fun point => function
          (fun index => ZMod.castHom hDvd (ZMod small) (point index))) =
      configurationAverage hSmall function := by
  induction arity with
  | zero =>
      let emptyPoint : Fin 0 → ZMod small := fun index => Fin.elim0 index
      have hLargeFunction :
          (fun point : Fin 0 → ZMod large =>
            function (fun index => ZMod.castHom hDvd (ZMod small) (point index))) =
          fun _ => function emptyPoint := by
        funext point
        congr 1
        funext index
        exact Fin.elim0 index
      have hSmallFunction : function = fun _ => function emptyPoint := by
        funext point
        congr 1
        funext index
        exact Fin.elim0 index
      rw [hLargeFunction, configurationAverage_const, hSmallFunction,
        configurationAverage_const]
  | succ arity induction =>
      rw [configurationAverage_succ_fubini, configurationAverage_succ_fubini]
      have hFiber (first : ZMod large) :
          configurationAverage hLarge
              (fun remaining => function
                (Fin.cons (ZMod.castHom hDvd (ZMod small) first)
                  (fun index => ZMod.castHom hDvd (ZMod small) (remaining index)))) =
            configurationAverage hSmall
              (fun remaining => function
                (Fin.cons (ZMod.castHom hDvd (ZMod small) first) remaining)) := by
        exact induction
          (function := fun remaining => function
            (Fin.cons (ZMod.castHom hDvd (ZMod small) first) remaining))
      have hFiberActual (first : ZMod large) :
          configurationAverage hLarge
              (fun remaining : Fin arity → ZMod large => function
                (fun index : Fin (arity + 1) => ZMod.castHom hDvd (ZMod small)
                  ((Fin.cons first remaining : Fin (arity + 1) → ZMod large) index))) =
            configurationAverage hSmall
              (fun remaining => function
                (Fin.cons (ZMod.castHom hDvd (ZMod small) first) remaining)) := by
        calc
          configurationAverage hLarge
              (fun remaining : Fin arity → ZMod large => function
                (fun index : Fin (arity + 1) => ZMod.castHom hDvd (ZMod small)
                  ((Fin.cons first remaining : Fin (arity + 1) → ZMod large) index))) =
              configurationAverage hLarge
                (fun remaining : Fin arity → ZMod large => function
                  (Fin.cons (ZMod.castHom hDvd (ZMod small) first)
                    (fun index => ZMod.castHom hDvd (ZMod small)
                      (remaining index)))) := by
            congr 1
            funext remaining
            congr 1
            funext index
            refine Fin.cases ?_ (fun oldIndex => ?_) index <;> rfl
          _ = configurationAverage hSmall
              (fun remaining => function
                (Fin.cons (ZMod.castHom hDvd (ZMod small) first) remaining)) :=
            hFiber first
      rw [show (fun first : ZMod large =>
          configurationAverage hLarge
            (fun remaining : Fin arity → ZMod large => function
              (fun index : Fin (arity + 1) => ZMod.castHom hDvd (ZMod small)
                ((Fin.cons first remaining : Fin (arity + 1) → ZMod large) index)))) =
        (fun first : ZMod large =>
          configurationAverage hSmall
            (fun remaining => function
              (Fin.cons (ZMod.castHom hDvd (ZMod small) first) remaining))) by
          funext first
          exact hFiberActual first]
      exact zmodAverage_castHom hSmall hLarge hDvd
        (fun first => configurationAverage hSmall
          (fun remaining => function (Fin.cons first remaining)))

lemma sieveConfigurationDensity_quotient
    {arity forms small large wModulus residue : ℕ}
    (hSmall : 0 < small) (hLarge : 0 < large) (hDvd : small ∣ large)
    (assignment : Fin forms → ℕ × ℕ)
    (hFirst : ∀ index, (assignment index).1 ∣ small)
    (hSecond : ∀ index, (assignment index).2 ∣ small)
    (family : Fin forms → AffineForm arity) :
    sieveConfigurationDensity hLarge wModulus residue family assignment =
      sieveConfigurationDensity hSmall wModulus residue family assignment := by
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  have hPointwise :
      (fun point : Fin arity → ZMod large =>
        assignmentIndicator assignment
          (wTrickedFormValue wModulus residue family point)) =
      fun point =>
        assignmentIndicator assignment
          (wTrickedFormValue wModulus residue family
            (fun index => ZMod.castHom hDvd (ZMod small) (point index))) := by
    funext point
    exact assignmentIndicator_wTrick_quotient hSmall hLarge assignment
      hFirst hSecond hDvd family point
  rw [hPointwise]
  exact configurationAverage_castHom hSmall hLarge hDvd
    (fun point => assignmentIndicator assignment
      (wTrickedFormValue wModulus residue family point))

theorem squarefree_primeLocalDensity_eq_primeDensity
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (prime : (assignmentLcm assignment).primeFactors) :
    sieveConfigurationDensity
        (pow_pos (Nat.prime_of_mem_primeFactors prime.property).pos
          ((assignmentLcm assignment).factorization prime))
        wModulus residue family (primePowerAssignment prime assignment) =
      sieveConfigurationDensity (Nat.prime_of_mem_primeFactors prime.property).pos
        wModulus residue family (primePowerAssignment prime assignment) := by
  let hPrime : (prime : ℕ).Prime :=
    Nat.prime_of_mem_primeFactors prime.property
  have hExponent : 1 ≤ (assignmentLcm assignment).factorization prime :=
    (hPrime.dvd_iff_one_le_factorization
      (Nat.ne_of_gt (assignmentLcm_pos
        (mem_squarefreeDivisorAssignments.1 hAssignment).1))).1
      (Nat.dvd_of_mem_primeFactors prime.property)
  have hDvd : (prime : ℕ) ∣
      primePowerPart prime (assignmentLcm assignment) := by
    unfold primePowerPart
    simpa only [pow_one] using Nat.pow_dvd_pow prime hExponent
  exact sieveConfigurationDensity_quotient hPrime.pos
    (pow_pos hPrime.pos _) hDvd (primePowerAssignment prime assignment)
    (primePowerAssignment_fst_dvd_prime hPrime assignment hAssignment)
    (primePowerAssignment_snd_dvd_prime hPrime assignment hAssignment) family

end Submission.SieveQuotientAverage
