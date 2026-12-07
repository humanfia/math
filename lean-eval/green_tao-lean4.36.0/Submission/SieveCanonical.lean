import Submission.SieveLocal

open scoped BigOperators

namespace Submission.SieveCanonical

open Finset
open Submission.FiniteAverage
open Submission.SieveExpansion
open Submission.SieveLattice
open Submission.Transference

lemma divisibilityIndicator_add_complement
    {modulus : ℕ} (_hModulus : 0 < modulus) (residue value : ℕ)
    (hResidue : residue < modulus) :
    divisibilityIndicator modulus (value + (modulus - residue)) =
      if (value : ZMod modulus) = residue then 1 else 0 := by
  letI : NeZero modulus := ⟨_hModulus.ne'⟩
  unfold divisibilityIndicator
  congr 1
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [Nat.cast_sub (Nat.le_of_lt hResidue), ZMod.natCast_self, zero_sub]
  apply propext
  simpa only [sub_eq_add_neg] using
    (sub_eq_zero : ((value : ZMod modulus) - residue = 0) ↔ _)

lemma zmodAverage_canonicalReduction_indicator_error
    {ambient localModulus : ℕ} (hAmbient : 0 < ambient)
    (hLocal : 0 < localModulus) (residue : ZMod localModulus) :
    |zmodAverage hAmbient (fun value =>
          if (value.val : ZMod localModulus) = residue then 1 else 0) -
        1 / localModulus| ≤ 1 / ambient := by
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
  rw [hFunction]
  simpa only [one_mul] using zmodAverage_divisibilityIndicator_error
    hAmbient hLocal (Nat.coprime_one_left localModulus)

lemma zmodAverage_comp_fintype_eq_sum_indicators
    {ambient : ℕ} {target : Type*} [Fintype target] [DecidableEq target]
    (hAmbient : 0 < ambient) (map : ZMod ambient → target)
    (function : target → ℝ) :
    zmodAverage hAmbient (fun value => function (map value)) =
      ∑ targetValue, function targetValue *
        zmodAverage hAmbient (fun value =>
          if map value = targetValue then 1 else 0) := by
  calc
    zmodAverage hAmbient (fun value => function (map value)) =
        zmodAverage hAmbient (fun value =>
          ∑ targetValue ∈ Finset.univ,
            function targetValue *
              if map value = targetValue then 1 else 0) := by
      congr 1
      funext value
      simp
    _ = ∑ targetValue ∈ Finset.univ,
        zmodAverage hAmbient (fun value =>
          function targetValue *
            if map value = targetValue then 1 else 0) :=
      zmodAverage_finset_sum hAmbient Finset.univ _
    _ = ∑ targetValue, function targetValue *
        zmodAverage hAmbient (fun value =>
          if map value = targetValue then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro targetValue hTarget
      exact zmodAverage_smul hAmbient (function targetValue) _

lemma zmodAverage_singleton_indicator
    {modulus : ℕ} (hModulus : 0 < modulus) (residue : ZMod modulus) :
    zmodAverage hModulus (fun value => if value = residue then 1 else 0) =
      1 / modulus := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  unfold zmodAverage typeAverage
  simp [ZMod.card, div_eq_mul_inv]

lemma zmodAverage_canonicalReduction_error
    {ambient localModulus : ℕ} (hAmbient : 0 < ambient)
    (hLocal : 0 < localModulus) (function : ZMod localModulus → ℝ)
    (hFunction : ∀ value, |function value| ≤ 1) :
    |zmodAverage hAmbient (fun value =>
          function (value.val : ZMod localModulus)) -
        zmodAverage hLocal function| ≤ (localModulus : ℝ) / ambient := by
  letI : NeZero localModulus := ⟨hLocal.ne'⟩
  rw [zmodAverage_comp_fintype_eq_sum_indicators hAmbient
    (fun value : ZMod ambient => (value.val : ZMod localModulus)) function]
  have hLocalExpansion : zmodAverage hLocal function =
      ∑ targetValue, function targetValue *
        zmodAverage hLocal (fun value =>
          if value = targetValue then 1 else 0) := by
    change zmodAverage hLocal (fun value => function (id value)) =
      ∑ targetValue, function targetValue *
        zmodAverage hLocal (fun value =>
          if id value = targetValue then 1 else 0)
    exact zmodAverage_comp_fintype_eq_sum_indicators hLocal id function
  rw [hLocalExpansion]
  simp_rw [zmodAverage_singleton_indicator hLocal]
  rw [← Finset.sum_sub_distrib]
  have hRewrite :
      (∑ residue : ZMod localModulus,
          (function residue *
              zmodAverage hAmbient (fun value =>
                if (value.val : ZMod localModulus) = residue then 1 else 0) -
            function residue * (1 / localModulus))) =
        ∑ residue : ZMod localModulus,
          function residue *
            (zmodAverage hAmbient (fun value =>
                if (value.val : ZMod localModulus) = residue then 1 else 0) -
              1 / localModulus) := by
    apply Finset.sum_congr rfl
    intro residue hResidue
    ring
  rw [hRewrite]
  calc
    |∑ residue : ZMod localModulus,
        function residue *
          (zmodAverage hAmbient (fun value =>
              if (value.val : ZMod localModulus) = residue then 1 else 0) -
            1 / localModulus)| ≤ ∑ residue : ZMod localModulus,
        |function residue *
          (zmodAverage hAmbient (fun value =>
              if (value.val : ZMod localModulus) = residue then 1 else 0) -
            1 / localModulus)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _residue : ZMod localModulus, 1 / (ambient : ℝ) := by
      apply Finset.sum_le_sum
      intro residue hResidue
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hFunction residue)).trans
        (zmodAverage_canonicalReduction_indicator_error hAmbient hLocal residue)
    _ = (localModulus : ℝ) / ambient := by
      simp [ZMod.card, div_eq_mul_inv]

lemma configurationAverage_abs_le_one
    {arity modulus : ℕ} (hModulus : 0 < modulus)
    (function : (Fin arity → ZMod modulus) → ℝ)
    (hFunctionNonnegative : ∀ point, 0 ≤ function point)
    (hFunctionLeOne : ∀ point, function point ≤ 1) :
    |configurationAverage hModulus function| ≤ 1 := by
  rw [abs_of_nonneg (configurationAverage_nonneg hModulus hFunctionNonnegative)]
  calc
    configurationAverage hModulus function ≤
        configurationAverage hModulus (fun _ => 1) :=
      configurationAverage_mono hModulus hFunctionLeOne
    _ = 1 := configurationAverage_const hModulus 1

lemma configurationAverage_canonicalReduction_error
    {arity ambient localModulus : ℕ} (hAmbient : 0 < ambient)
    (hLocal : 0 < localModulus)
    (function : (Fin arity → ZMod localModulus) → ℝ)
    (hFunctionNonnegative : ∀ point, 0 ≤ function point)
    (hFunctionLeOne : ∀ point, function point ≤ 1) :
    |configurationAverage hAmbient (fun point =>
          function (fun index => (point index).val : Fin arity → ZMod localModulus)) -
        configurationAverage hLocal function| ≤
      arity * localModulus / ambient := by
  induction arity with
  | zero =>
      let emptyPoint : Fin 0 → ZMod localModulus := fun index => Fin.elim0 index
      have hAmbientFunction :
          (fun point : Fin 0 → ZMod ambient =>
            function (fun index => (point index).val : Fin 0 → ZMod localModulus)) =
            fun _ => function emptyPoint := by
        funext point
        congr 1
        funext index
        exact Fin.elim0 index
      have hLocalFunction : function = fun _ => function emptyPoint := by
        funext point
        congr 1
        funext index
        exact Fin.elim0 index
      rw [hAmbientFunction, configurationAverage_const, hLocalFunction,
        configurationAverage_const]
      norm_num
  | succ arity induction =>
      let ambientFiber (first : ZMod ambient) : ℝ :=
        configurationAverage hAmbient fun remaining =>
          function (Fin.cons (first.val : ZMod localModulus)
            (fun index => (remaining index).val : Fin arity → ZMod localModulus))
      let localFiber (first : ZMod localModulus) : ℝ :=
        configurationAverage hLocal fun remaining => function (Fin.cons first remaining)
      have hAmbientFubini :
          configurationAverage hAmbient (fun point =>
              function (fun index =>
                (point index).val : Fin (arity + 1) → ZMod localModulus)) =
            zmodAverage hAmbient ambientFiber := by
        rw [configurationAverage_succ_fubini]
        congr 1
        funext first
        unfold ambientFiber
        congr 1
        funext remaining
        congr 1
        funext index
        refine Fin.cases ?_ (fun oldIndex => ?_) index <;> rfl
      have hLocalFubini :
          configurationAverage hLocal function = zmodAverage hLocal localFiber := by
        exact configurationAverage_succ_fubini hLocal function
      have hFiber (first : ZMod ambient) :
          |ambientFiber first -
              localFiber (first.val : ZMod localModulus)| ≤
            arity * localModulus / ambient := by
        unfold ambientFiber localFiber
        exact induction
          (function := fun remaining =>
            function (Fin.cons (first.val : ZMod localModulus) remaining))
          (fun remaining => hFunctionNonnegative _)
          (fun remaining => hFunctionLeOne _)
      have hLocalFiberBound (first : ZMod localModulus) :
          |localFiber first| ≤ 1 := by
        unfold localFiber
        exact configurationAverage_abs_le_one hLocal
          (fun remaining => function (Fin.cons first remaining))
          (fun remaining => hFunctionNonnegative _)
          (fun remaining => hFunctionLeOne _)
      have hFirstError :
          |zmodAverage hAmbient ambientFiber -
              zmodAverage hAmbient (fun first =>
                localFiber (first.val : ZMod localModulus))| ≤
            arity * localModulus / ambient := by
        rw [← zmodAverage_sub]
        calc
          |zmodAverage hAmbient (fun first =>
              ambientFiber first - localFiber (first.val : ZMod localModulus))| ≤
              zmodAverage hAmbient (fun first =>
                |ambientFiber first -
                  localFiber (first.val : ZMod localModulus)|) :=
            abs_zmodAverage_le_average_abs hAmbient _
          _ ≤ zmodAverage hAmbient (fun _ =>
                arity * localModulus / ambient) :=
            zmodAverage_mono hAmbient hFiber
          _ = arity * localModulus / ambient :=
            zmodAverage_const hAmbient _
      have hSecondError :
          |zmodAverage hAmbient (fun first =>
                localFiber (first.val : ZMod localModulus)) -
              zmodAverage hLocal localFiber| ≤
            (localModulus : ℝ) / ambient :=
        zmodAverage_canonicalReduction_error hAmbient hLocal localFiber hLocalFiberBound
      rw [hAmbientFubini, hLocalFubini]
      have hResult :
          |zmodAverage hAmbient ambientFiber - zmodAverage hLocal localFiber| ≤
            ((arity : ℝ) + 1) * (localModulus : ℝ) / (ambient : ℝ) := by
        calc
          |zmodAverage hAmbient ambientFiber - zmodAverage hLocal localFiber| ≤
              |zmodAverage hAmbient ambientFiber -
                  zmodAverage hAmbient (fun first =>
                    localFiber (first.val : ZMod localModulus))| +
                |zmodAverage hAmbient (fun first =>
                    localFiber (first.val : ZMod localModulus)) -
                  zmodAverage hLocal localFiber| :=
            abs_sub_le _ _ _
          _ ≤ arity * localModulus / ambient + localModulus / ambient :=
            add_le_add hFirstError hSecondError
          _ ≤ ((arity : ℝ) + 1) * (localModulus : ℝ) / (ambient : ℝ) := by
            ring_nf
            exact le_rfl
      simpa only [Nat.cast_add, Nat.cast_one] using hResult

end Submission.SieveCanonical
