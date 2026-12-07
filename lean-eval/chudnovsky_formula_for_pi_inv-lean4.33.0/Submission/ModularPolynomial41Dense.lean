import Submission.ModularPolynomial41

namespace Submission.Helpers

open Complex UpperHalfPlane
open PowerSeries
open scoped MatrixGroups ModularForm

def phi41EvalDense {R : Type*} [CommRing R] (x y : R) : R :=
  ∑ i ∈ Finset.range 43, ∑ j ∈ Finset.range 43,
    (phi41Coeff i j : R) * x ^ i * y ^ j

lemma phi41EvalDense_comm {R : Type*} [CommRing R] (x y : R) :
    phi41EvalDense x y = phi41EvalDense y x := by
  unfold phi41EvalDense
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [phi41Coeff_comm]
  ring

noncomputable def chudnovskyPhi41Dense :
    SlashInvariantForm ChudnovskyGamma0_41 0 where
  toFun z := phi41EvalDense (chudnovskyJ1 z) (chudnovskyJ41 z)
  slash_action_eq' γ hγ := by
    funext z
    have hdet : γ.det = 1 := Subgroup.HasDetOne.det_eq hγ
    have hJ1 := congrFun
      (SlashInvariantForm.slash_action_eqn chudnovskyJ1 γ hγ) z
    have hJ41 := congrFun
      (SlashInvariantForm.slash_action_eqn chudnovskyJ41 γ hγ) z
    simp [ModularForm.slash_apply, hdet, UpperHalfPlane.σ] at hJ1 hJ41 ⊢
    rw [hJ1, hJ41]

noncomputable def chudnovskyPhi41ClearedDense :
    ModularForm ChudnovskyGamma0_41 1008 :=
  ∑ i ∈ Finset.range 43, ∑ j ∈ Finset.range 43,
    (phi41Coeff i j : ℂ) • chudnovskyClearedMonomial i j

set_option maxRecDepth 100000 in
lemma chudnovskyPhi41ClearedDense_apply (z : ℍ) :
    chudnovskyPhi41ClearedDense z =
      chudnovskyDeltaAt1 z ^ 42 * chudnovskyDeltaAt41 z ^ 42 *
        phi41EvalDense (chudnovskyJ1 z) (chudnovskyJ41 z) := by
  unfold chudnovskyPhi41ClearedDense phi41EvalDense
  change (∑ i ∈ Finset.range 43, ∑ j ∈ Finset.range 43,
      (phi41Coeff i j : ℂ) * chudnovskyClearedMonomial i j z) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [chudnovskyClearedMonomial_eq_denoms_mul (by omega) (by omega)]
  ring

lemma qExpansion_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ModularForm ChudnovskyGamma0_41 1008) :
    qExpansion 1 ((∑ i ∈ s, f i :
      ModularForm ChudnovskyGamma0_41 1008) : ℍ → ℂ) =
        ∑ i ∈ s, qExpansion 1 (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      change qExpansion 1 (0 : ℍ → ℂ) = 0
      exact UpperHalfPlane.qExpansion_zero 1
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change qExpansion 1 ((f a : ℍ → ℂ) +
          ((∑ i ∈ s, f i : ModularForm ChudnovskyGamma0_41 1008) : ℍ → ℂ)) = _
      rw [ModularForm.qExpansion_add one_pos
        one_mem_strictPeriods_chudnovskyGamma0_41, ih]

lemma qExpansion_chudnovskyClearedJ1Power {i : ℕ} (hi : i ≤ 42) :
    qExpansion 1 (chudnovskyClearedJ1Power i) =
      e4Formal ^ (3 * i) * (X * deltaUnitFormal) ^ (42 - i) := by
  rw [chudnovskyClearedJ1Power, dif_pos hi]
  change qExpansion 1
      ((chudnovskyE4At1.pow (3 * i)).mul
        (chudnovskyDeltaAt1.pow (42 - i))) = _
  rw [ModularForm.qExpansion_mul one_pos
      one_mem_strictPeriods_chudnovskyGamma0_41,
    ModularForm.qExpansion_pow one_pos
      one_mem_strictPeriods_chudnovskyGamma0_41,
    ModularForm.qExpansion_pow one_pos
      one_mem_strictPeriods_chudnovskyGamma0_41,
    qExpansion_chudnovskyE4At1, qExpansion_chudnovskyDeltaAt1]

lemma qExpansion_chudnovskyClearedJ41Power {i : ℕ} (hi : i ≤ 42) :
    qExpansion 1 (chudnovskyClearedJ41Power i) =
      PowerSeries.expand 41 (by norm_num) e4Formal ^ (3 * i) *
        PowerSeries.expand 41 (by norm_num) (X * deltaUnitFormal) ^ (42 - i) := by
  rw [chudnovskyClearedJ41Power, dif_pos hi]
  change qExpansion 1
      ((chudnovskyE4At41.pow (3 * i)).mul
        (chudnovskyDeltaAt41.pow (42 - i))) = _
  rw [ModularForm.qExpansion_mul one_pos
      one_mem_strictPeriods_chudnovskyGamma0_41,
    ModularForm.qExpansion_pow one_pos
      one_mem_strictPeriods_chudnovskyGamma0_41,
    ModularForm.qExpansion_pow one_pos
      one_mem_strictPeriods_chudnovskyGamma0_41,
    qExpansion_chudnovskyE4At41, qExpansion_chudnovskyDeltaAt41]

lemma qExpansion_chudnovskyClearedMonomial {i j : ℕ}
    (hi : i ≤ 42) (hj : j ≤ 42) :
    qExpansion 1 (chudnovskyClearedMonomial i j) =
      (e4Formal ^ (3 * i) * (X * deltaUnitFormal) ^ (42 - i)) *
        (PowerSeries.expand 41 (by norm_num) e4Formal ^ (3 * j) *
          PowerSeries.expand 41 (by norm_num) (X * deltaUnitFormal) ^
            (42 - j)) := by
  change qExpansion 1
      ((chudnovskyClearedJ1Power i).mul
        (chudnovskyClearedJ41Power j)) = _
  rw [ModularForm.qExpansion_mul one_pos
      one_mem_strictPeriods_chudnovskyGamma0_41,
    qExpansion_chudnovskyClearedJ1Power hi,
    qExpansion_chudnovskyClearedJ41Power hj]

set_option maxRecDepth 100000 in
lemma qExpansion_chudnovskyPhi41ClearedDense :
    qExpansion 1 chudnovskyPhi41ClearedDense =
      ∑ i ∈ Finset.range 43, ∑ j ∈ Finset.range 43,
        (phi41Coeff i j : ℂ) •
          ((e4Formal ^ (3 * i) * (X * deltaUnitFormal) ^ (42 - i)) *
            (PowerSeries.expand 41 (by norm_num) e4Formal ^ (3 * j) *
              PowerSeries.expand 41 (by norm_num) (X * deltaUnitFormal) ^
                (42 - j))) := by
  unfold chudnovskyPhi41ClearedDense
  change qExpansion 1 ((∑ i ∈ Finset.range 43,
      ∑ j ∈ Finset.range 43,
        (phi41Coeff i j : ℂ) • chudnovskyClearedMonomial i j :
          ModularForm ChudnovskyGamma0_41 1008) : ℍ → ℂ) = _
  rw [qExpansion_finset_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [qExpansion_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  change qExpansion 1 ((phi41Coeff i j : ℂ) •
      (chudnovskyClearedMonomial i j : ℍ → ℂ)) = _
  rw [ModularForm.qExpansion_smul one_pos
      one_mem_strictPeriods_chudnovskyGamma0_41,
    qExpansion_chudnovskyClearedMonomial (by omega) (by omega)]

lemma phi41RowFormal_eq_sum (j : ℕ) :
    phi41RowFormal j =
      ∑ i ∈ Finset.range 43,
        X ^ (42 - i) * ((phi41Coeff i j : ℂ) • jRegularFormal ^ i) := by
  unfold phi41RowFormal
  rw [foldl_add_range]

lemma phi41PrincipalFormal_eq_sum :
    phi41PrincipalFormal =
      ∑ j ∈ Finset.range 43,
        X ^ (1722 - 41 * j) *
          ((∑ i ∈ Finset.range 43,
              X ^ (42 - i) *
                ((phi41Coeff i j : ℂ) • jRegularFormal ^ i)) *
            PowerSeries.expand 41 (by norm_num) (jRegularFormal ^ j)) := by
  unfold phi41PrincipalFormal
  rw [foldl_add_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [phi41RowFormal_eq_sum]

lemma clearedFormalAt1_eq {i : ℕ} (hi : i ≤ 42) :
    e4Formal ^ (3 * i) * (X * deltaUnitFormal) ^ (42 - i) =
      deltaUnitFormal ^ 42 * (X ^ (42 - i) * jRegularFormal ^ i) := by
  rw [show e4Formal ^ (3 * i) = e4CubeFormal ^ i by
    simp [e4CubeFormal, ← pow_mul]]
  rw [← deltaUnitFormal_mul_jRegularFormal, mul_pow, mul_pow]
  calc
    deltaUnitFormal ^ i * jRegularFormal ^ i *
          (X ^ (42 - i) * deltaUnitFormal ^ (42 - i)) =
        (deltaUnitFormal ^ i * deltaUnitFormal ^ (42 - i)) *
          (X ^ (42 - i) * jRegularFormal ^ i) := by ring
    _ = deltaUnitFormal ^ 42 *
          (X ^ (42 - i) * jRegularFormal ^ i) := by
      rw [← pow_add, show i + (42 - i) = 42 by omega]

lemma clearedFormalAt41_eq {j : ℕ} (hj : j ≤ 42) :
    PowerSeries.expand 41 (by norm_num) e4Formal ^ (3 * j) *
        PowerSeries.expand 41 (by norm_num) (X * deltaUnitFormal) ^ (42 - j) =
      PowerSeries.expand 41 (by norm_num) deltaUnitFormal ^ 42 *
        (X ^ (1722 - 41 * j) *
          PowerSeries.expand 41 (by norm_num) (jRegularFormal ^ j)) := by
  have h := congrArg (PowerSeries.expand 41 (by norm_num))
    (clearedFormalAt1_eq hj)
  simp only [map_mul, map_pow, PowerSeries.expand_X] at h ⊢
  rw [h]
  congr 2
  rw [← pow_mul]
  congr 1
  omega

lemma clearedFormalTerm_eq {i j : ℕ} (hi : i ≤ 42) (hj : j ≤ 42) :
    (phi41Coeff i j : ℂ) •
        ((e4Formal ^ (3 * i) * (X * deltaUnitFormal) ^ (42 - i)) *
          (PowerSeries.expand 41 (by norm_num) e4Formal ^ (3 * j) *
            PowerSeries.expand 41 (by norm_num) (X * deltaUnitFormal) ^
              (42 - j))) =
      (deltaUnitFormal ^ 42 *
          PowerSeries.expand 41 (by norm_num) deltaUnitFormal ^ 42) *
        (X ^ (1722 - 41 * j) *
          ((X ^ (42 - i) *
              ((phi41Coeff i j : ℂ) • jRegularFormal ^ i)) *
            PowerSeries.expand 41 (by norm_num) (jRegularFormal ^ j))) := by
  rw [clearedFormalAt1_eq hi, clearedFormalAt41_eq hj]
  simp only [PowerSeries.smul_eq_C_mul]
  ring

set_option maxRecDepth 100000 in
lemma qExpansion_chudnovskyPhi41ClearedDense_eq_principal :
    qExpansion 1 chudnovskyPhi41ClearedDense =
      (deltaUnitFormal ^ 42 *
          PowerSeries.expand 41 (by norm_num) deltaUnitFormal ^ 42) *
        phi41PrincipalFormal := by
  rw [qExpansion_chudnovskyPhi41ClearedDense, phi41PrincipalFormal_eq_sum]
  rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  exact clearedFormalTerm_eq (by omega) (by omega)

lemma coeff_qExpansion_chudnovskyPhi41ClearedDense_eq_zero
    (i : ℕ) (hi : i < 1765) :
    coeff i (qExpansion 1 chudnovskyPhi41ClearedDense) = 0 := by
  rw [qExpansion_chudnovskyPhi41ClearedDense_eq_principal,
    PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  rw [coeff_phi41PrincipalFormal_eq_zero ij.2 (by
    have hij' := Finset.HasAntidiagonal.antidiagonal.snd_le hij
    omega)]
  simp

noncomputable abbrev chudnovskyPhi41Denominator :
    ModularForm ChudnovskyGamma0_41 1008 :=
  chudnovskyClearedMonomial 0 0

lemma chudnovskyPhi41Denominator_apply (z : ℍ) :
    chudnovskyPhi41Denominator z =
      chudnovskyDeltaAt1 z ^ 42 * chudnovskyDeltaAt41 z ^ 42 := by
  rw [chudnovskyClearedMonomial_eq_denoms_mul (by norm_num) (by norm_num)]
  simp

lemma qExpansion_chudnovskyPhi41Denominator :
    qExpansion 1 chudnovskyPhi41Denominator =
      X ^ 1764 *
        (deltaUnitFormal ^ 42 *
          PowerSeries.expand 41 (by norm_num) deltaUnitFormal ^ 42) := by
  rw [qExpansion_chudnovskyClearedMonomial (by norm_num) (by norm_num),
    clearedFormalAt1_eq (by norm_num), clearedFormalAt41_eq (by norm_num)]
  simp
  ring

lemma coeff_qExpansion_chudnovskyPhi41Denominator_eq_zero
    (i : ℕ) (hi : i < 1764) :
    coeff i (qExpansion 1 chudnovskyPhi41Denominator) = 0 := by
  rw [qExpansion_chudnovskyPhi41Denominator, coeff_X_pow_mul']
  simp [show ¬1764 ≤ i by omega]

lemma coeff_qExpansion_chudnovskyPhi41Denominator_1764 :
    coeff 1764 (qExpansion 1 chudnovskyPhi41Denominator) = 1 := by
  rw [qExpansion_chudnovskyPhi41Denominator, coeff_X_pow_mul']
  simp [deltaUnitFormal_constantCoeff]

end Submission.Helpers
