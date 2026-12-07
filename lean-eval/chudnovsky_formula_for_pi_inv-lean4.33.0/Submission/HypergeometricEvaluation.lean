import Submission.HypergeometricModular
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution

namespace Submission.Helpers

open Complex PowerSeries

noncomputable def chudnovskyGaussSeriesComplex : ℂ⟦X⟧ :=
  chudnovskyGaussSeries.map Complex.ofRealHom

lemma qEulerDeriv_map_ofReal (f : ℝ⟦X⟧) :
    qEulerDeriv (f.map Complex.ofRealHom) =
      (chudnovskyEulerDeriv f).map Complex.ofRealHom := by
  ext n
  simp [coeff_qEulerDeriv, coeff_chudnovskyEulerDeriv]

lemma chudnovskyGaussSeriesComplex_ode :
    qEulerDeriv (qEulerDeriv chudnovskyGaussSeriesComplex) =
      X * (C 1728 * qEulerDeriv (qEulerDeriv chudnovskyGaussSeriesComplex) +
        C 864 * qEulerDeriv chudnovskyGaussSeriesComplex +
        C 60 * chudnovskyGaussSeriesComplex) := by
  rw [chudnovskyGaussSeriesComplex, qEulerDeriv_map_ofReal,
    qEulerDeriv_map_ofReal]
  simpa only [map_mul, map_add, PowerSeries.map_X, PowerSeries.map_C,
    map_ofNat] using
      congrArg (PowerSeries.map Complex.ofRealHom) chudnovskyGaussSeries_ode

noncomputable def chudnovskyJInvDerivativeRatio : ℂ⟦X⟧ :=
  e6Formal * e4Formal⁻¹

noncomputable def chudnovskyJInvComplement : ℂ⟦X⟧ :=
  1 - 1728 * oneOverJFormal

noncomputable def chudnovskyE4FourthRoot : ℂ⟦X⟧ :=
  (PowerSeries.binomialSeries ℂ (1 / 4 : ℂ)).subst (e4Formal - 1)

noncomputable def chudnovskyGaussModularOperator (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  chudnovskyJInvDerivativeRatio * chudnovskyJInvComplement *
      qEulerDeriv (qEulerDeriv f) -
    chudnovskyJInvComplement *
        qEulerDeriv chudnovskyJInvDerivativeRatio * qEulerDeriv f -
    864 * chudnovskyJInvDerivativeRatio ^ 2 * oneOverJFormal *
        qEulerDeriv f -
    60 * chudnovskyJInvDerivativeRatio ^ 3 * oneOverJFormal * f

lemma hasSubst_oneOverJFormal : PowerSeries.HasSubst oneOverJFormal := by
  exact PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

lemma qEulerDeriv_subst_oneOverJFormal (f : ℂ⟦X⟧) :
    qEulerDeriv (f.subst oneOverJFormal) =
      chudnovskyJInvDerivativeRatio *
        (qEulerDeriv f).subst oneOverJFormal := by
  rw [qEulerDeriv, PowerSeries.derivative_subst hasSubst_oneOverJFormal]
  rw [qEulerDeriv, PowerSeries.subst_mul hasSubst_oneOverJFormal,
    PowerSeries.subst_X hasSubst_oneOverJFormal]
  have hw : X * PowerSeries.derivative ℂ oneOverJFormal =
      oneOverJFormal * chudnovskyJInvDerivativeRatio := by
    simpa [qEulerDeriv, chudnovskyJInvDerivativeRatio, mul_assoc] using
      qEulerDeriv_oneOverJFormal
  change X * ((PowerSeries.derivative ℂ f).subst oneOverJFormal *
      PowerSeries.derivative ℂ oneOverJFormal) = _
  rw [show X * ((PowerSeries.derivative ℂ f).subst oneOverJFormal *
      PowerSeries.derivative ℂ oneOverJFormal) =
        (PowerSeries.derivative ℂ f).subst oneOverJFormal *
          (X * PowerSeries.derivative ℂ oneOverJFormal) by ring, hw]
  ring

noncomputable def chudnovskyGaussAtJInvFormal : ℂ⟦X⟧ :=
  chudnovskyGaussSeriesComplex.subst oneOverJFormal

lemma chudnovskyGaussAtJInvFormal_operator :
    chudnovskyGaussModularOperator chudnovskyGaussAtJInvFormal = 0 := by
  let G := chudnovskyGaussSeriesComplex
  let U := (qEulerDeriv G).subst oneOverJFormal
  let V := (qEulerDeriv (qEulerDeriv G)).subst oneOverJFormal
  let K := chudnovskyGaussAtJInvFormal
  let a := chudnovskyJInvDerivativeRatio
  let b := chudnovskyJInvComplement
  have hK : qEulerDeriv K = a * U := by
    exact qEulerDeriv_subst_oneOverJFormal G
  have hU : qEulerDeriv U = a * V := by
    exact qEulerDeriv_subst_oneOverJFormal (qEulerDeriv G)
  have hK2 : qEulerDeriv (qEulerDeriv K) =
      qEulerDeriv a * U + a ^ 2 * V := by
    rw [hK, qEulerDeriv_mul, hU]
    ring
  have hode := congrArg (fun f : ℂ⟦X⟧ => f.subst oneOverJFormal)
    chudnovskyGaussSeriesComplex_ode
  have hbV : b * V = oneOverJFormal * (864 * U + 60 * K) := by
    simp only [PowerSeries.subst_mul hasSubst_oneOverJFormal,
      PowerSeries.subst_add hasSubst_oneOverJFormal,
      PowerSeries.subst_X hasSubst_oneOverJFormal,
      PowerSeries.subst_C] at hode
    change V = oneOverJFormal * (1728 * V + 864 * U + 60 * K) at hode
    dsimp [b, chudnovskyJInvComplement]
    linear_combination hode
  rw [chudnovskyGaussModularOperator]
  change a * b * qEulerDeriv (qEulerDeriv K) -
      b * qEulerDeriv a * qEulerDeriv K -
      864 * a ^ 2 * oneOverJFormal * qEulerDeriv K -
      60 * a ^ 3 * oneOverJFormal * K = 0
  rw [hK2, hK]
  calc
    _ = a ^ 3 *
        (b * V - oneOverJFormal * (864 * U + 60 * K)) := by ring
    _ = 0 := by rw [hbV]; ring

lemma hasSubst_e4Formal_sub_one : PowerSeries.HasSubst (e4Formal - 1) := by
  exact PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

lemma chudnovskyE4FourthRoot_pow_four :
    chudnovskyE4FourthRoot ^ 4 = e4Formal := by
  let B : ℂ⟦X⟧ := PowerSeries.binomialSeries ℂ (1 / 4 : ℂ)
  have hquarter :
      B * B = PowerSeries.binomialSeries ℂ (1 / 2 : ℂ) := by
    calc
      B * B = PowerSeries.binomialSeries ℂ
          ((1 / 4 : ℂ) + (1 / 4 : ℂ)) := by
            exact (PowerSeries.binomialSeries_add (A := ℂ)
              (1 / 4 : ℂ) (1 / 4 : ℂ)).symm
      _ = _ := by norm_num
  have hhalf :
      PowerSeries.binomialSeries ℂ (1 / 2 : ℂ) *
          PowerSeries.binomialSeries ℂ (1 / 2 : ℂ) =
        PowerSeries.binomialSeries ℂ (1 : ℂ) := by
    calc
      _ = PowerSeries.binomialSeries ℂ
          ((1 / 2 : ℂ) + (1 / 2 : ℂ)) := by
            exact (PowerSeries.binomialSeries_add (A := ℂ)
              (1 / 2 : ℂ) (1 / 2 : ℂ)).symm
      _ = _ := by norm_num
  have hB : B ^ 4 = 1 + X := by
    calc
      B ^ 4 = (B * B) * (B * B) := by ring
      _ = PowerSeries.binomialSeries ℂ (1 / 2 : ℂ) *
          PowerSeries.binomialSeries ℂ (1 / 2 : ℂ) := by rw [hquarter]
      _ = PowerSeries.binomialSeries ℂ (1 : ℂ) := hhalf
      _ = 1 + X := by
            simpa using
              (PowerSeries.binomialSeries_nat (R := ℂ) (A := ℂ) 1)
  rw [chudnovskyE4FourthRoot, ← PowerSeries.subst_pow
    hasSubst_e4Formal_sub_one]
  rw [hB]
  change (PowerSeries.C (1 : ℂ) + X).subst (e4Formal - 1) = e4Formal
  rw [PowerSeries.subst_add hasSubst_e4Formal_sub_one,
    PowerSeries.subst_C, PowerSeries.subst_X hasSubst_e4Formal_sub_one]
  change (1 : ℂ⟦X⟧) + (e4Formal - 1) = e4Formal
  ring

@[simp] lemma constantCoeff_chudnovskyE4FourthRoot :
    constantCoeff chudnovskyE4FourthRoot = 1 := by
  let B : ℂ⟦X⟧ := PowerSeries.binomialSeries ℂ (1 / 4 : ℂ)
  have hu : constantCoeff (e4Formal - 1) = 0 := by simp
  have htail : constantCoeff (B - C 1) = 0 := by
    simp [B]
  have hsubtail := PowerSeries.constantCoeff_subst_eq_zero hu (B - C 1) htail
  have hsubtail' :
      constantCoeff ((B - PowerSeries.C (1 : ℂ)).subst (e4Formal - 1)) = 0 :=
    hsubtail
  rw [chudnovskyE4FourthRoot]
  change constantCoeff (B.subst (e4Formal - 1)) = 1
  rw [show B = PowerSeries.C (1 : ℂ) + (B - PowerSeries.C (1 : ℂ)) by ring,
    PowerSeries.subst_add hasSubst_e4Formal_sub_one]
  change constantCoeff ((PowerSeries.C (1 : ℂ)).subst (e4Formal - 1)) +
      constantCoeff ((B - PowerSeries.C (1 : ℂ)).subst (e4Formal - 1)) = 1
  rw [hsubtail', PowerSeries.subst_C]
  simp

lemma powerSeries_two_mul_half :
    (2 : ℂ⟦X⟧) * C (1 / 2 : ℂ) = 1 := by
  rw [show (2 : ℂ⟦X⟧) = C (2 : ℂ) by
    exact (map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 2).symm, ← map_mul]
  norm_num

lemma powerSeries_three_mul_third :
    (3 : ℂ⟦X⟧) * C (1 / 3 : ℂ) = 1 := by
  rw [show (3 : ℂ⟦X⟧) = C (3 : ℂ) by
    exact (map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 3).symm, ← map_mul]
  norm_num

lemma powerSeries_twelve_mul_twelfth :
    (12 : ℂ⟦X⟧) * C (1 / 12 : ℂ) = 1 := by
  rw [show (12 : ℂ⟦X⟧) = C (12 : ℂ) by
    exact (map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 12).symm, ← map_mul]
  norm_num

lemma qEulerDeriv_e4Formal_mul_three :
    3 * qEulerDeriv e4Formal = e2Formal * e4Formal - e6Formal := by
  rw [ramanujanFormal_E4]
  calc
    3 * (C (1 / 3 : ℂ) * (e2Formal * e4Formal - e6Formal)) =
        (3 * C (1 / 3 : ℂ)) * (e2Formal * e4Formal - e6Formal) := by ring
    _ = _ := by rw [powerSeries_three_mul_third, one_mul]

lemma qEulerDeriv_e6Formal_mul_two :
    2 * qEulerDeriv e6Formal = e2Formal * e6Formal - e4Formal ^ 2 := by
  rw [ramanujanFormal_E6]
  calc
    2 * (C (1 / 2 : ℂ) * (e2Formal * e6Formal - e4Formal ^ 2)) =
        (2 * C (1 / 2 : ℂ)) * (e2Formal * e6Formal - e4Formal ^ 2) := by ring
    _ = _ := by rw [powerSeries_two_mul_half, one_mul]

lemma qEulerDeriv_e2Formal_mul_twelve :
    12 * qEulerDeriv e2Formal = e2Formal ^ 2 - e4Formal := by
  rw [ramanujanFormal_E2]
  calc
    12 * (C (1 / 12 : ℂ) * (e2Formal ^ 2 - e4Formal)) =
        (12 * C (1 / 12 : ℂ)) * (e2Formal ^ 2 - e4Formal) := by ring
    _ = _ := by rw [powerSeries_twelve_mul_twelfth, one_mul]

lemma chudnovskyJInvDerivativeRatio_mul_e4 :
    chudnovskyJInvDerivativeRatio * e4Formal = e6Formal := by
  rw [chudnovskyJInvDerivativeRatio]
  calc
    e6Formal * e4Formal⁻¹ * e4Formal =
        e6Formal * (e4Formal * e4Formal⁻¹) := by ring
    _ = e6Formal := by rw [e4Formal_mul_inv]; ring

lemma e4Formal_ne_zero : e4Formal ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma qEulerDeriv_chudnovskyJInvDerivativeRatio_mul_six :
    6 * qEulerDeriv chudnovskyJInvDerivativeRatio =
      e2Formal * chudnovskyJInvDerivativeRatio +
        2 * chudnovskyJInvDerivativeRatio ^ 2 - 3 * e4Formal := by
  rw [chudnovskyJInvDerivativeRatio, qEulerDeriv_mul, qEulerDeriv_inv]
  calc
    6 * (qEulerDeriv e6Formal * e4Formal⁻¹ +
          e6Formal * (-e4Formal⁻¹ ^ 2 * qEulerDeriv e4Formal)) =
        3 * (e2Formal * e6Formal - e4Formal ^ 2) * e4Formal⁻¹ -
          2 * e6Formal * e4Formal⁻¹ ^ 2 *
            (e2Formal * e4Formal - e6Formal) := by
              rw [← qEulerDeriv_e6Formal_mul_two,
                ← qEulerDeriv_e4Formal_mul_three]
              ring
    _ = e2Formal * (e6Formal * e4Formal⁻¹) *
            (3 - 2 * (e4Formal * e4Formal⁻¹)) +
          2 * (e6Formal * e4Formal⁻¹) ^ 2 -
          3 * e4Formal * (e4Formal * e4Formal⁻¹) := by ring
    _ = _ := by rw [e4Formal_mul_inv]; ring

lemma chudnovskyJInvComplement_mul_e4 :
    chudnovskyJInvComplement * e4Formal =
      chudnovskyJInvDerivativeRatio ^ 2 := by
  have hdelta : 1728 * deltaFormal = e4Formal ^ 3 - e6Formal ^ 2 := by
    rw [deltaFormal_eq]
    calc
      1728 * (C ((1728 : ℂ)⁻¹) * (e4Formal ^ 3 - e6Formal ^ 2)) =
          (1728 * C ((1728 : ℂ)⁻¹)) *
            (e4Formal ^ 3 - e6Formal ^ 2) := by ring
      _ = _ := by
        rw [show (1728 : ℂ⟦X⟧) * C ((1728 : ℂ)⁻¹) = 1 by
          rw [show (1728 : ℂ⟦X⟧) = C (1728 : ℂ) by
            exact (map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 1728).symm,
              ← map_mul]
          norm_num]
        ring
  rw [chudnovskyJInvComplement, oneOverJFormal]
  rw [show 1728 * (deltaFormal * e4Formal⁻¹ ^ 3) =
      (1728 * deltaFormal) * e4Formal⁻¹ ^ 3 by ring, hdelta]
  rw [chudnovskyJInvDerivativeRatio]
  calc
    (1 - (e4Formal ^ 3 - e6Formal ^ 2) * e4Formal⁻¹ ^ 3) * e4Formal =
        e6Formal ^ 2 * e4Formal⁻¹ ^ 2 *
          (e4Formal * e4Formal⁻¹) +
        e4Formal * (1 - (e4Formal * e4Formal⁻¹) ^ 3) := by ring
    _ = (e6Formal * e4Formal⁻¹) ^ 2 := by
      rw [e4Formal_mul_inv]
      ring

lemma oneOverJFormal_mul_1728 :
    1728 * oneOverJFormal = 1 - chudnovskyJInvComplement := by
  rw [chudnovskyJInvComplement]
  ring

lemma chudnovskyE4FourthRoot_ne_zero : chudnovskyE4FourthRoot ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma qEulerDeriv_chudnovskyE4FourthRoot_mul_twelve :
    12 * qEulerDeriv chudnovskyE4FourthRoot =
      (e2Formal - chudnovskyJInvDerivativeRatio) *
        chudnovskyE4FourthRoot := by
  have hpow := congrArg qEulerDeriv chudnovskyE4FourthRoot_pow_four
  rw [qEulerDeriv_pow] at hpow
  norm_num at hpow
  have hscaled :
      12 * chudnovskyE4FourthRoot ^ 3 *
          qEulerDeriv chudnovskyE4FourthRoot =
        e2Formal * e4Formal - e6Formal := by
    calc
      12 * chudnovskyE4FourthRoot ^ 3 *
          qEulerDeriv chudnovskyE4FourthRoot =
        3 * (4 * chudnovskyE4FourthRoot ^ 3 *
          qEulerDeriv chudnovskyE4FourthRoot) := by ring
      _ = 3 * qEulerDeriv e4Formal := by rw [hpow]
      _ = _ := qEulerDeriv_e4Formal_mul_three
  have hrootCube : chudnovskyE4FourthRoot ^ 3 ≠ 0 :=
    pow_ne_zero _ chudnovskyE4FourthRoot_ne_zero
  apply mul_left_cancel₀ hrootCube
  calc
    chudnovskyE4FourthRoot ^ 3 *
        (12 * qEulerDeriv chudnovskyE4FourthRoot) =
      e2Formal * e4Formal - e6Formal := by
        rw [← hscaled]
        ring
    _ = chudnovskyE4FourthRoot ^ 3 *
        ((e2Formal - chudnovskyJInvDerivativeRatio) *
          chudnovskyE4FourthRoot) := by
            rw [← chudnovskyJInvDerivativeRatio_mul_e4,
              ← chudnovskyE4FourthRoot_pow_four]
            ring

lemma qEulerDeriv_two_chudnovskyE4FourthRoot_mul_144 :
    144 * qEulerDeriv (qEulerDeriv chudnovskyE4FourthRoot) =
      (2 * e2Formal ^ 2 -
          4 * e2Formal * chudnovskyJInvDerivativeRatio -
          3 * chudnovskyJInvDerivativeRatio ^ 2 +
          5 * e4Formal) * chudnovskyE4FourthRoot := by
  have hder := congrArg qEulerDeriv
    qEulerDeriv_chudnovskyE4FourthRoot_mul_twelve
  rw [show (12 : ℂ⟦X⟧) = C (12 : ℂ) by
      exact (map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 12).symm,
    qEulerDeriv_mul, qEulerDeriv_C, zero_mul, zero_add,
    qEulerDeriv_mul, qEulerDeriv_sub] at hder
  rw [show C (12 : ℂ) = (12 : ℂ⟦X⟧) by
    exact map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 12] at hder
  calc
    144 * qEulerDeriv (qEulerDeriv chudnovskyE4FourthRoot) =
        12 * (12 * qEulerDeriv (qEulerDeriv chudnovskyE4FourthRoot)) := by ring
    _ = 12 * ((qEulerDeriv e2Formal -
          qEulerDeriv chudnovskyJInvDerivativeRatio) *
            chudnovskyE4FourthRoot +
          (e2Formal - chudnovskyJInvDerivativeRatio) *
            qEulerDeriv chudnovskyE4FourthRoot) := by rw [hder]
    _ = (12 * qEulerDeriv e2Formal -
          2 * (6 * qEulerDeriv chudnovskyJInvDerivativeRatio)) *
          chudnovskyE4FourthRoot +
        (e2Formal - chudnovskyJInvDerivativeRatio) *
          (12 * qEulerDeriv chudnovskyE4FourthRoot) := by ring
    _ = ((e2Formal ^ 2 - e4Formal) -
          2 * (e2Formal * chudnovskyJInvDerivativeRatio +
            2 * chudnovskyJInvDerivativeRatio ^ 2 - 3 * e4Formal)) *
          chudnovskyE4FourthRoot +
        (e2Formal - chudnovskyJInvDerivativeRatio) *
          ((e2Formal - chudnovskyJInvDerivativeRatio) *
            chudnovskyE4FourthRoot) := by
              rw [← qEulerDeriv_e2Formal_mul_twelve,
                ← qEulerDeriv_chudnovskyJInvDerivativeRatio_mul_six,
                qEulerDeriv_chudnovskyE4FourthRoot_mul_twelve]
    _ = _ := by ring

lemma chudnovskyE4FourthRoot_operator :
    chudnovskyGaussModularOperator chudnovskyE4FourthRoot = 0 := by
  let R := chudnovskyE4FourthRoot
  let a := chudnovskyJInvDerivativeRatio
  let b := chudnovskyJInvComplement
  let w := oneOverJFormal
  have hR1 : 12 * qEulerDeriv R = (e2Formal - a) * R :=
    qEulerDeriv_chudnovskyE4FourthRoot_mul_twelve
  have hR2 : 144 * qEulerDeriv (qEulerDeriv R) =
      (2 * e2Formal ^ 2 - 4 * e2Formal * a - 3 * a ^ 2 +
        5 * e4Formal) * R :=
    qEulerDeriv_two_chudnovskyE4FourthRoot_mul_144
  have ha : 6 * qEulerDeriv a =
      e2Formal * a + 2 * a ^ 2 - 3 * e4Formal :=
    qEulerDeriv_chudnovskyJInvDerivativeRatio_mul_six
  have hb : b * e4Formal = a ^ 2 := chudnovskyJInvComplement_mul_e4
  have hw : 1728 * w = 1 - b := oneOverJFormal_mul_1728
  have hscaled :
      144 * chudnovskyGaussModularOperator R = 0 := by
    rw [chudnovskyGaussModularOperator]
    change 144 * (a * b * qEulerDeriv (qEulerDeriv R) -
        b * qEulerDeriv a * qEulerDeriv R -
        864 * a ^ 2 * w * qEulerDeriv R -
        60 * a ^ 3 * w * R) = 0
    calc
      _ = a * b * (144 * qEulerDeriv (qEulerDeriv R)) -
          2 * b * (6 * qEulerDeriv a) * (12 * qEulerDeriv R) -
          10368 * a ^ 2 * w * (12 * qEulerDeriv R) -
          8640 * a ^ 3 * w * R := by ring
      _ = (a * b *
            (2 * e2Formal ^ 2 - 4 * e2Formal * a - 3 * a ^ 2 +
              5 * e4Formal) -
          2 * b * (e2Formal * a + 2 * a ^ 2 - 3 * e4Formal) *
            (e2Formal - a) -
          10368 * a ^ 2 * w * (e2Formal - a) -
          8640 * a ^ 3 * w) * R := by rw [hR2, ha, hR1]; ring
      _ = 0 := by
        rw [show a * b *
              (2 * e2Formal ^ 2 - 4 * e2Formal * a - 3 * a ^ 2 +
                5 * e4Formal) -
            2 * b * (e2Formal * a + 2 * a ^ 2 - 3 * e4Formal) *
              (e2Formal - a) -
            10368 * a ^ 2 * w * (e2Formal - a) -
            8640 * a ^ 3 * w = 0 by
          linear_combination
            (6 * e2Formal - a) * hb - a ^ 2 * (6 * e2Formal - a) * hw]
        ring
  have h144 : (144 : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    change (144 : ℂ) = 0 at this
    norm_num at this
  apply mul_left_cancel₀ h144
  simpa using hscaled

@[simp] lemma constantCoeff_qEulerDeriv (f : ℂ⟦X⟧) :
    constantCoeff (qEulerDeriv f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [coeff_qEulerDeriv]

@[simp] lemma constantCoeff_chudnovskyJInvDerivativeRatio :
    constantCoeff chudnovskyJInvDerivativeRatio = 1 := by
  simp [chudnovskyJInvDerivativeRatio]

@[simp] lemma constantCoeff_chudnovskyJInvComplement :
    constantCoeff chudnovskyJInvComplement = 1 := by
  simp [chudnovskyJInvComplement]

lemma coeff_qEulerDeriv_two (f : ℂ⟦X⟧) (n : ℕ) :
    coeff n (qEulerDeriv (qEulerDeriv f)) =
      (n : ℂ) ^ 2 * coeff n f := by
  simp [coeff_qEulerDeriv]
  ring

lemma coeff_mul_qEulerDeriv_two_of_coeff_lt_zero
    (p f : ℂ⟦X⟧) (n : ℕ) (hp : constantCoeff p = 1)
    (hf : ∀ m < n, coeff m f = 0) :
    coeff n (p * qEulerDeriv (qEulerDeriv f)) =
      (n : ℂ) ^ 2 * coeff n f := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (0, n)]
  · simp [hp, coeff_qEulerDeriv_two]
  · intro ij hij hne
    have hijSum : ij.1 + ij.2 = n :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hi : 0 < ij.1 := by
      by_contra hi
      have hi0 : ij.1 = 0 := Nat.eq_zero_of_not_pos hi
      have hj : ij.2 = n := by omega
      exact hne (Prod.ext hi0 hj)
    have hj : ij.2 < n := by omega
    rw [coeff_qEulerDeriv_two, hf ij.2 hj]
    simp
  · simp

lemma coeff_mul_of_constantCoeff_zero_of_coeff_lt_zero
    (p f : ℂ⟦X⟧) (n : ℕ) (hp : constantCoeff p = 0)
    (hf : ∀ m < n, coeff m f = 0) :
    coeff n (p * f) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hijSum : ij.1 + ij.2 = n :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : ij.1 = 0
  · have hp0 : coeff 0 p = 0 := by
      simpa [coeff_zero_eq_constantCoeff] using hp
    rw [hi, hp0]
    simp
  · have hj : ij.2 < n := by omega
    rw [hf ij.2 hj]
    simp

lemma coeff_chudnovskyGaussModularOperator_of_coeff_lt_zero
    (f : ℂ⟦X⟧) (n : ℕ) (hf : ∀ m < n, coeff m f = 0) :
    coeff n (chudnovskyGaussModularOperator f) =
      (n : ℂ) ^ 2 * coeff n f := by
  let a := chudnovskyJInvDerivativeRatio
  let b := chudnovskyJInvComplement
  let w := oneOverJFormal
  have hab : constantCoeff (a * b) = 1 := by simp [a, b]
  have hbDa : constantCoeff (b * qEulerDeriv a) = 0 := by simp
  have ha2w : constantCoeff (864 * a ^ 2 * w) = 0 := by simp [w]
  have ha3w : constantCoeff (60 * a ^ 3 * w) = 0 := by simp [w]
  rw [chudnovskyGaussModularOperator]
  simp only [map_sub]
  rw [coeff_mul_qEulerDeriv_two_of_coeff_lt_zero (a * b) f n hab hf]
  rw [coeff_mul_of_constantCoeff_zero_of_coeff_lt_zero
    (b * qEulerDeriv a) (qEulerDeriv f) n hbDa (by
      intro m hm
      rw [coeff_qEulerDeriv, hf m hm]
      simp)]
  rw [coeff_mul_of_constantCoeff_zero_of_coeff_lt_zero
    (864 * a ^ 2 * w) (qEulerDeriv f) n ha2w (by
      intro m hm
      rw [coeff_qEulerDeriv, hf m hm]
      simp)]
  rw [coeff_mul_of_constantCoeff_zero_of_coeff_lt_zero
    (60 * a ^ 3 * w) f n ha3w hf]
  simp

lemma chudnovskyGaussModularOperator_sub (f g : ℂ⟦X⟧) :
    chudnovskyGaussModularOperator (f - g) =
      chudnovskyGaussModularOperator f - chudnovskyGaussModularOperator g := by
  simp [chudnovskyGaussModularOperator, qEulerDeriv_sub]
  ring

lemma chudnovskyGaussModularOperator_unique
    {f g : ℂ⟦X⟧}
    (hf : chudnovskyGaussModularOperator f = 0)
    (hg : chudnovskyGaussModularOperator g = 0)
    (hzero : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n = 0
      · subst n
        simpa [coeff_zero_eq_constantCoeff] using hzero
      · let d := f - g
        have hdLower : ∀ m < n, coeff m d = 0 := by
          intro m hm
          change coeff m f - coeff m g = 0
          rw [ih m hm]
          simp
        have hdOperator : chudnovskyGaussModularOperator d = 0 := by
          change chudnovskyGaussModularOperator (f - g) = 0
          rw [chudnovskyGaussModularOperator_sub, hf, hg, sub_self]
        have hcoeff : (n : ℂ) ^ 2 * coeff n d = 0 := by
          rw [← coeff_chudnovskyGaussModularOperator_of_coeff_lt_zero d n hdLower,
            hdOperator]
          simp
        have hnComplex : (n : ℂ) ^ 2 ≠ 0 := by
          exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
        have hdCoeff : coeff n d = 0 :=
          (mul_eq_zero.mp hcoeff).resolve_left hnComplex
        change coeff n f - coeff n g = 0 at hdCoeff
        exact sub_eq_zero.mp hdCoeff

lemma constantCoeff_subst_of_constantCoeff_zero
    (f g : ℂ⟦X⟧) (hg : constantCoeff g = 0) :
    constantCoeff (f.subst g) = constantCoeff f := by
  have hsubst : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have htail : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  have hsubtail := PowerSeries.constantCoeff_subst_eq_zero hg
    (f - C (constantCoeff f)) htail
  have hsubtail' :
      constantCoeff ((f - C (constantCoeff f)).subst g) = 0 := hsubtail
  calc
    constantCoeff (f.subst g) =
        constantCoeff ((C (constantCoeff f) +
          (f - C (constantCoeff f))).subst g) := by
            congr 2
            ring
    _ = constantCoeff ((C (constantCoeff f)).subst g) +
        constantCoeff ((f - C (constantCoeff f)).subst g) := by
          rw [PowerSeries.subst_add hsubst, map_add]
    _ = constantCoeff f := by
      rw [hsubtail', PowerSeries.subst_C]
      change constantCoeff (C (constantCoeff f)) + 0 = constantCoeff f
      rw [PowerSeries.constantCoeff_C, add_zero]

@[simp] lemma constantCoeff_chudnovskyGaussAtJInvFormal :
    constantCoeff chudnovskyGaussAtJInvFormal = 1 := by
  rw [chudnovskyGaussAtJInvFormal,
    constantCoeff_subst_of_constantCoeff_zero _ _ (by simp)]
  rw [← coeff_zero_eq_constantCoeff]
  simp [chudnovskyGaussSeriesComplex, chudnovskyGaussSeries,
    chudnovskyGaussCoeff, ascPochhammer_zero]

lemma chudnovskyGaussAtJInvFormal_eq_fourthRoot :
    chudnovskyGaussAtJInvFormal = chudnovskyE4FourthRoot := by
  apply chudnovskyGaussModularOperator_unique
  · exact chudnovskyGaussAtJInvFormal_operator
  · exact chudnovskyE4FourthRoot_operator
  · simp

noncomputable def chudnovskyCoreSeriesComplex : ℂ⟦X⟧ :=
  chudnovskyCoreSeries.map Complex.ofRealHom

lemma chudnovskyCoreSeriesComplex_eq_gauss_sq :
    chudnovskyCoreSeriesComplex = chudnovskyGaussSeriesComplex ^ 2 := by
  have h := congrArg (PowerSeries.map Complex.ofRealHom)
    chudnovskyGaussSquareSeries_eq_coreSeries
  change (chudnovskyGaussSeries * chudnovskyGaussSeries).map
      Complex.ofRealHom = chudnovskyCoreSeries.map Complex.ofRealHom at h
  rw [map_mul] at h
  change chudnovskyGaussSeriesComplex * chudnovskyGaussSeriesComplex =
    chudnovskyCoreSeriesComplex at h
  simpa [pow_two] using h.symm

noncomputable def chudnovskyCoreAtJInvFormal : ℂ⟦X⟧ :=
  chudnovskyCoreSeriesComplex.subst oneOverJFormal

noncomputable def chudnovskyCoreEulerAtJInvFormal : ℂ⟦X⟧ :=
  (qEulerDeriv chudnovskyCoreSeriesComplex).subst oneOverJFormal

lemma chudnovskyCoreAtJInvFormal_eq_fourthRoot_sq :
    chudnovskyCoreAtJInvFormal = chudnovskyE4FourthRoot ^ 2 := by
  rw [chudnovskyCoreAtJInvFormal, chudnovskyCoreSeriesComplex_eq_gauss_sq,
    PowerSeries.subst_pow hasSubst_oneOverJFormal]
  change chudnovskyGaussAtJInvFormal ^ 2 = chudnovskyE4FourthRoot ^ 2
  rw [chudnovskyGaussAtJInvFormal_eq_fourthRoot]

lemma chudnovskyCoreAtJInvFormal_sq :
    chudnovskyCoreAtJInvFormal ^ 2 = e4Formal := by
  rw [chudnovskyCoreAtJInvFormal_eq_fourthRoot_sq]
  calc
    (chudnovskyE4FourthRoot ^ 2) ^ 2 =
        chudnovskyE4FourthRoot ^ 4 := by ring
    _ = e4Formal := chudnovskyE4FourthRoot_pow_four

lemma chudnovskyCoreAtJInvFormal_derivative_relation :
    6 * chudnovskyCoreEulerAtJInvFormal + chudnovskyCoreAtJInvFormal =
      e2Formal * e4Formal * e6Formal⁻¹ * chudnovskyCoreAtJInvFormal := by
  let H := chudnovskyCoreAtJInvFormal
  let U := chudnovskyCoreEulerAtJInvFormal
  let R := chudnovskyE4FourthRoot
  let a := chudnovskyJInvDerivativeRatio
  have hH : H = R ^ 2 := chudnovskyCoreAtJInvFormal_eq_fourthRoot_sq
  have hDH : qEulerDeriv H = a * U := by
    exact qEulerDeriv_subst_oneOverJFormal chudnovskyCoreSeriesComplex
  have hDH6 : 6 * qEulerDeriv H = (e2Formal - a) * H := by
    rw [hH, qEulerDeriv_pow]
    norm_num
    calc
      6 * (2 * R * qEulerDeriv R) =
          R * (12 * qEulerDeriv R) := by ring
      _ = R * ((e2Formal - a) * R) := by
        rw [qEulerDeriv_chudnovskyE4FourthRoot_mul_twelve]
      _ = (e2Formal - a) * R ^ 2 := by ring
  have hAU : 6 * a * U = (e2Formal - a) * H := by
    calc
      6 * a * U = 6 * qEulerDeriv H := by rw [hDH]; ring
      _ = (e2Formal - a) * H := hDH6
  have haScale : a * (e4Formal * e6Formal⁻¹) = 1 := by
    calc
      a * (e4Formal * e6Formal⁻¹) =
          (a * e4Formal) * e6Formal⁻¹ := by ring
      _ = e6Formal * e6Formal⁻¹ := by
        rw [chudnovskyJInvDerivativeRatio_mul_e4]
      _ = 1 := e6Formal_mul_inv
  have ha : a ≠ 0 := by
    intro h
    have haConst : constantCoeff a = 1 := by simp [a]
    rw [h] at haConst
    simp at haConst
  apply mul_left_cancel₀ ha
  calc
    a * (6 * U + H) = 6 * a * U + a * H := by ring
    _ = (e2Formal - a) * H + a * H := by rw [hAU]
    _ = e2Formal * H := by ring
    _ = a * (e2Formal * e4Formal * e6Formal⁻¹ * H) := by
      rw [show a * (e2Formal * e4Formal * e6Formal⁻¹ * H) =
        e2Formal * (a * (e4Formal * e6Formal⁻¹)) * H by ring, haScale]
      ring

end Submission.Helpers
