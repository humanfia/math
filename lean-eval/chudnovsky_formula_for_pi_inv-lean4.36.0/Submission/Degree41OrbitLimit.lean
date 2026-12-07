import Submission.Degree41F2Coefficients

set_option warningAsError false

noncomputable section

open Asymptotics Complex Filter Function MatrixGroups UpperHalfPlane
open scoped BigOperators Topology

namespace Degree41Analytic

theorem T_pow_tendsto_atImInfty (n : Nat) :
    Tendsto (fun z : ℍ ↦ (ModularGroup.T ^ n) • z)
      atImInfty atImInfty := by
  rw [tendsto_def]
  intro s hs
  rw [UpperHalfPlane.atImInfty_mem] at hs ⊢
  obtain ⟨A, hA⟩ := hs
  refine ⟨A, fun z hz ↦ hA ((ModularGroup.T ^ n) • z) ?_⟩
  have hcoe := congrArg Complex.im (coe_T_pow_smul n z)
  have him : ((ModularGroup.T ^ n) • z : ℍ).im = z.im := by
    change Complex.im (((ModularGroup.T ^ n) • z : ℍ) : ℂ) = z.im
    simpa using hcoe
  rwa [him]

theorem differenceCoefficient_f_tendsto_zero
    (j : Nat) (hj : j ≤ 42) (m : Fin 24) :
    Tendsto (differenceCoefficient j (.f, m)) atImInfty (nhds 0) := by
  let n : Nat := 2 * (m : Nat)
  have hstate : (tNext^[n]) baseState = (.f, m) := by
    simpa [n, reachedState, reachSteps] using reachedState_eq (.f, m)
  have hlim := (differenceCoefficient_base_tendsto_zero j hj).comp
    (T_pow_tendsto_atImInfty n)
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦ by
    simp only [Function.comp_apply]
    rw [differenceCoefficient_T_iter, hstate])

theorem differenceCoefficient_f1_tendsto_zero
    (j : Nat) (hj : j ≤ 42) (m : Fin 24) :
    Tendsto (differenceCoefficient j (.f1, m)) atImInfty (nhds 0) := by
  let n : Nat := 2 * (m : Nat) + 1
  have hstate : (tNext^[n]) baseState = (.f1, m) := by
    simpa [n, reachedState, reachSteps] using reachedState_eq (.f1, m)
  have hlim := (differenceCoefficient_base_tendsto_zero j hj).comp
    (T_pow_tendsto_atImInfty n)
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦ by
    simp only [Function.comp_apply]
    rw [differenceCoefficient_T_iter, hstate])

theorem differenceCoefficient_isBigO_one
    (j : Nat) (hj : j ≤ 42) (s : WeberState) :
    differenceCoefficient j s =O[atImInfty]
      (fun _z : ℍ ↦ (1 : ℂ)) := by
  rcases s with ⟨kind, m⟩
  cases kind with
  | f => exact (differenceCoefficient_f_tendsto_zero j hj m).isBigO_one ℂ
  | f1 => exact (differenceCoefficient_f1_tendsto_zero j hj m).isBigO_one ℂ
  | f2 => exact differenceCoefficient_f2_isBigO_one j m

theorem orbitNorm_tendsto_zero (j : Nat) (hj : j ≤ 42) :
    Tendsto (orbitNorm j) atImInfty (nhds 0) := by
  have hO : ∀ s ∈ (Finset.univ : Finset WeberState),
      differenceCoefficient j s =O[atImInfty]
        (fun _z : ℍ ↦ (1 : ℂ)) :=
    fun s _hs ↦ differenceCoefficient_isBigO_one j hj s
  have ho : ∃ s ∈ (Finset.univ : Finset WeberState),
      differenceCoefficient j s =o[atImInfty]
        (fun _z : ℍ ↦ (1 : ℂ)) := by
    refine ⟨baseState, Finset.mem_univ _, ?_⟩
    exact (isLittleO_one_iff ℂ).2
      (differenceCoefficient_base_tendsto_zero j hj)
  have hprod := IsLittleO.finsetProd hO ho
  have hnorm : (fun z : ℍ ↦
      ∏ s : WeberState, differenceCoefficient j s z) =o[atImInfty]
      (fun _z : ℍ ↦ (1 : ℂ)) := by
    simpa only [Finset.prod_const_one] using hprod
  exact (isLittleO_one_iff ℂ).1 (show orbitNorm j =o[atImInfty]
    (fun _z : ℍ ↦ (1 : ℂ)) from hnorm)

theorem all_orbitNorm_tendsto_zero (j : Nat) :
    Tendsto (orbitNorm j) atImInfty (nhds 0) := by
  by_cases hj : j ≤ 42
  · exact orbitNorm_tendsto_zero j hj
  · exact orbitNorm_tendsto_zero_of_42_lt j (Nat.lt_of_not_ge hj)

end Degree41Analytic
