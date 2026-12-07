import Mathlib
import Submission.Lib.FramedDisk
import Submission.Lib.TetrahedronGraphs
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Disk__smoothFramedLoopRepresentative
import Submission.Obl.Configuration__existsClutchingPropagator
import Submission.Obl.Configuration__tetrahedronIntegralProduct
import Submission.Obl.Surgery__nonzeroClutchedTetrahedronIntegral

set_option linter.unusedVariables false

/-!
# `Submission.Disk.framedTetrahedronPeriod`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Disk__framedTetrahedronPeriod`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Disk__framedTetrahedronPeriod/`
belong to this obligation.
-/

open Submission.Lib.TetrahedronIntegral

theorem Submission.Disk.framedTetrahedronPeriod : ∃ (Z : FundamentalGroup (Submission.Lib.FramedDisk.Space 4) (Submission.Lib.FramedDisk.basepoint 4) →* Multiplicative (TensorProduct ℚ ℝ (Submission.Lib.TetrahedronGraphs.Space 4 6))) (a : FundamentalGroup (Submission.Lib.FramedDisk.Space 4) (Submission.Lib.FramedDisk.basepoint 4)) (r : ℝ), r ≠ 0 ∧ Multiplicative.toAdd (Z a) = TensorProduct.tmul ℚ r (Submission.Lib.TetrahedronGraphs.graphClass Submission.Lib.TetrahedronGraphs.ordering) := by
  classical
  choose representative represents using Submission.Disk.smoothFramedLoopRepresentative
  let form (a : LoopGroup) : Propagator (representative a) :=
    Classical.choice (Submission.Configuration.existsClutchingPropagator (representative a))
  let period (a : LoopGroup) : ℝ := (form a).integral
  have period_mul (a b : LoopGroup) : period (a * b) = period a + period b :=
    Submission.Configuration.tetrahedronIntegralProduct _ _ _ (form a) (form b) (form (a * b))
      (by simp only [represents])
  have period_one : period 1 = 0 := by
    have h := period_mul 1 1
    rw [one_mul] at h
    linarith

  let T := Submission.Lib.TetrahedronGraphs.graphClass Submission.Lib.TetrahedronGraphs.ordering
  let Z : LoopGroup →* Multiplicative (TensorProduct ℚ ℝ (Submission.Lib.TetrahedronGraphs.Space 4 6)) :=
    { toFun := fun a ↦ Multiplicative.ofAdd (TensorProduct.tmul ℚ (period a) T)
      map_one' := by
        change TensorProduct.tmul ℚ (period 1) T = 0
        rw [period_one, TensorProduct.zero_tmul]
      map_mul' := fun a b ↦ by
        change TensorProduct.tmul ℚ (period (a * b)) T =
          TensorProduct.tmul ℚ (period a) T + TensorProduct.tmul ℚ (period b) T
        rw [period_mul, TensorProduct.add_tmul] }

  obtain ⟨p, w, hw⟩ := Submission.Surgery.nonzeroClutchedTetrahedronIntegral
  have hvalue : w.integral = period p.loopClass + period 1 :=
    Submission.Configuration.tetrahedronIntegralProduct _ _ p (form p.loopClass) (form 1) w
      (by simp only [represents, mul_one])
  rw [period_one, add_zero] at hvalue
  exact ⟨Z, p.loopClass, w.integral, hw, congrArg (fun r ↦ TensorProduct.tmul ℚ r T) hvalue.symm⟩
