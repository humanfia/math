import Mathlib
import Submission.Lib.FixedDisk
import Submission.Lib.FramedDisk
import Submission.Lib.TetrahedronGraphs
import Submission.Obl.Disk__nontrivialFundamentalGroup.Collar
import Submission.Obl.Disk__framedTetrahedronPeriod
import Submission.Obl.Disk__framingKernelFromSixthHomotopy
import Submission.Obl.Frames__sixthHomotopyViaSpinCover
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
set_option linter.unusedVariables false

/-!
# A framed graph period survives forgetting the framing

The ambiguity in the framed lift comes from a finite sixth homotopy group.
The real tetrahedron coefficient detects a class of infinite order.
-/

open Submission.Lib

namespace Submission.Obl.Disk__nontrivialFundamentalGroup

private noncomputable def realCoefficient :
    TensorProduct ℚ ℝ (TetrahedronGraphs.Space 4 6) →ₗ[ℚ] ℝ :=
  (TensorProduct.rid ℚ ℝ).toLinearMap.comp (TetrahedronGraphs.detector.lTensor ℝ)

private theorem realCoefficient_tetrahedron (r : ℝ) :
    realCoefficient (TensorProduct.tmul ℚ r
      (TetrahedronGraphs.graphClass TetrahedronGraphs.ordering)) = r := by
  simp [realCoefficient, TetrahedronGraphs.detector_tetrahedron]

end Submission.Obl.Disk__nontrivialFundamentalGroup

open Submission.Obl.Disk__nontrivialFundamentalGroup in
theorem Submission.Disk.nontrivialFundamentalGroup : Nontrivial (FundamentalGroup (Submission.Lib.FixedDisk.Space 4) (Submission.Lib.FixedDisk.identity 4)) := by
  obtain ⟨Z, a, r, hr, hZa⟩ := Submission.Disk.framedTetrahedronPeriod
  obtain ⟨δ, hδ⟩ := Submission.Disk.framingKernelFromSixthHomotopy
  obtain ⟨b, ⟨spin⟩⟩ := Submission.Frames.sixthHomotopyViaSpinCover
  let _ := Submission.Sphere.finiteSixthHomotopyThreeSphere b
  let _ : Finite (HomotopyGroup.Pi 6 (FramedDisk.Frame 4) (FramedDisk.standard 4)) :=
    Finite.of_equiv _ spin.symm.toEquiv
  let p := FundamentalGroup.map (FramedDisk.forget 4) (FramedDisk.basepoint 4)
  have ha : p a ≠ 1 := by
    intro h
    have hmem : a ∈ δ.range := by
      rw [hδ]
      exact h
    obtain ⟨x, hx⟩ := hmem
    obtain ⟨n, hn, hxn⟩ := (isOfFinOrder_of_finite x).exists_pow_eq_one
    have hpow : (Z a) ^ n = 1 := calc
      (Z a) ^ n = Z (δ (x ^ n)) := by rw [map_pow, map_pow, hx]
      _ = 1 := by rw [hxn, map_one, map_one]
    have hz := congrArg Multiplicative.toAdd hpow
    rw [toAdd_pow, toAdd_one, hZa] at hz
    have hnr := congrArg realCoefficient hz
    rw [map_nsmul, realCoefficient_tetrahedron, map_zero, nsmul_eq_mul] at hnr
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hr hnr
  let incl := collarFundamentalGroupEquiv 4
  exact ⟨⟨incl (p a), incl 1, fun h ↦ ha (incl.injective h)⟩⟩
