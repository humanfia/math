/-
Adapted from: here:o079
Characteristic cone geometry, smooth slice identities, and common-sequence tools.
Written by session x0290 from the supplied Section 6 argument and Mathlib.
-/

import Submission.Lib.BR3CharacteristicTools.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Algebra.BigOperators.Pi

namespace Submission.Lib.BR3CharacteristicTools

open Set Filter

open scoped Topology

variable {n : ℕ}

/-- A data or label partial derivative in the ambient depth coordinates. -/
noncomputable def coordinateDerivative (f : (Fin (n + 1) → ℝ) → ℝ) (α : Fin (n + 1))
    (z : Fin (n + 1) → ℝ) : ℝ :=
  fderiv ℝ f z (Pi.single α 1)

/-- The derivative of one ambient partial in a second coordinate. -/
noncomputable def mixedDerivative (f : (Fin (n + 1) → ℝ) → ℝ) (α β : Fin (n + 1))
    (z : Fin (n + 1) → ℝ) : ℝ :=
  fderiv ℝ (coordinateDerivative f α) z (Pi.single β 1)

/-- Coordinate expansion of a real continuous linear functional. -/
theorem linearFunctional_eq_sum_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ α, v α * L (Pi.single α 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem contDiff_coordinateDerivative {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (α : Fin (n + 1)) :
    ContDiff ℝ 1 (coordinateDerivative f α) := by
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem mixedDerivative_eq_fderiv_fderiv {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (α β : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :
    mixedDerivative f α β z =
      fderiv ℝ (fderiv ℝ f) z (Pi.single β 1) (Pi.single α 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  change (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single α 1)) z) (Pi.single β 1) = _
  rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single α 1))]
  simp

theorem mixedDerivative_symmetric {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (α β : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :
    mixedDerivative f α β z = mixedDerivative f β α z := by
  simp only [mixedDerivative_eq_fderiv_fderiv hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)) _ _

/-- Chain rule on any plane parallel to the characteristic plane. -/
theorem parallelPlane_fderiv {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (c : Fin n → ℝ) (η : Fin (n + 1) → ℝ)
    (q v : ℝ × ℝ) :
    fderiv ℝ (fun p => f (planeMap c p + η)) q v =
      (∑ j, (v.1 + c j * v.2) * coordinateDerivative f j.castSucc (planeMap c q + η)) +
        v.2 * coordinateDerivative f (Fin.last n) (planeMap c q + η) := by
  have hd := (hf (planeMap c q + η)).hasFDerivAt.comp q
    ((planeMap c).hasFDerivAt.add_const η)
  have hd' : HasFDerivAt (fun p => f (planeMap c p + η))
      ((fderiv ℝ f (planeMap c q + η)).comp (planeMap c)) q := hd
  rw [hd'.fderiv]
  change fderiv ℝ f (planeMap c q + η) (planeMap c v) = _
  rw [linearFunctional_eq_sum_coordinates, Fin.sum_univ_castSucc]
  simp only [planeMap_castSucc, planeMap_last, coordinateDerivative]

theorem parallelPlane_horizontal_fderiv {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (c : Fin n → ℝ) (η : Fin (n + 1) → ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (fun p => f (planeMap c p + η)) q (1, 0) =
      ∑ j : Fin n, coordinateDerivative f j.castSucc (planeMap c q + η) := by
  simpa using parallelPlane_fderiv hf c η q (1, 0)

theorem parallelPlane_vertical_fderiv {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (c : Fin n → ℝ) (η : Fin (n + 1) → ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (fun p => f (planeMap c p + η)) q (0, 1) =
      (∑ j, c j * coordinateDerivative f j.castSucc (planeMap c q + η)) +
        coordinateDerivative f (Fin.last n) (planeMap c q + η) := by
  simpa using parallelPlane_fderiv hf c η q (0, 1)

/-- The characteristic direction preserves its own data coordinate, so its
second derivative contains only mixed ambient derivatives. -/
theorem parallelPlane_characteristic_fderiv {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (c : Fin n → ℝ) (η : Fin (n + 1) → ℝ)
    (j : Fin n) (q : ℝ × ℝ) :
    fderiv ℝ (fun p => coordinateDerivative f j.castSucc (planeMap c p + η)) q
      (-c j, 1) =
      mixedDerivative f j.castSucc (Fin.last n) (planeMap c q + η) +
        ∑ k, (c k - c j) * mixedDerivative f j.castSucc k.castSucc (planeMap c q + η) := by
  have hd := parallelPlane_fderiv
    ((contDiff_coordinateDerivative hf j.castSucc).differentiable (by norm_num)) c η q (-c j, 1)
  simpa [coordinateDerivative, mixedDerivative, sub_eq_add_neg, add_comm, add_left_comm,
    add_assoc] using hd

/-- The horizontal derivative of the label partial is the sum of the
mixed label-data derivatives. -/
theorem parallelPlane_label_horizontal_fderiv {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (c : Fin n → ℝ) (η : Fin (n + 1) → ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (fun p => coordinateDerivative f (Fin.last n) (planeMap c p + η)) q
      (1, 0) = ∑ j : Fin n, mixedDerivative f j.castSucc (Fin.last n) (planeMap c q + η) := by
  rw [parallelPlane_horizontal_fderiv
    ((contDiff_coordinateDerivative hf (Fin.last n)).differentiable (by norm_num))]
  apply Finset.sum_congr rfl
  intro j _
  exact mixedDerivative_symmetric hf _ _ _

end Submission.Lib.BR3CharacteristicTools
