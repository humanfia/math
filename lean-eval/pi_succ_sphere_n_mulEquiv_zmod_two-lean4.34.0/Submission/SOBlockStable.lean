import Mathlib
import Submission.ConcreteZeroPairCassiniFrameAdapter
import Submission.SOStableCompleteness
import Submission.GaugeFrameTransport

/-!
# Stability of the `ZMod 2` loop class under the index-`0` block embedding

`Submission.loopClassZ2_stable` records that the last-index stabilization
`incMatrix : SO(m) ↪ SO(m+1)` preserves the stable class.  The intrinsic frame
of a framed level set puts the *tangent* row first, so the embedding that
occurs geometrically is `A ↦ tangentNormalBlock 1 A`, which fixes `e₀` instead
of `e_last` (`SmoothSOGauge.blockSO`).

This file proves that this embedding also preserves `loopClassZ2`
(`loopClassZ2_blockLoop`).  The argument is: the class is a complete invariant
of free homotopy of closed `SO(m)` loops for `m ≥ 3`
(`exists_loopHomotopy_of_loopClassZ2_eq`), so it suffices to check the two
classes on representatives.  The constant loop is immediate, and for the
generator the block loop is literally the `(1,2)`-plane rotation loop
`ConcreteZeroPairCassiniCoefficientSO.normalPlaneLoop`, whose class is already
computed there.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Matrix
open scoped unitInterval

namespace Submission

variable {n : ℕ}

/-! ## The block embedding as a continuous map -/

/-- The index-`0` tangent-normal block embedding `SO(n) → SO(n+1)`. -/
def blockSOMap (n : ℕ) : C(SOGroup n, SOGroup (n + 1)) :=
  ⟨SmoothSOGauge.blockSO, SmoothSOGauge.continuous_blockSO⟩

@[simp] theorem blockSOMap_apply (A : SOGroup n) :
    blockSOMap n A = SmoothSOGauge.blockSO A := rfl

theorem blockSO_one : SmoothSOGauge.blockSO (1 : SOGroup n) = 1 := by
  apply Subtype.ext
  change tangentNormalBlock 1 ((1 : SOGroup n) :
    Matrix (Fin n) (Fin n) ℝ) = 1
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply, (Fin.succ_ne_zero j).symm]
  · simp [Matrix.one_apply, Fin.succ_ne_zero i]
  · rw [tangentNormalBlock_succ_succ]
    change (1 : Matrix (Fin n) (Fin n) ℝ) i j = _
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (Fin.succ_injective n hc))]

/-- The stabilized loop through the index-`0` block. -/
def blockLoop (γ : C(I, SOGroup n)) : C(I, SOGroup (n + 1)) :=
  (blockSOMap n).comp γ

@[simp] theorem blockLoop_apply (γ : C(I, SOGroup n)) (u : I) :
    blockLoop γ u = SmoothSOGauge.blockSO (γ u) := rfl

theorem blockLoop_closed {γ : C(I, SOGroup n)} (hγ : γ 0 = γ 1) :
    blockLoop γ 0 = blockLoop γ 1 := by
  change SmoothSOGauge.blockSO (γ 0) = SmoothSOGauge.blockSO (γ 1)
  rw [hγ]

/-- Pushing a homotopy of loops forward through a continuous map. -/
def mapLoopHomotopy {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(I, Y)} (H : ContinuousMap.Homotopy f g) (k : C(Y, Z)) :
    ContinuousMap.Homotopy (k.comp f) (k.comp g) where
  toFun q := k (H q)
  continuous_toFun := k.continuous.comp H.continuous
  map_zero_left p := by
    change k (H (0, p)) = k (f p)
    exact congrArg (fun y => k y) (H.map_zero_left p)
  map_one_left p := by
    change k (H (1, p)) = k (g p)
    exact congrArg (fun y => k y) (H.map_one_left p)

/-- Loops of equal class have block loops of equal class. -/
theorem loopClassZ2_blockLoop_congr (hn : 3 ≤ n)
    (gamma delta : C(I, SOGroup n))
    (hgamma : gamma 0 = gamma 1) (hdelta : delta 0 = delta 1)
    (h : loopClassZ2 gamma hgamma = loopClassZ2 delta hdelta) :
    loopClassZ2 (blockLoop gamma) (blockLoop_closed hgamma) =
      loopClassZ2 (blockLoop delta) (blockLoop_closed hdelta) := by
  obtain ⟨H, hH⟩ := exists_loopHomotopy_of_loopClassZ2_eq hn hgamma hdelta h
  refine loopClassZ2_congr _ _ (mapLoopHomotopy H (blockSOMap n)) ?_
  intro s
  change blockSOMap n (H (s, 0)) = blockSOMap n (H (s, 1))
  rw [hH s]

/-! ## The block loop of the standard plane rotation -/

theorem tangentNormalBlock_rotBlock : ∀ (k : ℕ) (theta : ℝ),
    tangentNormalBlock 1 (rotBlock (k + 2) theta) =
      ConcreteZeroPairCassiniCoefficientSO.fullCoefficientBlock k
        (Real.cos theta) (Real.sin theta)
  | 0, theta => by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
  | k + 1, theta => by
      have hrot : rotBlock (k + 1 + 2) theta =
          incMatrix (rotBlock (k + 2) theta) :=
        rotBlock_succ (k + 2) (by omega) theta
      have hfull :
          ConcreteZeroPairCassiniCoefficientSO.fullCoefficientBlock (k + 1)
              (Real.cos theta) (Real.sin theta) =
            incMatrix
              (ConcreteZeroPairCassiniCoefficientSO.fullCoefficientBlock k
                (Real.cos theta) (Real.sin theta)) := rfl
      rw [hrot, hfull,
        ← ConcreteZeroPairCassiniFrameAdapter.incMatrix_tangentNormalBlock,
        tangentNormalBlock_rotBlock k theta]

theorem blockLoop_frame_eq (k : ℕ) (L : SO2AngleLoop) :
    blockLoop (L.frame (k + 2)) =
      ConcreteZeroPairCassiniCoefficientSO.normalPlaneLoop k L := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  rw [ConcreteZeroPairCassiniCoefficientSO.normalPlaneLoop_coe]
  change tangentNormalBlock 1 (rotBlock (k + 2) (L.angle u)) = _
  exact tangentNormalBlock_rotBlock k (L.angle u)

theorem loopClassZ2_blockLoop_frame (k : ℕ) (L : SO2AngleLoop) :
    loopClassZ2 (blockLoop (L.frame (k + 2)))
        (blockLoop_closed (L.frame_closed (k + 2))) =
      (L.winding : ZMod 2) := by
  rw [loopClassZ2_congr_fun _
      (ConcreteZeroPairCassiniCoefficientSO.normalPlaneLoop_closed k L)
      (blockLoop_frame_eq k L),
    ConcreteZeroPairCassiniCoefficientSO.loopClassZ2_normalPlaneLoop]

/-! ## Stability -/

theorem zmod_two_eq_one_of_ne_zero {c : ZMod 2} (h : c ≠ 0) : c = 1 := by
  revert h
  revert c
  decide

/-- **The index-`0` tangent-normal block embedding preserves the stable
`ZMod 2` class of a closed `SO(n)` loop.** -/
theorem loopClassZ2_blockLoop (hn : 3 ≤ n) (gamma : C(I, SOGroup n))
    (hgamma : gamma 0 = gamma 1) :
    loopClassZ2 (blockLoop gamma) (blockLoop_closed hgamma) =
      loopClassZ2 gamma hgamma := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  by_cases h0 : loopClassZ2 gamma hgamma = 0
  · have hconstclass :
        loopClassZ2 (ContinuousMap.const I (1 : SOGroup (k + 2))) rfl = 0 :=
      loopClassZ2_const 1
    have hcongr := loopClassZ2_blockLoop_congr hn gamma
      (ContinuousMap.const I (1 : SOGroup (k + 2))) hgamma rfl
      (by rw [h0, hconstclass])
    have hblockconst :
        blockLoop (ContinuousMap.const I (1 : SOGroup (k + 2))) =
          ContinuousMap.const I (1 : SOGroup (k + 3)) := by
      apply ContinuousMap.ext
      intro u
      change SmoothSOGauge.blockSO (1 : SOGroup (k + 2)) = 1
      exact blockSO_one
    rw [hcongr, h0, loopClassZ2_congr_fun _ rfl hblockconst,
      loopClassZ2_const]
  · have h1 : loopClassZ2 gamma hgamma = 1 := zmod_two_eq_one_of_ne_zero h0
    have hLclass :
        loopClassZ2 ((SO2AngleLoop.linear 1).frame (k + 2))
            ((SO2AngleLoop.linear 1).frame_closed (k + 2)) = 1 := by
      rw [(SO2AngleLoop.linear 1).loopClassZ2_frame hn]
      norm_num [SO2AngleLoop.linear]
    have hcongr := loopClassZ2_blockLoop_congr hn gamma
      ((SO2AngleLoop.linear 1).frame (k + 2)) hgamma
      ((SO2AngleLoop.linear 1).frame_closed (k + 2))
      (by rw [h1, hLclass])
    rw [hcongr, h1, loopClassZ2_blockLoop_frame]
    norm_num [SO2AngleLoop.linear]

end Submission
