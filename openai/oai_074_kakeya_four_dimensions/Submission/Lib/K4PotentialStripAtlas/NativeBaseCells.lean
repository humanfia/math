/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/NativeBaseCells.lean.
   Original-law source/state export; earlier provenance retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.PacketBaseDiameter

namespace Submission.Lib.K4PotentialStripAtlas.NativeBaseCells
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory
open Submission.Lib.K4ChartLifting

noncomputable section

def obsCode (F : Frame) (h : ℝ) (o : Observation) : Fin 3 → ℤ :=
  fun j => ⌊F.obsBase o.1 j / h⌋

theorem measurable_obsCode (F : Frame) (h : ℝ) : Measurable (obsCode F h) := by
  apply measurable_pi_iff.mpr
  intro j
  unfold obsCode
  have hm : Measurable (fun o : Observation => F.obsBase o.1) :=
    F.measurable_obsBase.comp measurable_fst
  fun_prop

theorem baseAt_observed (F : Frame) (Bh ah : ℝ) (x : Event) :
    (fun j => F.obsBase (observe Bh ah x).1 j) = PacketBaseDiameter.baseAt F x.1 x.2 := by
  funext j
  fin_cases j <;> simp [Frame.obsBase, PacketBaseDiameter.baseAt, observe,
    Narrowing.packetPosition, point, Submission.Lib.K4XInterface.gy,
    Submission.Lib.K4XInterface.gx] <;> ring

/-- The native base cell is read from the ORIGINAL observation. Refining
these cells changes no conditional share cutoff or original density law. -/
theorem obsCode_eq_actual (F : Frame) (h Bh ah : ℝ) (x : Event) :
    obsCode F h (observe Bh ah x) =
      fun j => ⌊PacketBaseDiameter.baseAt F x.1 x.2 j / h⌋ := by
  unfold obsCode
  funext j
  rw [congrFun (baseAt_observed F Bh ah x) j]

/-- Equal native base codes bound all actual normalized base-coordinate
errors by one mesh step, independently of the number of occupied cells. -/
theorem nativeBase_near_of_code_eq (F : Frame) (h : ℝ) (hq : F.q ≠ 0) (hh : 0 < h)
    (Bh ah : ℝ) (x y : Event)
    (he : obsCode F h (observe Bh ah x) = obsCode F h (observe Bh ah y)) :
    ∀ j, |TrajectoryPlaneTemplates.nativeBase F x.1 ((x.2 - F.t₀) / F.q) j -
      TrajectoryPlaneTemplates.nativeBase F y.1 ((y.2 - F.t₀) / F.q) j| ≤ h := by
  rw [obsCode_eq_actual, obsCode_eq_actual] at he
  rw [PacketBaseDiameter.nativeBase_eq_baseAt F hq,
    PacketBaseDiameter.nativeBase_eq_baseAt F hq]
  intro j
  have hj := congrFun he j
  have hd := Int.abs_sub_lt_one_of_floor_eq_floor hj
  rw [← sub_div, abs_div, abs_of_pos hh] at hd
  simpa only [one_mul] using ((div_lt_iff₀ hh).mp hd).le

end

end Submission.Lib.K4PotentialStripAtlas.NativeBaseCells
