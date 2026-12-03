import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PlankFormats
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GroupFormats
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasClock

/-!
# Literal formatted assignments of the actual class plank family

Assignments intersect the original atlas assignment, its own intercept code and the
whole geometric plank priority. Incidences intersect only the old formatted incidences
with that trajectory assignment. Arbitrary source cuts add no format conditions.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4XInterface
open Submission.Lib.K4ChartLifting (Frame Trajectory)
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence fmt_interceptCode)

noncomputable section

def nativePlankStart (F : Frame) (l : Trajectory) : Plane := gy (F.normTraj l) 0
def nativePlankSpeed (F : Frame) (l : Trajectory) : Plane := gv (F.normTraj l)

theorem measurable_nativePlankStart (F : Frame) : Measurable (nativePlankStart F) := by
  have hf := Submission.Lib.K4ChartLifting.ChartSystem.measurable_normTraj F
  have hraw : Measurable (fun l : Trajectory => gy l 0) := by
    unfold gy gx
    apply (WithLp.measurable_toLp 2 _).comp
    apply Measurable.of_eval
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  exact hraw.comp hf

theorem measurable_nativePlankSpeed (F : Frame) : Measurable (nativePlankSpeed F) := by
  have hf := Submission.Lib.K4ChartLifting.ChartSystem.measurable_normTraj F
  have hraw : Measurable (gv : Trajectory → Plane) := by
    unfold gv
    apply (WithLp.measurable_toLp 2 _).comp
    apply Measurable.of_eval
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  exact hraw.comp hf

theorem nativePlankTrace (F : Frame) (l : Trajectory) (t : ℝ) :
    gy (F.normTraj l) t = nativePlankStart F l + t • nativePlankSpeed F l := by
  ext i
  fin_cases i <;> simp [nativePlankStart, nativePlankSpeed, gy, gx, gv]

def plankClassAssignment {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (width : ℝ) (code : ℤ) (F : Frame) {D C : ℕ}
    (q : Fin C → PhysicalPlank D) (j : Fin C) : Set Trajectory :=
  (a.assigned v ∩ {l | a.interceptCode v width l = code}) ∩
    firstAssignment (fun i => (q i).fitSet (nativePlankStart F) (nativePlankSpeed F)) j

def plankClassIncidences {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (width : ℝ) (code : ℤ) (F : Frame) {D C : ℕ}
    (q : Fin C → PhysicalPlank D) (j : Fin C) : Set Incidence :=
  a.counted v ∩ Prod.fst ⁻¹' plankClassAssignment a v width code F q j

section Actual

variable {W m : ℕ} {p : OriginalPath W} {Nk L : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {s : ℕ → ℝ}
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν Ev B m s Ξ Mf Df 2 α e H)

include ha in
theorem measurableSet_plankClassAssignment (v : Fin a.n) (width : ℝ) (code : ℤ)
    (F : Frame) {D C : ℕ} (q : Fin C → PhysicalPlank D) (j : Fin C) :
    MeasurableSet (plankClassAssignment a v width code F q j) := by
  exact ((ha.assigned_measurable v).inter
    ((a.interceptCode_measurable v width) (measurableSet_singleton code))).inter
      (measurableSet_firstAssignment _ (fun i => measurableSet_fullTracePlank _ _
        (measurable_nativePlankStart F) (measurable_nativePlankSpeed F) _ _ _ _ _ _) j)

include ha in
theorem measurableSet_plankClassIncidences (v : Fin a.n) (width : ℝ) (code : ℤ)
    (F : Frame) {D C : ℕ} (q : Fin C → PhysicalPlank D) (j : Fin C) :
    MeasurableSet (plankClassIncidences a v width code F q j) :=
  (ha.counted_measurable v).inter
    ((measurableSet_plankClassAssignment ha v width code F q j).preimage measurable_fst)

include ha in
/-- The actual whole priorities have fixed degree and an explicit atom budget. -/
theorem formatted_plank_class (v : Fin a.n) {width : ℝ} (hw : 0 < width) (code : ℤ)
    (F : Frame) {D C : ℕ} (q : Fin C → PhysicalPlank D) (j : Fin C) (copy : ℕ) :
    gfmt 6 (Nk ^ Mf + 2 + 16 * (C : ℝ)) (max Df 2)
        {x | (copy, x) ∈ plankClassAssignment a v width code F q j} ∧
      gfmt 7 (2 * Nk ^ Mf + 2 + 16 * (C : ℝ)) (max Df 2)
        {x : Fin 7 → ℝ |
          ((copy, fun i : Fin 6 => x i.castSucc), x 6) ∈ plankClassIncidences a v width code F q j} := by
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hc := hv.2.1
  have hfmt := hc.2.2.2.2.2.2.2.2.1 copy
  have hcode := fmt_interceptCode a v hc.2.2.2.2.1 hv.2.2.2.2.2.2.1 hw code copy
  have hpri := native_plank_priority_format F q j copy
  have hassign : gfmt 6 (Nk ^ Mf + 2 + 16 * (C : ℝ)) (max Df 2)
      {x | (copy, x) ∈ plankClassAssignment a v width code F q j} := by
    have hh := gfmt_inter (gfmt_inter hfmt.1 hcode) hpri
    have hdegree : max (max Df 2) 1 = max Df 2 := by omega
    convert hh using 1
    · exact hdegree.symm
    · ext x
      rfl
  refine ⟨hassign, ?_⟩
  have hinc := incidence_format_of_trajectory_format _ copy hassign
  have hh := gfmt_inter hfmt.2 hinc
  have hdegree : max Df (max Df 2) = max Df 2 := by omega
  convert hh using 1
  · ring
  · exact hdegree.symm
  · ext x
    rfl

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
