import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeOriginalFrames
import Submission.Lib.K4ChartLifting.Mass

/-! Actual original incidence floors from the unchanged clock and original prior. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath Incidence nativeClockEncoding originalClockStart originalClockLength originalClockLength_pos)
open scoped ENNReal

noncomputable section
set_option autoImplicit false

theorem clocked_original_mass {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (μ ν : Measure Trajectory) [SFinite ν] (hμ : μ ≤ ν)
    (E : Set Incidence) (hE : MeasurableSet E) :
    ENNReal.ofReal (originalClockLength p b) * (μ.prod volume) E ≤
      (ν.prod volume) (nativeClockEncoding p b ⁻¹' E) := by
  have hh := Submission.Lib.K4ChartLifting.prod_lift_apply ν id measurable_id univ MeasurableSet.univ
    (originalClockStart p b) (originalClockLength p b) (originalClockLength_pos p b) E hE
  have heq : {z : Incidence | z.1 ∈ (univ : Set Trajectory) ∧
      (id z.1,(z.2-originalClockStart p b)/originalClockLength p b) ∈ E} =
      nativeClockEncoding p b ⁻¹' E := by ext z; simp only [mem_setOf_eq,mem_univ,true_and,id_eq]; rfl
  rw [heq,Measure.restrict_univ,Measure.map_id] at hh
  exact (mul_le_mul' le_rfl ((Measure.prod_mono hμ le_rfl) E)).trans_eq hh.symm

theorem clocked_original_real_floor {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (μ ν : Measure Trajectory) [SFinite ν] (hμ : μ ≤ ν)
    (E : Set Incidence) (hE : MeasurableSet E) {c : ℝ} (hc : c ≤ (μ.prod volume).real E) :
    ENNReal.ofReal (originalClockLength p b * c) ≤
      (ν.prod volume) (nativeClockEncoding p b ⁻¹' E) := by
  rw [ENNReal.ofReal_mul (originalClockLength_pos p b).le]
  apply (mul_le_mul' le_rfl ?_).trans (clocked_original_mass p b μ ν hμ E hE)
  exact (ENNReal.ofReal_le_ofReal hc).trans ENNReal.ofReal_toReal_le

theorem clocked_original_sum_floor {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    {ι : Type*} [Fintype ι] (μ ν : Measure Trajectory) [SFinite ν] (hμ : μ ≤ ν)
    (E : ι → Set Incidence) (hE : ∀ i, MeasurableSet (E i)) {c : ℝ}
    (hc : c ≤ ∑ i, (μ.prod volume).real (E i)) :
    ENNReal.ofReal (originalClockLength p b * c) ≤
      ∑ i, (ν.prod volume) (nativeClockEncoding p b ⁻¹' E i) := by
  rw [ENNReal.ofReal_mul (originalClockLength_pos p b).le]
  calc _ ≤ ENNReal.ofReal (originalClockLength p b) *
           ENNReal.ofReal (∑ i, (μ.prod volume).real (E i)) :=
         mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hc)
       _ = ∑ i, ENNReal.ofReal (originalClockLength p b) *
           ENNReal.ofReal ((μ.prod volume).real (E i)) := by
         have hs : ENNReal.ofReal (∑ i, (μ.prod volume).real (E i)) =
             ∑ i, ENNReal.ofReal ((μ.prod volume).real (E i)) :=
           ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ (μ.prod volume).real (E i) from ENNReal.toReal_nonneg)
         rw [hs,Finset.mul_sum]
       _ ≤ _ := Finset.sum_le_sum (fun i _ => by
         simpa only [ENNReal.ofReal_mul (originalClockLength_pos p b).le] using
           clocked_original_real_floor p b μ ν hμ (E i) (hE i) le_rfl)

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
