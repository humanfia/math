import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.MarkedTenOrbit
import Submission.Obl.localized_attachment_neutral_data.CriticalPairSmall
import Submission.Obl.localized_attachment_neutral_data.WideCycle
import Submission.Obl.localized_attachment_neutral_data.WideNeutralTwoCycle

/-! The odd-period bridge from the marked ray disks and analytic size bounds. -/

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake
open ExactIntervals

lemma cycleDisks_of_tenDiskOrbit {c q : ℂ} (hz : TenDiskOrbit (tenOrbit c q)) :
    CycleDisks c q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hz 1 using 1 <;> norm_num [tenOrbit, tenCenterPoint, tenRadiusValue,
      tenPhase, tenCenterX, tenCenterY, tenRadius, cW]
  · convert hz 2 using 1 <;> norm_num [tenOrbit, tenCenterPoint, tenRadiusValue,
      tenPhase, tenCenterX, tenCenterY, tenRadius, diskC2]
  · convert hz 3 using 1 <;> norm_num [tenOrbit, tenCenterPoint, tenRadiusValue,
      tenPhase, tenCenterX, tenCenterY, tenRadius, diskC3]
  · convert hz 4 using 1 <;> norm_num [tenOrbit, tenCenterPoint, tenRadiusValue,
      tenPhase, tenCenterX, tenCenterY, tenRadius, diskC4]

theorem analytic_marked_neutral_landing_fixed_five {c p : ℂ} (hc : c ∈ Mandelbar)
    (hcB : ‖c - cW‖ ≤ 1 / 100) (hp : (Tantibar c)^[10] p = p)
    (hd : deriv ((Tantibar c)^[10]) p = 1)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p)) :
    (Tantibar c)^[5] p = p := by
  let q := (Tantibar c)^[4] p
  have hq : (Tantibar c)^[10] q = q := by
    change (Tantibar c)^[10] ((Tantibar c)^[4] p) = (Tantibar c)^[4] p
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp]
  have hdq : deriv ((Tantibar c)^[10]) q = 1 :=
    neutral_tenth_derivative_on_orbit hp hd 4
  have hdisks : TenDiskOrbit (tenOrbit c q) :=
    marked_landing_ten_disk_orbit hc hcB hp hl
  have hback : (Tantibar c)^[5] ((Tantibar c)^[5] q) = q := by
    rw [← Function.iterate_add_apply]
    exact hq
  have hsmall := confined_pair_small hcB rfl hback (by rw [hdq, norm_one])
    (cycleDisks_of_tenDiskOrbit hdisks)
    (cycleDisks_of_tenDiskOrbit (tenDiskOrbit_five hq hdisks))
  have hwide := WideCycle.neutral_ten_pair_small hcB hsmall.1 hsmall.2 hq hdq
  have hfive := localized_neutral_ten_fixed_five_wide hcB hwide.1 hwide.2 hq hdq
  have h := congrArg ((Tantibar c)^[6]) hfive
  change (Tantibar c)^[6] ((Tantibar c)^[5] ((Tantibar c)^[4] p)) =
    (Tantibar c)^[6] ((Tantibar c)^[4] p) at h
  simp only [← Function.iterate_add_apply] at h
  change (Tantibar c)^[15] p = (Tantibar c)^[10] p at h
  rw [hp, show (15 : ℕ) = 5 + 10 from rfl, Function.iterate_add_apply, hp] at h
  exact h

end Submission.Obl.localized_attachment_neutral_data
