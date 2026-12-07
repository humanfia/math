import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.MarkedUniformEnd
import Submission.Obl.relative_characteristic_wake.RepellingSideRealization
import Submission.Obl.localized_attachment_neutral_data.TenCycleOrbit

/-! The marked ray bounds supply the cyclic disks used by the neutral-cycle cover. -/

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake
open ExactIntervals

lemma traceNumerator_eq_portrait (j : Fin 10) :
    (traceNumerator j : ℤ) = portraitNumerator 371 j.val := by
  fin_cases j <;> norm_num [traceNumerator, portraitNumerator]

theorem marked_landing_ten_disk_orbit {c p : ℂ} (hc : c ∈ Mandelbar)
    (hcB : ‖c - cW‖ ≤ 1 / 100) (hp : (Tantibar c)^[10] p = p)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p)) :
    TenDiskOrbit (tenOrbit c ((Tantibar c)^[4] p)) := by
  have hper : IsPeriodicPt (Tantibar c) 10 p := hp
  intro j
  let k : Fin 10 := ⟨(j.val + 4) % 10, Nat.mod_lt _ (by decide)⟩
  have hland : Tendsto (ray (bchart c) (traceNumerator k)) atBot
      (𝓝 ((Tantibar c)^[k.val] p)) := by
    rw [traceNumerator_eq_portrait]
    exact ray_landing_orbit_of_forward 371 (tantibar_ray_of_mem hc) hl k.val
  have hb := marked_uniform_landing_mem hc hcB k hland
  have ho : tenOrbit c ((Tantibar c)^[4] p) j = (Tantibar c)^[k.val] p := by
    change (Tantibar c)^[j.val] ((Tantibar c)^[4] p) =
      (Tantibar c)^[(j.val + 4) % 10] p
    rw [hper.iterate_mod_apply, Function.iterate_add_apply]
  have hcenter : (markedCycleDisks k).center = tenCenterPoint (tenPhase j) := by
    fin_cases j <;> apply Complex.ext <;>
      norm_num [k, markedCycleDisks, RationalRayDisk.center, tenCenterPoint,
        tenPhase, tenCenterX, tenCenterY]
  have hradius : ((markedCycleDisks k).radius : ℝ) = tenRadiusValue (tenPhase j) := by
    fin_cases j <;> norm_num [k, markedCycleDisks, tenRadiusValue, tenPhase, tenRadius]
  rw [hcenter, hradius, ← ho] at hb
  exact hb

theorem marked_neutral_critical_phases
    (hcover : TenBoxCovered 9 1600 tenStartBox) {c p : ℂ} (hc : c ∈ Mandelbar)
    (hcB : ‖c - cW‖ ≤ 1 / 100) (hp : (Tantibar c)^[10] p = p)
    (hd : deriv ((Tantibar c)^[10]) p = 1)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p)) :
    ‖(Tantibar c)^[4] p‖ ≤ 3 / 40 ∧ ‖(Tantibar c)^[9] p‖ ≤ 3 / 40 := by
  have hp4 : (Tantibar c)^[10] ((Tantibar c)^[4] p) = (Tantibar c)^[4] p := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp]
  have hd4 := neutral_tenth_derivative_on_orbit hp hd 4
  have hb := ten_phase_bounds_of_cover hcover hcB hp4 hd4
    (marked_landing_ten_disk_orbit hc hcB hp hl)
  simpa only [← Function.iterate_add_apply, show (5 + 4 : ℕ) = 9 from rfl] using hb

end Submission.Obl.localized_attachment_neutral_data
