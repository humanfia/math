import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.PostcriticalRepelling
import Submission.Obl.simple_parabolic_five_component_gate.Assembly

/-! For an attracting fifth-return cycle the whole postcritical closure lies
in the interior of the filled Julia set, so all periodic ray landings repel. -/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

open Submission.Obl.parabolic_basin_jordan_boundary

lemma mem_filledJulia_of_fifth_limit {c z w : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] w) atTop (𝓝 z)) :
    w ∈ filledJulia c := by
  apply mem_filledJulia_of_mem_basin (z := z)
  rw [Submission.Obl.parabolic_characteristic_component_properties.basin_returnMap]
  change Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)
  have htwo : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num : 0 < 2)) tendsto_id
  convert ht.comp htwo using 1
  ext n
  simp only [Function.comp_apply]
  congr 1
  ring

lemma attracting_five_mem_interior_filledJulia {c p : ℂ}
    (hp : (Tantibar c)^[5] p = p) (hatt : ‖deriv ((Tantibar c)^[10]) p‖ < 1) :
    p ∈ interior (filledJulia c) := by
  obtain ⟨s, hs, _, htrap⟩ :=
    Submission.Obl.simple_parabolic_five_component_gate.attracting_trap hp hatt
      (by norm_num : (0 : ℝ) < 1)
  obtain ⟨_, q, _, _, _, hlim⟩ := mem_of_mem_nhds htrap
  refine mem_interior.mpr ⟨ball p s, ?_, isOpen_ball, mem_ball_self hs⟩
  intro w hw
  apply mem_filledJulia_of_fifth_limit (z := q)
  simpa only [Function.iterate_mul] using hlim w (ball_subset_closedBall hw)

theorem closure_criticalTail_subset_interior_of_attracting {c p : ℂ}
    (hp : (Tantibar c)^[5] p = p) (hatt : ‖deriv ((Tantibar c)^[10]) p‖ < 1) :
    closure (criticalTail c) ⊆ interior (filledJulia c) := by
  have hpK := attracting_five_mem_interior_filledJulia hp hatt
  obtain ⟨j, _, ht⟩ :=
    Submission.Obl.simple_parabolic_five_component_gate.critical_orbit_tendsto_of_attracting hp hatt
  have hjK := mapsTo_interior_filledJulia c j hpK
  obtain ⟨n, hn⟩ := (ht.eventually (isOpen_interior.mem_nhds hjK)).exists
  have h0K : (0 : ℂ) ∈ interior (filledJulia c) :=
    (iterate_mem_interior_filledJulia_iff c 0 (5 * n)).mp hn
  have hcK : c ∈ interior (filledJulia c) := by
    have hh := mapsTo_interior_filledJulia c 1 h0K
    simpa only [Function.iterate_one, Tantibar, map_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_add] using hh
  have hcLim : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop
      (𝓝 (Tantibar c ((Tantibar c)^[j] p))) := by
    have hh := (Submission.Obl.parabolic_basin_jordan_boundary.continuous_tantibar c).continuousAt.tendsto.comp ht
    convert hh using 1
    ext n
    simp only [Function.comp_apply]
    have hh' := (Function.Commute.iterate_self (Tantibar c) (5 * n)) 0
    simpa only [Tantibar, map_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] using hh'
  rw [closure_criticalTail hcLim]
  rintro w (hw | ⟨i, rfl⟩)
  · obtain ⟨k, rfl⟩ := hw
    exact mapsTo_interior_filledJulia c k hcK
  · have hphase : Tantibar c ((Tantibar c)^[j] p) ∈ interior (filledJulia c) :=
      mapsTo_interior_filledJulia c 1 hjK
    exact mapsTo_interior_filledJulia c i.val hphase

theorem periodic_ray_repelling_of_attracting_five {c p p₀ : ℂ} {k : ℤ}
    (hc : c ∈ Mandelbar) (hp₀ : (Tantibar c)^[5] p₀ = p₀)
    (hatt : ‖deriv ((Tantibar c)^[10]) p₀‖ < 1)
    (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p)) (hp : (Tantibar c)^[10] p = p) :
    1 < ‖deriv ((Tantibar c)^[10]) p‖ := by
  apply periodic_ray_repelling_of_postcritical_avoidance hc hl hp
  intro hP
  have hpint := closure_criticalTail_subset_interior_of_attracting hp₀ hatt hP
  have hJ := ray_landing_mem_closure_escape hc hl
  rw [closure_compl] at hJ
  exact hJ hpint

end Submission.Obl.attachment_periodic_access_height
