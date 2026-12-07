import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CyclicTrapping
import Submission.Obl.localized_attachment_neutral_data.ParameterRayGrid
import Submission.Obl.relative_characteristic_wake.RayCycleLanding
import Submission.Obl.relative_characteristic_wake.CycleMultiplier
import Submission.Obl.attachment_periodic_access_height.CycleBounds
import Submission.Obl.relative_characteristic_wake.CharacteristicOddPeriod

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data

/-!
# Dynamical conclusions from a certified cycle of disks

A finite dyadic ray band and ten sphere inequalities confine all ten landing
points. Lower bounds for the disk norms then certify repulsion; a disjoint pair
of opposite phases instead excludes common landing of the characteristic rays.
The statements use geometric centers and radii, independently of any interval
arithmetic data representation.
-/

open Complex Set Filter Topology Metric Function
open scoped BigOperators
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high
namespace CycleTrapping

lemma traceNumerator_eq_portraitNumerator (j : Fin 10) :
    (traceNumerator j : ℤ) = portraitNumerator 371 j.val := by
  fin_cases j <;> norm_num [traceNumerator, portraitNumerator]

/-- A certified dyadic band and cyclic sphere separation trap the whole tails. -/
theorem trace_tail_mem_disks {c : ℂ} (hc : c ∈ Mandelbar)
    {v : Fin 10 → ℂ} {r : Fin 10 → ℝ} {a : ℝ} (ha : 0 < a)
    (hboundary : ∀ j w, dist w (v j) = r j →
      r (traceNext j) < dist (Tantibar c w) (v (traceNext j)))
    (hband : ∀ j u, u ∈ Icc a (2 * a) → dist (bpt c u (traceAngle j)) (v j) < r j) :
    ∀ j u, 0 < u → u ≤ 2 * a → dist (bpt c u (traceAngle j)) (v j) < r j := by
  exact cyclic_radial_curves_trapped ha (fun j => continuousOn_bpt_pot hc (traceAngle j))
    (fun j u hu => parameter_trace_forward hc hu j) hboundary hband

/-- The orbit of the `371/1023` landing point belongs to the certified disks. -/
theorem landing_mem_disks {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    {v : Fin 10 → ℂ} {r : Fin 10 → ℝ} {a : ℝ} (ha : 0 < a)
    (hboundary : ∀ j w, dist w (v j) = r j →
      r (traceNext j) < dist (Tantibar c w) (v (traceNext j)))
    (hband : ∀ j u, u ∈ Icc a (2 * a) → dist (bpt c u (traceAngle j)) (v j) < r j) :
    ∀ j : Fin 10, dist ((Tantibar c)^[j.val] p) (v j) ≤ r j := by
  have htail := trace_tail_mem_disks hc ha hboundary hband
  have hforward (k : ℤ) (s : ℝ) :
      Tantibar c (ray (bchart c) k s) = ray (bchart c) (-2 * k) (s + 1 / 10) := by
    apply tantibar_ray
    rw [(mem_mandelbar_iff_green c).mp hc]
    positivity
  intro j
  have hlj := ray_landing_orbit_of_forward 371 hforward hl j.val
  have hjb : Tendsto (fun u => bpt c u (traceAngle j)) (𝓝[>] 0)
      (𝓝 ((Tantibar c)^[j.val] p)) := by
    have hh := tendsto_bpt_of_ray hlj
    rw [← traceNumerator_eq_portraitNumerator j] at hh
    simpa only [traceAngle, Int.cast_natCast] using hh
  have hp := isClosed_closedBall.mem_of_tendsto hjb (by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 2 * a by positivity))] with u hu hu2
    exact (htail j u hu hu2.le).le)
  exact hp

/-- The elementary multiplier estimate used after trapping the landing orbit. -/
theorem repelling_of_orbit_disks {c p : ℂ} {v : Fin 10 → ℂ} {r l : Fin 10 → ℝ}
    (hdisks : ∀ j : Fin 10, dist ((Tantibar c)^[j.val] p) (v j) ≤ r j)
    (hl0 : ∀ j, 0 ≤ l j) (hlr : ∀ j, l j ≤ ‖v j‖ - r j)
    (hprod : 1 < 1024 * ∏ j : Fin 10, l j) :
    1 < ‖deriv ((Tantibar c)^[10]) p‖ := by
  have hlb (j : Fin 10) : l j ≤ ‖(Tantibar c)^[j.val] p‖ := by
    have hnorm := norm_sub_norm_le (v j) ((Tantibar c)^[j.val] p)
    rw [norm_sub_rev, ← dist_eq_norm] at hnorm
    linarith [hlr j, hdisks j]
  have hle : (∏ j : Fin 10, l j) ≤ ∏ j : Fin 10, ‖(Tantibar c)^[j.val] p‖ :=
    Finset.prod_le_prod₀ (fun j _ => hl0 j) (fun j _ => hlb j)
  have heq : ‖deriv ((Tantibar c)^[10]) p‖ =
      1024 * ∏ j : Fin 10, ‖(Tantibar c)^[j.val] p‖ := by
    rw [Submission.Obl.attachment_periodic_access_height.norm_deriv_iterate_ten_eq_prod, ← Fin.prod_univ_eq_prod_range,
      Finset.prod_mul_distrib]
    norm_num
  rw [heq]
  exact hprod.trans_le (mul_le_mul_of_nonneg_left hle (by norm_num))

/-- A finite trace certificate with a multiplier lower bound certifies a
repelling characteristic landing point. -/
theorem landing_repelling {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    {v : Fin 10 → ℂ} {r l : Fin 10 → ℝ} {a : ℝ} (ha : 0 < a)
    (hboundary : ∀ j w, dist w (v j) = r j →
      r (traceNext j) < dist (Tantibar c w) (v (traceNext j)))
    (hband : ∀ j u, u ∈ Icc a (2 * a) → dist (bpt c u (traceAngle j)) (v j) < r j)
    (hl0 : ∀ j, 0 ≤ l j) (hlr : ∀ j, l j ≤ ‖v j‖ - r j)
    (hprod : 1 < 1024 * ∏ j : Fin 10, l j) :
    1 < ‖deriv ((Tantibar c)^[10]) p‖ :=
  repelling_of_orbit_disks (landing_mem_disks hc hl ha hboundary hband) hl0 hlr hprod

/-- Disjoint disks for two phases separated by five iterates exclude common
landing of the two characteristic rays. -/
theorem not_common_of_disjoint_disks {c : ℂ} (hc : c ∈ Mandelbar)
    {v : Fin 10 → ℂ} {r : Fin 10 → ℝ} {a : ℝ} (ha : 0 < a)
    (hboundary : ∀ j w, dist w (v j) = r j →
      r (traceNext j) < dist (Tantibar c w) (v (traceNext j)))
    (hband : ∀ j u, u ∈ Icc a (2 * a) → dist (bpt c u (traceAngle j)) (v j) < r j)
    (hsep : ∃ j : Fin 5,
      r ⟨j.val, by omega⟩ + r ⟨j.val + 5, by omega⟩ <
        dist (v ⟨j.val, by omega⟩) (v ⟨j.val + 5, by omega⟩)) :
    ¬ CharacteristicCommonLanding c := by
  intro hcommon
  obtain ⟨p, hp, hl⟩ := (bchart_bottcher hc).ray_lands 371
  have hp5 := (characteristic_common_iff_five hc hl).mp hcommon
  have hdisks := landing_mem_disks hc hl ha hboundary hband
  obtain ⟨j, hj⟩ := hsep
  have h1 := hdisks ⟨j.val, by omega⟩
  have h2 := hdisks ⟨j.val + 5, by omega⟩
  simp only [Function.iterate_add_apply, hp5] at h2
  have htri := dist_triangle (v ⟨j.val, by omega⟩)
    ((Tantibar c)^[j.val] p) (v ⟨j.val + 5, by omega⟩)
  rw [dist_comm (v ⟨j.val, by omega⟩) ((Tantibar c)^[j.val] p)] at htri
  linarith

end CycleTrapping
end Submission.Obl.characteristic_ray_cover_first_quadrant_high
