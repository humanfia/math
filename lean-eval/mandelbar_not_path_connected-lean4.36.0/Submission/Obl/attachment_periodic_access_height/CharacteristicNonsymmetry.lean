import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ReflectionRays

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Nonsymmetry of the characteristic parabolic cycle

A critical orbit on a parameter symmetry axis remains on that axis. If it
converges to the characteristic cycle, reflection fixes the whole cycle.
At its fourth point this would give four landing rays with no gap of length
at least half a turn, contrary to the quadratic portrait bound.
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.root_essential_loop_component_classification

namespace Submission.Obl.attachment_periodic_access_height

lemma rayLands_zmod_of_ray {c p : ℂ} {k : ℤ}
    (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p)) :
    RayLands (bchart c) (((k : ZMod 1023).val : ℝ) / 1023) p := by
  have hl' : Tendsto (ray (bchart c) (k % 1023)) atBot (𝓝 p) := by
    rwa [ray_emod]
  have hval : ((k : ZMod 1023).val : ℤ) = k % 1023 := by
    rw [ZMod.val_intCast]
    rfl
  have hh := rayLands_bchart_of_ray hl'
  rwa [← hval, Int.cast_natCast] at hh

def reflectionStar (i : Fin 3) : Finset (ZMod 1023) :=
  {821, 326, ((341 * (i.val : ℤ) - 821 : ℤ) : ZMod 1023),
    ((341 * (i.val : ℤ) - 326 : ℤ) : ZMod 1023)}

lemma reflectionStar_short_step (i : Fin 3) {x : ZMod 1023} (hx : x ∈ reflectionStar i) :
    ∃ y ∈ reflectionStar i, 0 < (y - x).val ∧ (y - x).val ≤ 465 := by
  fin_cases i
  · norm_num [reflectionStar] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨202, by decide, by decide, by decide⟩
    · exact ⟨697, by decide, by decide, by decide⟩
    · exact ⟨326, by decide, by decide, by decide⟩
    · exact ⟨821, by decide, by decide, by decide⟩
  · norm_num [reflectionStar] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨15, by decide, by decide, by decide⟩
    · exact ⟨543, by decide, by decide, by decide⟩
    · exact ⟨821, by decide, by decide, by decide⟩
    · exact ⟨326, by decide, by decide, by decide⟩
  · norm_num [reflectionStar] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨884, by decide, by decide, by decide⟩
    · exact ⟨356, by decide, by decide, by decide⟩
    · exact ⟨326, by decide, by decide, by decide⟩
    · exact ⟨821, by decide, by decide, by decide⟩

theorem characteristic_cycle_not_reflection_fixed {c p ω : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hcommon : CharacteristicCommonLanding c) (i : Fin 3)
    (hω : ω ^ 3 = 1)
    (hωangle : ω = rpt 0 (((341 * (i.val : ℤ) : ℤ) : ℝ) / 1023))
    (hcR : dynamicalReflection ω c = c) : dynamicalReflection ω p ≠ p := by
  intro hpR
  have hl₂ : Tendsto (ray (bchart c) 404) atBot (𝓝 p) := by
    obtain ⟨q, hq₁, hq₂⟩ := hcommon
    have he : q = p := tendsto_nhds_unique hq₁ hl
    exact he ▸ hq₂
  let q := (Tantibar c)^[4] p
  have h821 : Tendsto (ray (bchart c) 821) atBot (𝓝 q) := by
    have hh := ray_landing_orbit_of_forward 371 (tantibar_ray_of_mem hc) hl 4
    norm_num [portraitNumerator] at hh
    exact hh
  have h326 : Tendsto (ray (bchart c) 326) atBot (𝓝 q) := by
    have hh := ray_landing_orbit_of_forward 404 (tantibar_ray_of_mem hc) hl₂ 4
    norm_num [portraitNumerator] at hh
    exact hh
  have hqR : dynamicalReflection ω q = q := by
    dsimp only [q]
    rw [dynamicalReflection_iterate hω hcR, hpR]
  have h821' := reflected_ray_landing hω hωangle hcR hc h821
  have h326' := reflected_ray_landing hω hωangle hcR hc h326
  rw [hqR] at h821' h326'
  have hlands : portrait_lands (bchart c) (reflectionStar i) q := by
    intro x hx
    simp only [reflectionStar, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa only [Int.cast_ofNat] using rayLands_zmod_of_ray h821
    · simpa only [Int.cast_ofNat] using rayLands_zmod_of_ray h326
    · exact rayLands_zmod_of_ray h821'
    · exact rayLands_zmod_of_ray h326'
  obtain ⟨r, hr, hlr⟩ := (bchart_bottcher hc).ray_lands 821
  have hrq : r = q := tendsto_nhds_unique hlr h821
  have hq0 : q ≠ 0 := hrq ▸ periodic_ray_landing_ne_zero hc hlr hr
  obtain ⟨x, hx, hlong⟩ := landing_star_has_long_gap hc hlands (by simp [reflectionStar]) hq0
  obtain ⟨y, hy, hxy0, hxy⟩ := reflectionStar_short_step i hx
  have hin : inOpenArc x (gap (reflectionStar i) x) y := ⟨hxy0, by omega⟩
  exact (not_mem_of_inOpenArc hx hin) hy

theorem characteristic_nonsymmetric_of_critical_limit {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hcommon : CharacteristicCommonLanding c)
    (ht : ∃ j : ℕ, Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop
      (𝓝 ((Tantibar c)^[j] p))) : (c ^ 3).im ≠ 0 := by
  intro hs
  obtain ⟨i, ω, hω, hωangle, hcR⟩ := exists_axis_reflection hs
  obtain ⟨j, ht⟩ := ht
  have hp5 := (characteristic_common_iff_five hc hl).mp hcommon
  have hphase := critical_limit_fixed_by_reflection hω hcR ht
  have hpR := cycle_fixed_by_reflection hω hcR hp5 hphase
  exact characteristic_cycle_not_reflection_fixed hc hl hcommon i hω hωangle hcR hpR

end Submission.Obl.attachment_periodic_access_height
