import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.Classify
import Submission.Obl.characteristic_basin_antiquadratic_cover

/-!
# Every point of `interior K` eventually enters the characteristic component

An orbit converging to a point of the cycle is moved, by a suitable iterate of `f`, to an orbit
converging to `z`; it never lands on `z` (which is not interior), so the absorbing petal of
`characteristic_basin_antiquadratic_cover.reciprocal_halfplane_petal` captures it, and that
petal lies in the characteristic component.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- A point of `interior K` whose even orbit converges to `z` has an even iterate in the
characteristic component. -/
lemma cp_absorb {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {w : ℂ} (hw : w ∈ interior (filledJulia c))
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)) :
    ∃ n : ℕ, (Tantibar c)^[10 * n] w ∈ fcomp c c := by
  obtain ⟨a, s, e, R1, C, ha, hg⟩ :=
    Submission.Obl.marked_parabolic_fatou_reflection.exists_normalized_infinity hfix hd hd2
  obtain ⟨K, R, hgood⟩ := hg.exists_good
  obtain ⟨P, hPo, hPsc, hPm, hPt, hPa⟩ :=
    Submission.Obl.characteristic_basin_antiquadratic_cover.reciprocal_halfplane_petal
      ha hfix (fun _ => rfl) (hgood R le_rfl)
  have hF : (fun w => (Tantibar c)^[5] ((Tantibar c)^[5] w)) =
      Submission.Obl.parabolic_characteristic_component_properties.returnMap c := by
    funext w
    rfl
  rw [hF] at hPm hPt hPa
  obtain ⟨U, hUeq, hcU, hUo, hUc, hUb, hzU, hmap⟩ :=
    Submission.parabolic_characteristic_component_properties c z hinj hfix hper hd hd2 ht
  have hUs : U ⊆ {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)} := by
    rw [hUeq]
    exact (connectedComponentIn_subset _ _).trans interior_subset
  have hmap' : MapsTo (Submission.Obl.parabolic_characteristic_component_properties.returnMap c)
      U U := hmap
  have habs : ∀ u ∈ U, ∃ n : ℕ,
      (Submission.Obl.parabolic_characteristic_component_properties.returnMap c)^[n] u ∈ P := by
    intro u hu
    apply hPa u
    · simpa only [Submission.Obl.parabolic_characteristic_component_properties.returnMap_iterate,
        Set.mem_ofPred_eq] using hUs hu
    · intro n
      rw [Submission.Obl.parabolic_characteristic_component_properties.returnMap_iterate]
      exact Submission.Obl.marked_parabolic_fatou_reflection.basin_orbit_ne hUo hzU hmap hu n
  have hPU : P ⊆ U := by
    apply Submission.Obl.marked_parabolic_fatou_reflection.petal_subset_component hUeq hPo
      hPsc.isPathConnected.isConnected.isPreconnected
    · intro u hu
      simpa only [Submission.Obl.parabolic_characteristic_component_properties.returnMap_iterate]
        using hPt u hu
    · obtain ⟨n, hn⟩ := habs c hcU
      exact ⟨_, hn, hmap'.iterate n hcU⟩
  have hUK : U = fcomp c c := by
    rw [hUeq]
    exact basin_component_eq_fcomp hinj hfix hper hd hd2 ht
  have hne : ∀ n : ℕ,
      (Submission.Obl.parabolic_characteristic_component_properties.returnMap c)^[n] w ≠ z := by
    intro n he
    have h1 := iterate_mem_interior hw (10 * n)
    rw [← Submission.Obl.parabolic_characteristic_component_properties.returnMap_iterate, he,
      ← filledSet_eq_filledJulia] at h1
    exact parabolic_not_mem_interior_filledSet hfix hd hd2 h1
  obtain ⟨n, hn⟩ := hPa w
    (by simpa only [Submission.Obl.parabolic_characteristic_component_properties.returnMap_iterate]
      using hconv) hne
  refine ⟨n, ?_⟩
  rw [← hUK, ← Submission.Obl.parabolic_characteristic_component_properties.returnMap_iterate]
  exact hPU hn

/-- Every point of `interior K` is eventually mapped into the characteristic component. -/
theorem interior_eventually_mem_char {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {w : ℂ} (hw : w ∈ interior (filledJulia c)) :
    ∃ m : ℕ, (Tantibar c)^[m] w ∈ fcomp c c := by
  obtain ⟨j, hj, hjt⟩ := interior_tendsto_cycle hinj hfix hper hd hd2 ht hw
  have hsj : (Tantibar c)^[5 - j] ((Tantibar c)^[j] z) = z := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hj.le, hfix]
  have hcont : Continuous ((Tantibar c)^[5 - j]) :=
    (Submission.Obl.parabolic_characteristic_component_properties.continuous_tantibar c).iterate
      (5 - j)
  have hconv : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] ((Tantibar c)^[5 - j] w)) atTop
      (𝓝 z) := by
    have h1 := (hcont.tendsto _).comp hjt
    rw [hsj] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, ← iterate_add_apply, Nat.add_comm]
  obtain ⟨n, hn⟩ := cp_absorb hinj hfix hper hd hd2 ht (iterate_mem_interior hw (5 - j)) hconv
  refine ⟨10 * n + (5 - j), ?_⟩
  rw [iterate_add_apply]
  exact hn

end Submission.Obl.equator_fatou_free_points_accumulate
