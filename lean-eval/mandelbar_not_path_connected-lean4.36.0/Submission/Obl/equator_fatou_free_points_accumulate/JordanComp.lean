import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.Fatou

/-!
# Every Fatou component is a Jordan domain

Given that every point of `interior K` is eventually mapped into the characteristic
component, each Fatou component is a component of an iterated preimage of that simply
connected component, hence simply connected, hence (barrier theorem) a Jordan domain.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- The characteristic Fatou component is simply connected and is not the whole plane. -/
lemma jc_char_simplyConnected {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    IsSimplyConnected (fcomp c c) ∧ fcomp c c ≠ univ := by
  obtain ⟨U, hUeq, hcU, hUo, hUc, hUb, hzU, hmap⟩ :=
    Submission.parabolic_characteristic_component_properties c z hinj hfix hper hd hd2 ht
  have hU' : U = connectedComponentIn (interior
      (Submission.Obl.parabolic_characteristic_component_properties.basin
        (Submission.Obl.parabolic_characteristic_component_properties.returnMap c) z)) c := by
    simpa only [Submission.Obl.parabolic_characteristic_component_properties.basin_returnMap]
      using hUeq
  have hne : U ≠ univ := fun h => NormedSpace.unbounded_univ ℂ ℂ (h ▸ hUb)
  have hsc : IsSimplyConnected U :=
    Submission.Obl.characteristic_basin_antiquadratic_cover.characteristic_basin_simplyConnected
      hfix hd hd2 hU' hcU hUo hUc hne hzU hmap
  have hUK : U = fcomp c c :=
    Submission.Obl.parabolic_basin_jordan_boundary.basin_component_eq_filledJulia_component
      hU' hcU
  rw [← hUK]
  exact ⟨hsc, hne⟩

/-- A Fatou component whose iterate lands in the characteristic component is a component of
the iterated preimage of the characteristic component. -/
lemma jc_fcomp_eq_preimage_component {c v : ℂ} (hv : v ∈ interior (filledJulia c)) {m : ℕ}
    (hm : (Tantibar c)^[m] v ∈ fcomp c c) :
    fcomp c v = connectedComponentIn (((Tantibar c)^[m]) ⁻¹' fcomp c c) v := by
  apply subset_antisymm
  · apply (isPreconnected_fcomp c v).subset_connectedComponentIn (mem_fcomp hv)
    intro u hu
    have h1 := mapsTo_fcomp c hv m hu
    rw [fcomp_eq_of_mem hm] at h1
    exact h1
  · apply connectedComponentIn_mono
    intro u hu
    have h1 : (Tantibar c)^[m] u ∈ interior (filledJulia c) := fcomp_subset_interior c c hu
    exact (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff
      c u m).mp h1

theorem fcomp_jordan {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hclass : ∀ w ∈ interior (filledJulia c), ∃ m : ℕ, (Tantibar c)^[m] w ∈ fcomp c c)
    {v : ℂ} (hv : v ∈ interior (filledJulia c)) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ = frontier (fcomp c v) := by
  obtain ⟨m, hm⟩ := hclass v hv
  obtain ⟨hsc1, hne1⟩ := jc_char_simplyConnected hinj hfix hper hd hd2 ht
  have hVsc : IsSimplyConnected (fcomp c v) := by
    rw [jc_fcomp_eq_preimage_component hv hm]
    exact Submission.Obl.characteristic_basin_antiquadratic_cover.simplyConnected_iterated_preimage_component
      (isOpen_fcomp c c) hsc1 hne1 m v hm
  obtain ⟨hJpre, hJulc⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.julia_frontier_ulc hinj hfix hper hd hd2 ht
  have hVo : IsOpen (fcomp c v) := isOpen_fcomp c v
  have hVc : IsConnected (fcomp c v) := ⟨⟨v, mem_fcomp hv⟩, isPreconnected_fcomp c v⟩
  have hKc : IsClosed (filledJulia c) :=
    Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c
  have hKcpt : IsCompact (filledJulia c) :=
    Submission.Obl.parabolic_basin_jordan_boundary.isCompact_filledJulia c
  have hVb : Bornology.IsBounded (fcomp c v) := hKcpt.isBounded.subset (fcomp_subset c v)
  have hJK : frontier (filledJulia c) ⊆ filledJulia c := hKc.frontier_subset
  have hJc : IsCompact (frontier (filledJulia c)) :=
    hKcpt.of_isClosed_subset isClosed_frontier hJK
  have hfr : frontier (fcomp c v) ⊆ frontier (filledJulia c) :=
    (Submission.Obl.parabolic_basin_jordan_boundary.frontier_connectedComponentIn_subset_frontier
      isOpen_interior v).trans frontier_interior_subset
  have hVJ : Disjoint (fcomp c v) (frontier (filledJulia c)) := by
    rw [Set.disjoint_left]
    intro w hwV hwJ
    exact hwJ.2 (fcomp_subset_interior c v hwV)
  have hAunb : ¬ Bornology.IsBounded (filledJulia c)ᶜ := by
    intro hb
    apply NormedSpace.unbounded_univ ℂ ℂ
    rw [← Set.union_compl_self (filledJulia c)]
    exact hKcpt.isBounded.union hb
  have hAV : Disjoint (filledJulia c)ᶜ (closure (fcomp c v)) :=
    Set.disjoint_left.mpr fun w hw hwV => hw (closure_fcomp_subset c v hwV)
  have hfrA : frontier (fcomp c v) ⊆ closure (filledJulia c)ᶜ := by
    intro w hw
    have h1 := hfr hw
    rw [frontier_eq_closure_inter_closure] at h1
    exact h1.2
  exact Submission.Obl.parabolic_basin_jordan_boundary.jordan_frontier_of_barrier hVo hVc hVb
    hVsc hJc hJpre hfr hVJ hJulc
    (Submission.Obl.parabolic_basin_jordan_boundary.isConnected_compl_filledJulia c).isPreconnected
    hAunb hAV hfrA

end Submission.Obl.equator_fatou_free_points_accumulate
