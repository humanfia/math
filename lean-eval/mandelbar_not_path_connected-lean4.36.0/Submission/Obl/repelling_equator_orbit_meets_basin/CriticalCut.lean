import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.BasinCrossing
import Submission.Obl.repelling_equator_orbit_meets_basin.SmoothCurves
import Submission.Obl.parabolic_basin_jordan_boundary.Postcritical

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary
open normalized_fatou_coordinates_five marked_parabolic_fatou_reflection

lemma reciprocal_petal_preconnected {a z s : ℂ} {R : ℝ} (ha : a ≠ 0)
    (hR : rho (-s) < R) :
    IsPreconnected {w : ℂ | w ≠ z ∧ R < rho (coord a z s w)} := by
  have hne : ∀ u ∈ petal R, u + s ≠ 0 := by
    intro u hu heq
    have hu' : u = -s := eq_neg_of_add_eq_zero_left heq
    exact (not_lt_of_ge hR.le) (hu' ▸ hu)
  have heq : {w : ℂ | w ≠ z ∧ R < rho (coord a z s w)} =
      uncoord a z s '' petal R := by
    ext w
    constructor
    · intro hw
      exact ⟨coord a z s w, hw.2, uncoord_coord ha hw.1⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨uncoord_ne ha (hne u hu), by rw [coord_uncoord ha (hne u hu)]; exact hu⟩
  rw [heq]
  exact (isPreconnected_petal R).image _ (fun u hu =>
    (differentiableAt_uncoord (hne u hu)).continuousAt.continuousWithinAt)

/-- A slightly smaller reciprocal petal has no new boundary point outside the
larger petal except its parabolic tip. -/
lemma closure_reciprocal_petal_subset {a z s : ℂ} {R : ℝ} (ha : a ≠ 0) :
    closure {w : ℂ | w ≠ z ∧ R + 1 < rho (coord a z s w)} ⊆
      insert z {w : ℂ | w ≠ z ∧ R < rho (coord a z s w)} := by
  intro w hw
  by_cases hwz : w = z
  · exact Or.inl hwz
  right
  refine ⟨hwz, ?_⟩
  have hcont := continuous_rho.continuousAt.comp (differentiableAt_coord (s := s) ha hwz).continuousAt
  have hge : R + 1 ≤ rho (coord a z s w) := by
    by_contra hn
    have he := hcont.eventually (gt_mem_nhds (lt_of_not_ge hn))
    obtain ⟨v, hv, hvP⟩ := mem_closure_iff_nhds.mp hw _ he
    exact (not_lt_of_ge hv.le) hvP.2
  linarith

/-- A compact connected subset of the attracting component, with its tip added,
contains the entire tenth-return critical orbit. -/
lemma critical_return_compact_cut {c z : ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ A : Set ℂ, IsCompact A ∧ IsConnected A ∧ z ∈ A ∧
      (∀ n : ℕ, (Tantibar c)^[10 * n] c ∈ A) ∧
      A ⊆ insert z (connectedComponentIn (interior (basin (returnMap c) z)) c) := by
  classical
  let U := connectedComponentIn (interior (basin (returnMap c) z)) c
  obtain ⟨V, hV, hcV, hVo, hVc, _, _, hmap⟩ :=
    Submission.parabolic_characteristic_component_properties c z hi hz hper hd1 hd2 ht
  have hVU : V = U := by simpa only [U, basin_returnMap] using hV
  rw [hVU] at hcV hVo hVc hmap
  change MapsTo (returnMap c) U U at hmap
  have horbit : ∀ n : ℕ, (Tantibar c)^[10 * n] c ∈ U := fun n => by
    simpa only [returnMap_iterate] using hmap.iterate n hcV
  obtain ⟨a, s, R, ha, hRs, hP, habs⟩ :=
    exists_absorbing_petal_gap_in_characteristic hi hz hper hd1 hd2 ht
  let P : Set ℂ := {w | w ≠ z ∧ R + 1 < rho (coord a z s w)}
  have hPU : P ⊆ U := fun w hw => hP ⟨hw.1, lt_trans (show R < R + 1 by linarith) hw.2⟩
  have hPc : IsPreconnected P := reciprocal_petal_preconnected ha (by linarith)
  have hclPU : closure P ⊆ insert z U :=
    (closure_reciprocal_petal_subset ha).trans (insert_subset_insert hP)
  have hclPc : IsCompact (closure P) := (isCompact_filledJulia c).of_isClosed_subset
    isClosed_closure (closure_minimal (fun w hw => mem_filledJulia_of_mem_basin
      (interior_subset (connectedComponentIn_subset _ _ (hPU hw)))) (isClosed_filledJulia c))
  have htail : ∀ᶠ n : ℕ in atTop, (Tantibar c)^[10 * n] c ∈ P :=
    habs c (critical_even_tendsto ht) (fun n => iterate_c_ne hi hz (10 * n))
  have hzP : z ∈ closure P := mem_closure_of_tendsto (critical_even_tendsto ht) htail
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let b := (Tantibar c)^[10 * N] c
  have hbP : b ∈ closure P := subset_closure (hN N le_rfl)
  let p (n : Fin (N + 1)) : FlatCurve U b ((Tantibar c)^[10 * n.val] c) :=
    Classical.choice (exists_flatCurve hVo hVc.isPreconnected (horbit N) (horbit n.val))
  let Q (n : Fin (N + 1)) := (p n).path '' Icc 0 (p n).length
  have hQcomp (n : Fin (N + 1)) : IsCompact (Q n) :=
    isCompact_Icc.image (p n).smooth.continuous
  have hQconn (n : Fin (N + 1)) : IsPreconnected (Q n) :=
    isPreconnected_Icc.image _ (p n).smooth.continuous.continuousOn
  have hbQ (n : Fin (N + 1)) : b ∈ Q n :=
    ⟨0, ⟨le_rfl, (p n).length_pos.le⟩, (p n).source 0 le_rfl⟩
  have hQU (n : Fin (N + 1)) : Q n ⊆ U := by
    rintro _ ⟨t, _, rfl⟩
    exact (p n).maps t
  let A := closure P ∪ ⋃ n : Fin (N + 1), Q n
  have hAc : IsPreconnected A := by
    apply isPreconnected_of_forall b
    intro w hw
    rcases hw with hw | hw
    · exact ⟨closure P, subset_union_left, hbP, hw, hPc.closure⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hw
      refine ⟨Q n, ?_, hbQ n, hn, hQconn n⟩
      exact (subset_iUnion Q n).trans subset_union_right
  refine ⟨A, hclPc.union (isCompact_iUnion hQcomp), ⟨⟨z, Or.inl hzP⟩, hAc⟩,
    Or.inl hzP, ?_, ?_⟩
  · intro n
    by_cases hn : N ≤ n
    · exact Or.inl (subset_closure (hN n hn))
    · right
      refine mem_iUnion.mpr ⟨⟨n, by omega⟩, ?_⟩
      exact ⟨(p ⟨n, by omega⟩).length,
        ⟨(p _).length_pos.le, le_rfl⟩, (p _).target _ le_rfl⟩
  · rintro w (hw | hw)
    · exact hclPU hw
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hw
      exact Or.inr (hQU n hn)

end Submission.Obl.repelling_equator_orbit_meets_basin
