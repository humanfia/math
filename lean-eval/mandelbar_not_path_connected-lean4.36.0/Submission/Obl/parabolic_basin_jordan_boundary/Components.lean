import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.Postcritical
import Submission.LeanPool.RiemannMappingTheorem.Montel

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- A bounded holomorphic sequence that converges to a constant on a nonempty
open subset converges to that constant throughout a connected domain. -/
lemma tendsto_of_bounded_holomorphic_on_open_subset {D V : Set ℂ} {F : ℕ → ℂ → ℂ}
    {z : ℂ} {R : ℝ} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVD : V ⊆ D)
    (hF : ∀ n : ℕ, DifferentiableOn ℂ (F n) D)
    (hbound : ∀ n : ℕ, ∀ w ∈ D, ‖F n w‖ ≤ R)
    (ht : ∀ w ∈ V, Tendsto (fun n : ℕ => F n w) atTop (𝓝 z)) :
    ∀ w ∈ D, Tendsto (fun n : ℕ => F n w) atTop (𝓝 z) := by
  intro w hw
  apply (isCompact_closedBall (0 : ℂ) R).tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun n => by simpa using hbound n w hw
  · intro a ha hcluster
    obtain ⟨L, hL, hLa⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
    let G : ℕ → 𝓒 D := F
    have hGn : ∀ n : ℕ, G n ∈ 𝓑 D (fun _ => closedBall (0 : ℂ) R) := by
      intro n
      rw [𝓑_const]
      refine ⟨hF n, fun v hv => ?_⟩
      simpa using hbound n v hv
    have hcompact : IsCompact (𝓑 D (fun _ => closedBall (0 : ℂ) R)) :=
      isCompact_𝓑 hD (fun _ _ => isCompact_closedBall _ _)
    obtain ⟨g, hg, hLg⟩ := hcompact.ultrafilter_le_nhds (Ultrafilter.map G L)
      (by
        apply le_principal_iff.mpr
        change ∀ᶠ n in (L : Filter ℕ), G n ∈ 𝓑 D (fun _ => closedBall (0 : ℂ) R)
        exact Eventually.of_forall hGn)
    have hGt : Tendsto G (L : Filter ℕ) (𝓝 g) := hLg
    have hgu := (tendsto_𝓒_iff hD).mp hGt
    have hgV : EqOn g (fun _ => z) V := by
      intro v hv
      exact tendsto_nhds_unique (hgu.tendsto_at (hVD hv)) ((ht v hv).mono_left hL)
    have hgd : DifferentiableOn ℂ g D := hg.1
    have hgA : AnalyticOnNhd ℂ g D :=
      fun v hv => hgd.analyticAt (hD.mem_nhds hv)
    obtain ⟨v, hv⟩ := hVne
    have hgD : EqOn g (fun _ => z) D :=
      hgA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hDc (hVD hv)
        ((hV.eventually_mem hv).mono (fun x hx => hgV hx))
    exact (tendsto_nhds_unique hLa (hgu.tendsto_at hw)).trans (hgD hw)

/-- A component of an open set has no frontier point in the open set itself. -/
lemma frontier_connectedComponentIn_subset_frontier {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {S : Set X} (hS : IsOpen S) (a : X) :
    frontier (connectedComponentIn S a) ⊆ frontier S := by
  intro x hx
  rw [hS.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset S a) hx.1, ?_⟩
  intro hxS
  let V := connectedComponentIn S x
  have hVo : IsOpen V := hS.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hxS
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx.1 V hVo hxV
  have hxU : x ∈ connectedComponentIn S a := by
    rw [connectedComponentIn_eq hyU, ← connectedComponentIn_eq hyV]
    exact hxV
  exact hx.2 ((hS.connectedComponentIn).interior_eq.symm ▸ hxU)

lemma basin_component_eq_filledJulia_component {c z : ℂ} {U : Set ℂ}
    (hU : U = connectedComponentIn
      (interior (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) c)
    (hcU : c ∈ U) :
    U = connectedComponentIn (interior (filledJulia c)) c := by
  let B := parabolic_characteristic_component_properties.basin
    (parabolic_characteristic_component_properties.returnMap c) z
  let W := connectedComponentIn (interior (filledJulia c)) c
  have hBK : B ⊆ filledJulia c := fun _ hw => mem_filledJulia_of_mem_basin hw
  have hUW : U ⊆ W := by
    rw [hU]
    exact connectedComponentIn_mono c (interior_mono hBK)
  have hcW : c ∈ W := hUW hcU
  have hWo : IsOpen W := isOpen_interior.connectedComponentIn
  have hUo : IsOpen U := by rw [hU]; exact isOpen_interior.connectedComponentIn
  have hWB : W ⊆ B := by
    apply tendsto_of_bounded_holomorphic_on_open_subset (D := W) (V := U)
      (F := fun n => (parabolic_characteristic_component_properties.returnMap c)^[n])
      (R := ‖c‖ + 2) hWo isPreconnected_connectedComponentIn hUo ⟨c, hcU⟩ hUW
    · exact fun n =>
        ((parabolic_characteristic_component_properties.differentiable_returnMap c).iterate n).differentiableOn
    · intro n w hw
      rw [parabolic_characteristic_component_properties.returnMap_iterate]
      exact norm_le_of_mem_filledJulia
        (iterate_mem_filledJulia (interior_subset (connectedComponentIn_subset _ _ hw)) _)
    · intro w hw
      have hwB : w ∈ interior B := by
        rw [hU] at hw
        exact connectedComponentIn_subset _ _ hw
      exact interior_subset hwB
  apply Subset.antisymm hUW
  rw [hU]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hcW
    (interior_maximal hWB hWo)

lemma frontier_basin_component_subset_frontier_filledJulia {c z : ℂ} {U : Set ℂ}
    (hU : U = connectedComponentIn
      (interior (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) c)
    (hcU : c ∈ U) : frontier U ⊆ frontier (filledJulia c) := by
  rw [basin_component_eq_filledJulia_component hU hcU]
  exact (frontier_connectedComponentIn_subset_frontier isOpen_interior c).trans
    frontier_interior_subset

end Submission.Obl.parabolic_basin_jordan_boundary
