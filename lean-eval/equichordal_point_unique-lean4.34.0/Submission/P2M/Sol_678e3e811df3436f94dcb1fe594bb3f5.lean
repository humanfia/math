import Submission.P2M.Context_096a774091334e6a8ecc19a469938f77
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_ramificationLocus_closed_discrete
import Submission.Theorems.Thm_Geometry_Equichordal_isClosedMap_image_closed_discrete
import Submission.Theorems.Thm_Geometry_Equichordal_closed_open_map_covering_off_branchLocus
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_closed_discrete_complement_preconnected
import Submission.Theorems.Thm_Geometry_Equichordal_isCoveringMapOn_fiber_ncard_locally_constant
import Submission.Theorems.Thm_Geometry_Equichordal_isOpenMap_fiber_ncard_eventually_le
import Submission.Theorems.Thm_Geometry_Equichordal_closed_open_map_not_mem_branchLocus_iff_fiber_ncard_locally_constant
import Submission.Theorems.Thm_Geometry_Equichordal_closed_open_map_connected_components_fiber_bound
import Mathlib.Topology.Maps.Proper.Basic
                                                                                      
                                                                                          
                                                                          
                                                                                 
                                                                                              
                                                                                     
                                                                            
                                                                                                             
                                                                                         
                                         

open Geometry.Equichordal Topology Filter Set
open scoped Manifold

theorem _root_.P2M_Sol_678e3e811df3436f94dcb1fe594bb3f5.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T1Space N] [Nonempty M]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hproper : IsProperMap f)
    (hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    IsClosed (ramificationLocus f) ∧ IsDiscrete (ramificationLocus f) ∧
    IsClosed (branchLocus f) ∧ IsDiscrete (branchLocus f) ∧
    Function.Surjective f ∧ IsOpenMap f ∧
    (∀ y : N, (f ⁻¹' {y}).Finite) ∧
    IsCoveringMapOn f (branchLocus f)ᶜ ∧
    Dense (branchLocus f)ᶜ ∧ IsPreconnected (branchLocus f)ᶜ ∧
    ∃ d : ℕ, 0 < d ∧
      (∀ y ∉ branchLocus f, (f ⁻¹' {y}).ncard = d) ∧
      (∀ y : N, (f ⁻¹' {y}).ncard ≤ d) ∧
      (∀ y : N, y ∈ branchLocus f ↔ (f ⁻¹' {y}).ncard < d) ∧
      Finite (ConnectedComponents M) ∧ Nat.card (ConnectedComponents M) ≤ d := by
  obtain ⟨hopen, hdiscrete⟩ := mdifferentiable_isOpenMap_and_discrete_fibers f hf hnon
  have hfinite (y : N) : (f ⁻¹' {y}).Finite :=
    (hproper.isCompact_preimage isCompact_singleton).finite (hdiscrete y)
  have hrange : IsClopen (range f) := by
    constructor
    · simpa only [image_univ] using hproper.isClosedMap univ isClosed_univ
    · simpa only [image_univ] using hopen univ isOpen_univ
  have hsurj : Function.Surjective f :=
    range_eq_univ.mp (hrange.eq_univ (range_nonempty f))
  obtain ⟨hRclosed, hRdiscrete⟩ := mdifferentiable_ramificationLocus_closed_discrete f hf hnon
  obtain ⟨hBclosed, hBdiscrete⟩ := isClosedMap_image_closed_discrete f
    hproper.isClosedMap (ramificationLocus f) hRclosed hRdiscrete
  have hcover := (closed_open_map_covering_off_branchLocus f hf.continuous hopen
    hproper.isClosedMap hfinite).2.2
  obtain ⟨hdense, hconnected⟩ := complex_curve_closed_discrete_complement_preconnected
    (branchLocus f) hBclosed hBdiscrete
  refine ⟨hRclosed, hRdiscrete, hBclosed, hBdiscrete, hsurj, hopen, hfinite,
    hcover, hdense, hconnected, ?_⟩
  let : Nonempty N := Nonempty.map f inferInstance
  obtain ⟨y₀, hy₀⟩ := hdense.nonempty
  let : PreconnectedSpace ↥((branchLocus f)ᶜ : Set N) :=
    isPreconnected_iff_preconnectedSpace.mp hconnected
  have hloc := isCoveringMapOn_fiber_ncard_locally_constant f (branchLocus f)ᶜ hcover
  let d := (f ⁻¹' {y₀}).ncard
  have hdegree : ∀ y ∉ branchLocus f, (f ⁻¹' {y}).ncard = d := by
    intro y hy
    exact hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨y₀, hy₀⟩
  have hbound (y : N) : (f ⁻¹' {y}).ncard ≤ d := by
    obtain ⟨U, hUprop, hUopen, hyU⟩ := eventually_nhds_iff.mp
      (isOpenMap_fiber_ncard_eventually_le f hopen hfinite y)
    obtain ⟨z, hzB, hzU⟩ := hdense.exists_mem_open hUopen ⟨y, hyU⟩
    exact (hUprop z hzU).trans_eq (hdegree z hzB)
  refine ⟨d, (Set.ncard_pos (hfinite y₀)).mpr ?_, hdegree, hbound, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hsurj y₀
    exact ⟨x, hx⟩
  · intro y
    constructor
    · intro hy
      by_contra hlt
      have heq : (f ⁻¹' {y}).ncard = d := le_antisymm (hbound y) (Nat.le_of_not_gt hlt)
      apply absurd hy
      apply (closed_open_map_not_mem_branchLocus_iff_fiber_ncard_locally_constant
        f hf.continuous hopen hproper.isClosedMap hfinite y).mpr
      filter_upwards [isOpenMap_fiber_ncard_eventually_le f hopen hfinite y] with z hz
      exact le_antisymm ((hbound z).trans_eq heq.symm) hz
    · intro hy
      by_contra hnot
      exact (ne_of_lt hy) (hdegree y hnot)
  · let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
    exact (closed_open_map_connected_components_fiber_bound f
      hproper.isClosedMap hopen).2.2 y₀ (hfinite y₀)

