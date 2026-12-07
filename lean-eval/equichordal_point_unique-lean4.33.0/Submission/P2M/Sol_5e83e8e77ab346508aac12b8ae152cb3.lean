import Submission.P2M.Context_a02f674fdf7e4f959c8fe44cfadcbf47
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_exists_local_fiber_count
import Submission.Theorems.Thm_Geometry_Equichordal_closedMap_fiber_ncard_of_local_counts
import Submission.Theorems.Thm_Geometry_Equichordal_proper_mdifferentiable_finite_branched_covering
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_local_power_chart
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_closed_discrete_complement_preconnected
                                                                                 
                                                                              
                                                                                        
                                                                          
                                                                                              

open Geometry.Equichordal Topology Filter Set
open scoped Manifold

set_option autoImplicit false

theorem _root_.P2M_Sol_5e83e8e77ab346508aac12b8ae152cb3.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [Nonempty M]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hproper : IsProperMap f)
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    ∃ d : ℕ, 0 < d ∧
      (∀ a : M, 0 < curveLocalDegree f a) ∧
      (∀ y : N, (f ⁻¹' {y}).Finite ∧ curveFiberDegree f y = d) ∧
      (∀ y ∉ branchLocus f, (f ⁻¹' {y}).ncard = d) := by
  classical
  obtain ⟨_, _, hBclosed, hBdiscrete, _, _, hfinite, _, _, _,
    d, hd, hregular, _⟩ := proper_mdifferentiable_finite_branched_covering f hf hproper hn
  refine ⟨d, hd, ?_, ?_, hregular⟩
  · intro a
    exact (mdifferentiable_local_power_chart f hf a (hn a) univ univ_mem).1
  · intro y₀
    refine ⟨hfinite y₀, ?_⟩
    obtain ⟨V, hV, hVdisj⟩ := (hfinite y₀).t2_separation
    have hchoices (a : M) : ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ U ⊆ V a ∧
        ∀ᶠ y in 𝓝[≠] (f a), (U ∩ f ⁻¹' {y}).Finite ∧
          (U ∩ f ⁻¹' {y}).ncard = curveLocalDegree f a :=
      mdifferentiable_exists_local_fiber_count f hf a (hn a) (V a)
        ((hV a).2.mem_nhds (hV a).1)
    choose U hUopen hUa hUV hlocal using hchoices
    have hUdisj : (f ⁻¹' {y₀}).PairwiseDisjoint U := by
      intro a ha b hb hab
      exact (hVdisj ha hb hab).mono (hUV a) (hUV b)
    have hcounts : ∀ a ∈ f ⁻¹' {y₀}, ∀ᶠ y in 𝓝[≠] y₀,
        (U a ∩ f ⁻¹' {y}).Finite ∧
          (U a ∩ f ⁻¹' {y}).ncard = curveLocalDegree f a := by
      intro a ha
      change f a = y₀ at ha
      simpa only [ha] using hlocal a
    have hnear := closedMap_fiber_ncard_of_local_counts f hproper.isClosedMap
      y₀ (hfinite y₀) U (curveLocalDegree f) (fun a _ => hUopen a)
      (fun a _ => hUa a) hUdisj hcounts
    obtain ⟨O, hO, hOopen, hyO⟩ := eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp hnear)
    have hdense := (complex_curve_closed_discrete_complement_preconnected
      (branchLocus f ∪ {y₀}) (hBclosed.union isClosed_singleton)
      (hBdiscrete.union (finite_singleton y₀).isDiscrete hBclosed isClosed_singleton)).1
    obtain ⟨y, hy, hyO'⟩ := hdense.exists_mem_open hOopen ⟨y₀, hyO⟩
    have hyne : y ≠ y₀ := fun h => hy (Or.inr h)
    have hyreg : y ∉ branchLocus f := fun h => hy (Or.inl h)
    exact ((hO y hyO' hyne).2).symm.trans (hregular y hyreg)

