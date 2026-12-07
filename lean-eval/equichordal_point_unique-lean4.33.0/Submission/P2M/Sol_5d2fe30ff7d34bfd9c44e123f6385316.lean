import Submission.P2M.Context_e08698ebe63d4405a2f3f549f312d58e
import Submission.Theorems.Thm_Geometry_Equichordal_proper_map_punctured_curve_limit
import Submission.Theorems.Thm_Geometry_Equichordal_contMDiffAt_of_punctured_and_continuousAt
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_punctured_neighborhoods
import Mathlib.Topology.DiscreteSubset
                                                                         
                                                                                  
                                                                              
                                      

open Geometry.Equichordal Filter Topology Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_5d2fe30ff7d34bfd9c44e123f6385316.solution {M E X Y : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [T1Space M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace X] [T3Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace Y]
    (p : X → Y) (hp : IsProperMap p) (S : Set M)
    (hSc : IsClosed S) (hSd : IsDiscrete S)
    (F : M → X) (g : M → Y) (hg : Continuous g)
    (hF : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F Sᶜ)
    (hbase : EqOn (p ∘ F) g Sᶜ)
    (hfinite : ∀ a ∈ S, (p ⁻¹' {g a}).Finite) :
    ∃! G : M → X, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G ∧
      EqOn G F Sᶜ ∧ p ∘ G = g := by
  classical
  have havoid (a : M) : ∀ᶠ z in 𝓝[≠] a, z ∉ S := by
    have hh : Sᶜ ∈ 𝓝[≠] a := disjoint_principal_right.mp
      (isClosed_and_discrete_iff.mp ⟨hSc, hSd⟩ a)
    exact hh
  have hex (a : M) (ha : a ∈ S) :
      ∃! x : X, p x = g a ∧ Tendsto F (𝓝[≠] a) (𝓝 x) ∧
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (Function.update F a x) a := by
    have hFa : ∀ᶠ z in 𝓝[≠] a, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F z :=
      (havoid a).mono fun z hz => hF.contMDiffAt (hSc.isOpen_compl.mem_nhds hz)
    have hlimit : Tendsto (p ∘ F) (𝓝[≠] a) (𝓝 (g a)) := by
      apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [havoid a] with z hz
      exact (hbase hz).symm
    obtain ⟨x, hx, hunique⟩ := proper_map_punctured_curve_limit p hp (g a)
      (hfinite a ha) F a (hFa.mono fun z hz => hz.continuousAt) hlimit
    have hupdated : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (Function.update F a x) a := by
      apply contMDiffAt_of_punctured_and_continuousAt
      · filter_upwards [hFa, self_mem_nhdsWithin] with z hz hza
        have hne : z ≠ a := hza
        have he : Function.update F a x =ᶠ[𝓝 z] F := by
          filter_upwards [eventually_ne_nhds hne] with w hw
          exact Function.update_of_ne hw _ _
        exact he.contMDiffAt_iff.mpr hz
      · exact continuousAt_update_same.mpr hx.2
    refine ⟨x, ⟨hx.1, hx.2, hupdated⟩, ?_⟩
    intro z hz
    exact hunique z ⟨hz.1, hz.2.1⟩
  let G : M → X := fun a => if ha : a ∈ S then (hex a ha).choose else F a
  have hGeq : EqOn G F Sᶜ := by
    intro a ha
    exact dif_neg ha
  have hGe (a : M) : G =ᶠ[𝓝[≠] a] F := (havoid a).mono fun z hz => hGeq hz
  have hGc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G := by
    intro a
    by_cases ha : a ∈ S
    · have hGa : G a = (hex a ha).choose := dif_pos ha
      have he : G =ᶠ[𝓝 a] Function.update F a (G a) := by
        apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
          ((hGe a).trans (Function.update_eventuallyEq_nhdsNE F a a (G a)).symm)
        simp
      apply he.contMDiffAt_iff.mpr
      rw [hGa]
      exact (hex a ha).choose_spec.1.2.2
    · have he : G =ᶠ[𝓝 a] F := by
        filter_upwards [hSc.isOpen_compl.mem_nhds ha] with z hz
        exact hGeq hz
      exact he.contMDiffAt_iff.mpr (hF.contMDiffAt (hSc.isOpen_compl.mem_nhds ha))
  have hGp : p ∘ G = g := by
    funext a
    by_cases ha : a ∈ S
    · change p (if h : a ∈ S then (hex a h).choose else F a) = g a
      rw [dif_pos ha]
      exact (hex a ha).choose_spec.1.1
    · change p (G a) = g a
      rw [hGeq ha]
      exact hbase ha
  refine ⟨G, ⟨hGc, hGeq, hGp⟩, ?_⟩
  intro H hH
  funext a
  let : (𝓝[≠] a).NeBot := (complex_curve_punctured_neighborhoods a).1
  have he : H =ᶠ[𝓝[≠] a] G := by
    filter_upwards [havoid a] with z hz
    exact (hH.2.1 hz).trans (hGeq hz).symm
  exact tendsto_nhds_unique
    (((hH.1 a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    ((hGc a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

