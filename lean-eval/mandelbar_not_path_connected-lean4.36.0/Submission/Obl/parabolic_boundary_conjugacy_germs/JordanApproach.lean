import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_boundary_conjugacy_germs.CircleSeparation
import Submission.Seed.TauCeti.Topology.JordanCurve.SmallArc

namespace Submission.Obl.parabolic_boundary_conjugacy_germs

open Set Function Filter Topology Metric

/-- A preconnected set avoiding a frontier stays on the side it meets. -/
lemma preconnected_subset_of_avoids_frontier {C U : Set ℂ} (hU : IsOpen U)
    (hC : IsPreconnected C) (havoid : Disjoint C (frontier U))
    (hmeet : (C ∩ U).Nonempty) : C ⊆ U := by
  apply hC.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) _ hmeet
  intro w hw
  by_cases hwU : w ∈ U
  · exact Or.inl hwU
  · right
    intro hwcl
    exact disjoint_left.mp havoid hw ⟨hwcl, fun hi => hwU (interior_subset hi)⟩

/-- Connected approach regions at every boundary point of a bounded Jordan domain. -/
lemma jordan_approach {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hUb : Bornology.IsBounded U)
    (hJ : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U)
    {x : ℂ} (hx : x ∈ frontier U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ C ⊆ U ∩ ball x ε, IsPreconnected C ∧ U ∩ ball x δ ⊆ C := by
  classical
  have hJordan : Submission.Seed.TauCeti.IsJordanCurve (frontier U) := by
    obtain ⟨γ, hγ, hγinj, hγrange⟩ := hJ
    rw [Submission.Seed.TauCeti.isJordanCurve_iff, ← hγrange]
    exact ⟨(hγ.isClosedEmbedding hγinj).isEmbedding.toHomeomorph.symm⟩
  obtain ⟨K, hKJ, hKcompact, hKpre, hxK, hsmall⟩ :=
    hJordan.exists_isCompact_isPreconnected_notMem_sdiff_subset_ball hx hε
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    ((hKcompact.isClosed.isOpen_compl.inter isOpen_ball).mem_nhds
      (show x ∈ Kᶜ ∩ ball x ε from ⟨hxK, mem_ball_self hε⟩))
  obtain ⟨a, haδ, haU⟩ := mem_closure_iff_nhds.mp hx.1 _ (ball_mem_nhds x hδ)
  let S := frontier U
  let T := sphere x ε ∪ K
  let O := (S ∪ T)ᶜ
  let C := connectedComponentIn O a
  have hS : IsClosed S := isClosed_frontier
  have hT : IsClosed T := isClosed_sphere.union hKcompact.isClosed
  have hO : IsOpen O := (hS.union hT).isOpen_compl
  have hUST : U ⊆ Sᶜ := by
    intro w hw hwS
    exact hwS.2 (by rwa [hU.interior_eq])
  have hδT : ball x δ ⊆ Tᶜ := by
    intro w hw
    rintro (hwsp | hwK)
    · exact (ne_of_lt (hδsub hw).2) hwsp
    · exact (hδsub hw).1 hwK
  have hδO : U ∩ ball x δ ⊆ O := by
    rintro w ⟨hwU, hwδ⟩ (hwS | hwT)
    · exact hUST hwU hwS
    · exact hδT hwδ hwT
  have haO : a ∈ O := hδO ⟨haU, haδ⟩
  have haC : a ∈ C := mem_connectedComponentIn haO
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCO : C ⊆ O := connectedComponentIn_subset _ _
  have hCU : C ⊆ U := by
    apply preconnected_subset_of_avoids_frontier hU hCpre _ ⟨a, haC, haU⟩
    rw [disjoint_left]
    intro w hw hwS
    exact hCO hw (Or.inl hwS)
  have hCball : C ⊆ ball x ε := by
    apply preconnected_subset_of_avoids_frontier isOpen_ball hCpre _
      ⟨a, haC, (hδsub haδ).2⟩
    rw [frontier_ball x hε.ne', disjoint_left]
    intro w hw hwsp
    exact hCO hw (Or.inr (Or.inl hwsp))
  have hSTeq : S ∩ T = K := by
    apply subset_antisymm
    · rintro w ⟨hwS, hwsp | hwK⟩
      · by_contra hwK
        exact (ne_of_lt (hsmall ⟨hwS, hwK⟩)) hwsp
      · exact hwK
    · exact fun w hw => ⟨hKJ hw, Or.inr hw⟩
  have hSTpre : IsPreconnected (S ∩ T) := hSTeq ▸ hKpre
  refine ⟨δ, hδ, C, fun w hw => ⟨hCU hw, hCball hw⟩, hCpre, ?_⟩
  rintro b ⟨hbU, hbδ⟩
  by_contra hbC
  have hbcl : b ∉ closure C := fun h =>
    hbC (closure_component_inter_subset hO a ⟨h, hδO ⟨hbU, hbδ⟩⟩)
  have hSpath : JoinedIn Sᶜ b a :=
    ((hU.isConnected_iff_isPathConnected.mp hUc).joinedIn b hbU a haU).mono hUST
  have hTpath : JoinedIn Tᶜ b a :=
    (((convex_ball x δ).isPathConnected ⟨a, haδ⟩).joinedIn b hbδ a haδ).mono hδT
  apply no_separation_of_connected_overlap hS hT hSTpre hSpath hTpath
    hO.connectedComponentIn (hUb.subset hCU) haC hbcl
  simpa only [O, compl_compl] using frontier_component_subset hO a

end Submission.Obl.parabolic_boundary_conjugacy_germs
