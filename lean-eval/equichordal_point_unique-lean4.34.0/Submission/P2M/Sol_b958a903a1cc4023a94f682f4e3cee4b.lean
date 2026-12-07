import Submission.P2M.Context_aeaba9d58eb5403d84e027d2f6161919
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteSubset
                                          
                                           
                                      

open Filter Topology Set

theorem _root_.P2M_Sol_b958a903a1cc4023a94f682f4e3cee4b.solution {X Y : Type*} [TopologicalSpace X] [T3Space X]
    [TopologicalSpace Y] [T2Space Y]
    (p : X → Y) (hp : Continuous p) (l : Filter X) [l.NeBot]
    (hconnected : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V)
    (K : Set X) (hK : IsCompact K) (hKl : K ∈ l)
    (y : Y) (hfiber : IsDiscrete (p ⁻¹' {y}))
    (hlimit : Tendsto p l (𝓝 y)) :
    ∃! x : X, p x = y ∧ l ≤ 𝓝 x := by
  have hcluster (x : X) (hx : ClusterPt x l) : p x = y := by
    let : (𝓝 x ⊓ l).NeBot := hx
    exact tendsto_nhds_unique ((hp.tendsto x).mono_left inf_le_left)
      (hlimit.mono_left inf_le_right)
  let S : Set X := K ∩ p ⁻¹' {y}
  have hS : S.Finite :=
    (hK.inter_right (isClosed_singleton.preimage hp)).finite
      (hfiber.mono inter_subset_right)
  have hnear : l ≤ 𝓝ˢ S := hK.le_nhdsSet_of_clusterPt hKl
    (fun x hx hc => ⟨hx, hcluster x hc⟩)
  obtain ⟨x, hxK, hx⟩ := hK.exists_clusterPt (le_principal_iff.mpr hKl)
  have hxlim : l ≤ 𝓝 x := by
    intro U hU
    have havoid : (S \ {x})ᶜ ∈ 𝓝 x :=
      hS.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨V, ⟨hxV, hVo⟩, hVU⟩ :=
      (hasBasis_opens_closure x).mem_iff.mp (inter_mem hU havoid)
    let W : Set X := V ∪ (closure V)ᶜ
    have hWo : IsOpen W := hVo.union isClosed_closure.isOpen_compl
    have hfiberW : S ⊆ W := by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inl (hzx ▸ hxV)
      · exact Or.inr (fun hzV => (hVU hzV).2 ⟨hz, hzx⟩)
    have hlarge : W ∈ l := hnear (hWo.mem_nhdsSet.mpr hfiberW)
    obtain ⟨A, hA, hAW, hAc⟩ := hconnected _ hlarge
    have hmeet : (A ∩ V).Nonempty := by
      simpa only [inter_comm] using
        (clusterPt_iff_nonempty.mp hx (hVo.mem_nhds hxV) hA)
    have hAV : A ⊆ V := hAc.subset_left_of_subset_union hVo
      isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hAW hmeet
    exact mem_of_superset hA
      (hAV.trans (subset_closure.trans (hVU.trans inter_subset_left)))
  refine ⟨x, ⟨hcluster x hx, hxlim⟩, ?_⟩
  intro z hz
  exact tendsto_nhds_unique hz.2 hxlim

