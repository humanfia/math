import Submission.P2M.Context_b0b3f9a8583f45c29716e03f86bbe72f
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular
                                         
                                          

open Filter Topology Set

theorem _root_.P2M_Sol_5fda124a8f9049c6b62ee08a53a712b6.solution {X Y : Type*}
    [TopologicalSpace X] [T3Space X] [TopologicalSpace Y]
    (p : X → Y) (hp : IsProperMap p) (y : Y)
    (hfinite : (p ⁻¹' {y}).Finite)
    (l : Filter X) [l.NeBot]
    (hconnected : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V)
    (htendsto : Tendsto p l (𝓝 y)) :
    ∃ x, p x = y ∧ l ≤ 𝓝 x := by
  have hcluster : ClusterPt y (map p l) := by
    rw [ClusterPt, inf_eq_right.mpr htendsto]
    infer_instance
  obtain ⟨x, hpx, hx⟩ := hp.clusterPt_of_mapClusterPt hcluster
  refine ⟨x, hpx, ?_⟩
  intro U hU
  have havoid : (p ⁻¹' {y} \ {x})ᶜ ∈ 𝓝 x :=
    hfinite.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨V, ⟨hxV, hVo⟩, hVU⟩ :=
    (hasBasis_opens_closure x).mem_iff.mp (inter_mem hU havoid)
  have hclosed : IsClosed (p '' (closure V \ V)) :=
    hp.isClosedMap _ (isClosed_closure.sdiff hVo)
  have hyavoid : y ∉ p '' (closure V \ V) := by
    rintro ⟨z, ⟨hzcl, hzV⟩, hpz⟩
    have hzx : z = x := by
      by_contra hne
      exact (hVU hzcl).2 ⟨hpz, hne⟩
    exact hzV (hzx ▸ hxV)
  have hlarge : V ∪ (closure V)ᶜ ∈ l := by
    have he : p ⁻¹' (p '' (closure V \ V))ᶜ ∈ l :=
      htendsto (hclosed.isOpen_compl.mem_nhds hyavoid)
    apply mem_of_superset he
    intro z hz
    by_cases hzV : z ∈ V
    · exact Or.inl hzV
    · exact Or.inr (fun hzcl => hz ⟨z, ⟨hzcl, hzV⟩, rfl⟩)
  obtain ⟨W, hW, hWsub, hWcon⟩ := hconnected _ hlarge
  have hmeet : (W ∩ V).Nonempty := by
    simpa only [inter_comm] using
      (clusterPt_iff_nonempty.mp hx (hVo.mem_nhds hxV) hW)
  have hWV : W ⊆ V := hWcon.subset_left_of_subset_union
    hVo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hWsub hmeet
  exact mem_of_superset hW
    (hWV.trans (subset_closure.trans (hVU.trans inter_subset_left)))

