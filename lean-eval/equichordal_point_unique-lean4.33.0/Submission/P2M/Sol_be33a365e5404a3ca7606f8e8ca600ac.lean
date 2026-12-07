import Submission.P2M.Context_fdc49b373d2d4a738b6bf0d9ee666e01
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Basic
                                  
                                         
                                        

open Set Filter Topology

theorem _root_.P2M_Sol_be33a365e5404a3ca7606f8e8ca600ac.solution {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] (p : X → Y) (hp : IsProperMap p)
    (hfinite : ∀ y, (p ⁻¹' {y}).Finite) (S : Set X) :
    derivedSet (p '' S) = p '' derivedSet S := by
  classical
  apply Subset.antisymm
  · intro y hy
    have himage : p '' (S \ p ⁻¹' {y}) = (p '' S) \ {y} := by
      ext z
      simp only [mem_image, Set.mem_sdiff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hne⟩
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        exact ⟨x, ⟨hx, hne⟩, rfl⟩
    have hcluster : ClusterPt y (Filter.map p (𝓟 (S \ p ⁻¹' {y}))) := by
      rw [Filter.map_principal, himage]
      exact accPt_principal_iff_clusterPt.mp hy
    obtain ⟨x, hxy, hx⟩ := hp.clusterPt_of_mapClusterPt hcluster
    refine ⟨x, ?_, hxy⟩
    apply accPt_principal_iff_clusterPt.mpr
    apply hx.mono
    apply Filter.principal_mono.mpr
    intro z hz
    refine ⟨hz.1, ?_⟩
    intro hzx
    apply hz.2
    change p z = y
    rw [Set.mem_singleton_iff.mp hzx]
    exact hxy
  · rintro y ⟨x, hx, rfl⟩
    apply accPt_iff_nhds.mpr
    intro U hU
    let F : Set X := (p ⁻¹' {p x}) \ {x}
    have hF : F.Finite := (hfinite (p x)).subset sdiff_subset
    have hxF : x ∉ F := by simp [F]
    have hV : p ⁻¹' U ∩ Fᶜ ∈ 𝓝 x :=
      inter_mem (hp.continuous.continuousAt.preimage_mem_nhds hU)
        (hF.isClosed.isOpen_compl.mem_nhds hxF)
    obtain ⟨z, ⟨hzV, hzS⟩, hzx⟩ := accPt_iff_nhds.mp hx _ hV
    refine ⟨p z, ⟨hzV.1, ⟨z, hzS, rfl⟩⟩, ?_⟩
    intro heq
    exact hzV.2 ⟨heq, hzx⟩

