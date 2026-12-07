import Submission.P2M.Context_81caf1065d3c4889baf1821d2f09273a
import Submission.Theorems.Thm_Geometry_Equichordal_finite_continuous_graphs_trivialization
import Mathlib.Topology.Covering.Basic
                                                                                
                                      

open Set Topology

theorem _root_.P2M_Sol_3ab4ebd4039a4304bce63eaf98483f0d.solution {ι X Y Z : Type*} [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    (f : ι → X → Y) (hf : ∀ i, Continuous (f i))
    (hinj : ∀ x, Function.Injective (fun i => f i x))
    (a : Z → X) (ha : IsOpenEmbedding a) (g : Z → Y) (hg : Continuous g)
    (h : ∀ z, ∃ i, f i (a z) = g z) :
    IsOpenEmbedding (fun z =>
      (⟨(a z, g z), h z⟩ : {p : X × Y | ∃ i, f i p.1 = p.2})) := by
  obtain ⟨e, he⟩ := Geometry.Equichordal.finite_continuous_graphs_trivialization f hf hinj
  let S := {p : X × Y | ∃ i, f i p.1 = p.2}
  have hproj : (fun p : S => p.val.1) = Prod.snd ∘ e.symm := by
    funext p
    obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective p
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, he]
  have hcover : IsCoveringMap (Prod.snd : ι × X → X) := by
    intro x
    have H : IsEvenlyCovered (Prod.snd : ι × X → X) x ι := by
      refine ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ, ?_, ?_⟩
      · exact ((Homeomorph.Set.univ (ι × X)).trans (Homeomorph.prodComm ι X)).trans
          ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl ι))
      · intro p
        rfl
    exact H.to_isEvenlyCovered_preimage
  have hlocal : IsLocalHomeomorph (fun p : S => p.val.1) := by
    rw [hproj]
    exact hcover.isLocalHomeomorph.comp e.symm.isLocalHomeomorph
  exact hlocal.isOpenEmbedding_of_comp ha ((ha.continuous.prodMk hg).subtype_mk h)

