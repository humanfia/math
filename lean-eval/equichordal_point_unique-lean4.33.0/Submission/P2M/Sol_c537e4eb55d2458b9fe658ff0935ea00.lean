import Submission.P2M.Context_f457dc2093f54643b5e47c21ba9f8aad
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Homeomorph.Lemmas
                                         
                                         

open Set Topology

theorem _root_.P2M_Sol_c537e4eb55d2458b9fe658ff0935ea00.solution {E X Y : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    (f : E → X) (g : Y → X) (hg : Continuous g)
    (s : Set E) (hf : IsLocalHomeomorphOn f s) :
    IsLocalHomeomorphOn
      (fun z : {z : Y × E // g z.1 = f z.2} => z.val.1)
      {z | z.val.2 ∈ s} := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro z hz
  obtain ⟨e, he, hfe⟩ := hf z.val.2 hz
  let P := {z : Y × E // g z.1 = f z.2}
  let U : Set P := {z | z.val.2 ∈ e.source}
  let V : Set Y := g ⁻¹' e.target
  have hU : IsOpen U := e.open_source.preimage
    (continuous_snd.comp continuous_subtype_val)
  have hV : IsOpen V := e.open_target.preimage hg
  have hv (p : U) : g p.val.val.1 ∈ e.target := by
    rw [p.val.property, congrFun hfe p.val.val.2]
    exact e.map_source p.property
  let a : U ≃ V :=
    { toFun := fun p => ⟨p.val.val.1, hv p⟩
      invFun := fun y => ⟨⟨(y.val, e.symm (g y.val)), by
        rw [congrFun hfe _, e.right_inv y.property]⟩, e.map_target y.property⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        change (p.val.val.1, e.symm (g p.val.val.1)) = p.val.val
        apply Prod.ext
        · rfl
        · change e.symm (g p.val.val.1) = p.val.val.2
          rw [p.val.property, congrFun hfe _, e.left_inv p.property]
      right_inv := fun _ => Subtype.ext rfl }
  have ha : Continuous a := by
    exact ((continuous_fst.comp continuous_subtype_val).comp
      continuous_subtype_val).subtype_mk _
  have hai : Continuous a.symm := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_subtype_val
    exact e.continuousOn_invFun.comp_continuous
      (hg.comp continuous_subtype_val) (fun y => y.property)
  let H : U ≃ₜ V := ⟨a, ha, hai⟩
  exact ⟨U, hU.mem_nhds he,
    hV.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding⟩

