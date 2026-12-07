import Submission.P2M.Context_abc0bf72959a43dc96525f6a06ba06a2
import Mathlib.Topology.Covering.Basic
                                      

open Set Topology

theorem _root_.P2M_Sol_20f0622226da41748e6b8344a18e9810.solution {E X Y : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    (f : E → X) (g : Y → X) (hg : Continuous g)
    (s : Set X) (hf : IsCoveringMapOn f s) :
    IsCoveringMapOn (fun z : {z : Y × E // g z.1 = f z.2} => z.val.1)
      (g ⁻¹' s) := by
  intro y hy
  obtain ⟨hI, U, hyU, hU, hfU, H, hH⟩ := hf (g y) hy
  let := hI
  let P := {z : Y × E // g z.1 = f z.2}
  let pr : P → Y := fun z => z.val.1
  let V := g ⁻¹' U
  have hV : IsOpen V := hU.preimage hg
  have hin (z : pr ⁻¹' V) : f z.val.val.2 ∈ U := by
    rw [← z.val.prop]
    exact z.prop
  let a (z : pr ⁻¹' V) : f ⁻¹' U := ⟨z.val.val.2, hin z⟩
  let c (w : V × (f ⁻¹' {g y})) : U × (f ⁻¹' {g y}) :=
    (⟨g w.1.val, w.1.prop⟩, w.2)
  have hi (w : V × (f ⁻¹' {g y})) : g w.1.val = f (H.symm (c w)).val := by
    have h := hH (H.symm (c w))
    simpa [c] using h
  let K : (pr ⁻¹' V) ≃ₜ V × (f ⁻¹' {g y}) :=
    { toFun z := (⟨z.val.val.1, z.prop⟩, (H (a z)).2)
      invFun w := ⟨⟨(w.1.val, (H.symm (c w)).val), hi w⟩, w.1.prop⟩
      left_inv z := by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        have hc : c (⟨z.val.val.1, z.prop⟩, (H (a z)).2) = H (a z) := by
          apply Prod.ext
          · apply Subtype.ext
            exact z.val.prop.trans (hH (a z)).symm
          · rfl
        change (H.symm (c (⟨z.val.val.1, z.prop⟩, (H (a z)).2))).val = z.val.val.2
        rw [hc, H.symm_apply_apply]
      right_inv w := by
        apply Prod.ext
        · rfl
        change (H (H.symm (c w))).2 = w.2
        rw [H.apply_symm_apply]
      continuous_toFun := by
        dsimp [a, P, pr]
        fun_prop
      continuous_invFun := by
        dsimp [c, P, pr]
        fun_prop }
  have h : IsEvenlyCovered pr y (f ⁻¹' {g y}) :=
    ⟨inferInstance, V, hyU, hV, hV.preimage (by fun_prop), K, fun _ => rfl⟩
  exact h.to_isEvenlyCovered_preimage

