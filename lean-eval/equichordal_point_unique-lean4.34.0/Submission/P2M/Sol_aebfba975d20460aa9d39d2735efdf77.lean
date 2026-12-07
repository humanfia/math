import Submission.P2M.Context_2ba02b79ec0a41138b203f5b23e69dc6
import Submission.Theorems.Thm_Geometry_Equichordal_finite_continuous_graphs_trivialization
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order
                                                                                
                                      
                                         
                             

open Set Topology

theorem _root_.P2M_Sol_aebfba975d20460aa9d39d2735efdf77.solution {ι B X : Type*} [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace B] [TopologicalSpace X] [T2Space X]
    (p : X → B) (hp : Continuous p) (s : ι → B → X)
    (hs : ∀ i, Continuous (s i)) (hsection : ∀ i z, p (s i z) = z)
    (hinj : ∀ z, Function.Injective (fun i => s i z))
    (hfull : ∀ x, ∃ i, s i (p x) = x) :
    (∃ e : (ι × B) ≃ₜ X, ∀ i z, e (i, z) = s i z) ∧
      IsProperMap p ∧ IsCoveringMap p := by
  let G := {v : B × X | ∃ i, s i v.1 = v.2}
  let a : X ≃ₜ G := {
    toFun := fun x => ⟨(p x, x), hfull x⟩
    invFun := fun v => v.val.2
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨z, x⟩, i, h⟩
      apply Subtype.ext
      apply Prod.ext
      · change p x = z
        change s i z = x at h
        rw [← h, hsection]
      · rfl
    continuous_toFun := (hp.prodMk continuous_id).subtype_mk _
    continuous_invFun := continuous_snd.comp continuous_subtype_val }
  obtain ⟨b, hb⟩ := Geometry.Equichordal.finite_continuous_graphs_trivialization s hs hinj
  let e := b.trans a.symm
  have he (i : ι) (z : B) : e (i, z) = s i z := by
    change (b (i, z)).val.2 = s i z
    rw [hb]
  have hproj : p = Prod.snd ∘ e.symm := by
    funext x
    obtain ⟨⟨i, z⟩, rfl⟩ := e.surjective x
    change p (e (i, z)) = (e.symm (e (i, z))).2
    rw [e.symm_apply_apply, he, hsection]
  refine ⟨⟨e, he⟩, ?_, ?_⟩
  · rw [hproj]
    exact isProperMap_snd_of_compactSpace.comp e.symm.isProperMap
  · rw [hproj]
    intro z
    have H : IsEvenlyCovered (Prod.snd : ι × B → B) z ι := by
      refine ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ, ?_, ?_⟩
      · exact ((Homeomorph.Set.univ (ι × B)).trans (Homeomorph.prodComm ι B)).trans
          ((Homeomorph.Set.univ B).symm.prodCongr (Homeomorph.refl ι))
      · intro v
        rfl
    exact (H.comp_homeomorph e.symm).to_isEvenlyCovered_preimage

