import Submission.P2M.Context_3942fa7695d3479b97cbdb841157a04a
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories
import Mathlib.Topology.Homeomorph.Defs
                                                                       
                                       

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_5c9a616f8a2345ef8ac52de94f379f93.solution {B : Type*} [TopologicalSpace B] (b : ℂ) (φ : B → CP2)
    (hφ : Continuous φ) :
    ∃ e : B ≃ₜ AnchoredProjectiveHistory b φ 0,
      (∀ z, e z = anchoredHistoryZero φ z) ∧
      ∀ x, e.symm x = anchoredHistoryParameter x := by
  let e : B ≃ AnchoredProjectiveHistory b φ 0 := {
    toFun := anchoredHistoryZero φ
    invFun := anchoredHistoryParameter
    left_inv := fun _ => rfl
    right_inv := by
      intro x
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        funext i
        have hi : i = Fin.last 0 := Fin.ext (by omega)
        subst i
        exact x.property.symm }
  have he : Continuous e := by
    apply Continuous.subtype_mk
    apply continuous_id.prodMk
    apply Continuous.subtype_mk
    exact continuous_pi (fun _ => hφ)
  have hi : Continuous e.symm := continuous_fst.comp continuous_subtype_val
  exact ⟨⟨e, he, hi⟩, fun _ => rfl, fun _ => rfl⟩

