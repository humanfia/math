import Submission.P2M.Context_caf3d28d314145f28256e5521825f1b8
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts
                                                                  

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_cead38a9f0c3409e9478d10ee86ddd6a.solution {C : Set Plane} (D : BoundaryAnalyticChart C)
    (T : C ≃ₜ C) (f g : Plane → Plane)
    (hf : ∀ q : C, (T q : Plane) = f q)
    (hg : ∀ q : C, (T.symm q : Plane) = g q)
    (hfAnalytic : AnalyticOnNhd ℝ f C)
    (hgAnalytic : AnalyticOnNhd ℝ g C) :
    ∃ B : BoundaryAnalyticChart C,
      B.source = D.source ∧ B.target = T ⁻¹' D.target ∧
      B.center = T.symm D.center ∧ B.coordinate = D.coordinate ∘ f ∧
      ∀ t, B.parametrization t = g (D.parametrization t) := by
  let B : BoundaryAnalyticChart C := {
    source := D.source
    source_open := D.source_open
    target := T ⁻¹' D.target
    target_open := D.target_open.preimage T.continuous
    center := T.symm D.center
    center_mem_target := by
      change T (T.symm D.center) ∈ D.target
      rw [T.apply_symm_apply]
      exact D.center_mem_target
    parametrization := fun t ↦
      (T.symm ⟨D.parametrization t, D.parametrization_mem t⟩).1
    parametrization_mem := fun t ↦
      (T.symm ⟨D.parametrization t, D.parametrization_mem t⟩).2
    coordinate := D.coordinate ∘ f
    parametrization_analytic := by
      have heq : (fun t ↦
          (T.symm ⟨D.parametrization t, D.parametrization_mem t⟩).1) =
          g ∘ D.parametrization := by
        funext t
        exact hg _
      rw [heq]
      exact hgAnalytic.comp D.parametrization_analytic
        (fun t _ ↦ D.parametrization_mem t)
    coordinate_analytic := by
      intro q hq
      have hcoord := D.coordinate_analytic (T q) hq
      rw [hf] at hcoord
      exact hcoord.comp (hfAnalytic q q.2)
    parametrization_target := by
      intro t ht
      change T (T.symm ⟨D.parametrization t, D.parametrization_mem t⟩) ∈ D.target
      rw [T.apply_symm_apply]
      exact D.parametrization_target t ht
    coordinate_source := by
      intro q hq
      have h := D.coordinate_source (T q) hq
      simpa only [Function.comp_apply, ← hf] using h
    coordinate_parametrization := by
      intro t ht
      have hcancel := congrArg Subtype.val
        (T.apply_symm_apply ⟨D.parametrization t, D.parametrization_mem t⟩)
      rw [hf] at hcancel
      change D.coordinate
        (f (T.symm ⟨D.parametrization t, D.parametrization_mem t⟩).1) = t
      rw [hcancel]
      exact D.coordinate_parametrization t ht
    parametrization_coordinate := by
      intro q hq
      have hD := D.parametrization_coordinate (T q) hq
      rw [hf] at hD
      have hinner :
          (⟨D.parametrization (D.coordinate (f q)), D.parametrization_mem _⟩ : C) =
          T q := Subtype.ext (hD.trans (hf q).symm)
      change (T.symm
        ⟨D.parametrization (D.coordinate (f q)), D.parametrization_mem _⟩).1 = q.1
      rw [hinner, T.symm_apply_apply] }
  exact ⟨B, rfl, rfl, rfl, rfl, fun t ↦ hg _⟩

