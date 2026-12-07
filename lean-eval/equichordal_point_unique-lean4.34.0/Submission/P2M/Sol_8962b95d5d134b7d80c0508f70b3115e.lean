import Submission.P2M.Context_dccee4dfe1da4b029eb99c8f5fc66927
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts
                                                                  

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

namespace Geometry.Equichordal

private noncomputable def BoundaryAnalyticChart.toOpenPartialHomeomorph
    {C : Set Plane} (D : BoundaryAnalyticChart C) :
    OpenPartialHomeomorph ℝ C where
  toFun := fun t ↦ ⟨D.parametrization t, D.parametrization_mem t⟩
  invFun := fun q ↦ D.coordinate q.1
  source := D.source
  target := D.target
  map_source' t ht := D.parametrization_target t ht
  map_target' q hq := D.coordinate_source q hq
  left_inv' t ht := D.coordinate_parametrization t ht
  right_inv' q hq := Subtype.ext (D.parametrization_coordinate q hq)
  open_source := D.source_open
  open_target := D.target_open
  continuousOn_toFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hcoordinates : ContinuousOn
        (fun t ↦ fun i : Fin 2 ↦ D.parametrization t i) D.source := by
      apply continuousOn_pi.mpr
      intro i t ht
      have heval : AnalyticAt ℝ (fun q : Plane ↦ q i)
          (D.parametrization t) := by
        let evalCLM : Plane →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj
            (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
            (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
        have heq : (evalCLM : Plane → ℝ) = fun q ↦ q i := by
          funext q
          simp [evalCLM]
        rw [← heq]
        exact evalCLM.analyticAt _
      exact (heval.comp (D.parametrization_analytic t ht)).continuousAt
        |>.continuousWithinAt
    have htoLp : ContinuousOn
        (fun t ↦ WithLp.toLp 2
          (fun i : Fin 2 ↦ D.parametrization t i)) D.source :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn'
        hcoordinates
    convert htoLp using 1
    ext t i
    rfl
  continuousOn_invFun := by
    intro q hq
    have hcomp : ContinuousAt
        (D.coordinate ∘ ((↑) : C → Plane)) q :=
      (D.coordinate_analytic q hq).continuousAt.comp
        continuousAt_subtype_val
    exact hcomp.continuousWithinAt

@[simp] private theorem BoundaryAnalyticChart.toOpenPartialHomeomorph_source
    {C : Set Plane} (D : BoundaryAnalyticChart C) :
    D.toOpenPartialHomeomorph.source = D.source := rfl

@[simp] private theorem BoundaryAnalyticChart.toOpenPartialHomeomorph_target
    {C : Set Plane} (D : BoundaryAnalyticChart C) :
    D.toOpenPartialHomeomorph.target = D.target := rfl

@[simp] private theorem BoundaryAnalyticChart.toOpenPartialHomeomorph_apply
    {C : Set Plane} (D : BoundaryAnalyticChart C) (t : ℝ) :
    (D.toOpenPartialHomeomorph t).1 = D.parametrization t := rfl

@[simp] private theorem BoundaryAnalyticChart.toOpenPartialHomeomorph_symm_apply
    {C : Set Plane} (D : BoundaryAnalyticChart C) (q : C) :
    D.toOpenPartialHomeomorph.symm q = D.coordinate q.1 := rfl

private theorem BoundaryAnalyticChart.parametrization_injective
    {C : Set Plane} (D : BoundaryAnalyticChart C) :
    Set.InjOn D.parametrization D.source := by
  intro s hs t ht hst
  calc
    s = D.coordinate (D.parametrization s) :=
      (D.coordinate_parametrization s hs).symm
    _ = D.coordinate (D.parametrization t) := congrArg D.coordinate hst
    _ = t := D.coordinate_parametrization t ht

private theorem BoundaryAnalyticChart.parametrization_fderiv_ne_zero
    {C : Set Plane} (D : BoundaryAnalyticChart C)
    (t : ℝ) (ht : t ∈ D.source) :
    fderiv ℝ D.parametrization t ≠ 0 := by
  intro hzero
  let q : C := ⟨D.parametrization t, D.parametrization_mem t⟩
  have hqTarget : q ∈ D.target := D.parametrization_target t ht
  have hparamDiff : DifferentiableAt ℝ D.parametrization t :=
    (D.parametrization_analytic t ht).differentiableAt
  have hcoordDiff : DifferentiableAt ℝ D.coordinate
      (D.parametrization t) :=
    (D.coordinate_analytic q hqTarget).differentiableAt
  have hsourceNhd : ∀ᶠ s in nhds t, s ∈ D.source :=
    D.source_open.mem_nhds ht
  have hevent : (D.coordinate ∘ D.parametrization) =ᶠ[nhds t] id :=
    hsourceNhd.mono fun s hs ↦ by
      change D.coordinate (D.parametrization s) = s
      exact D.coordinate_parametrization s hs
  have hderiv := hevent.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp t hcoordDiff hparamDiff, hzero,
    ContinuousLinearMap.comp_zero, fderiv_id] at hderiv
  have hvalue := congrArg
    (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hderiv
  simp at hvalue

end Geometry.Equichordal

theorem _root_.P2M_Sol_8962b95d5d134b7d80c0508f70b3115e.solution {C : Set Plane} (D : BoundaryAnalyticChart C) :
    ∃ e : OpenPartialHomeomorph ℝ C,
      e.source = D.source ∧ e.target = D.target ∧
      (∀ t : ℝ, (e t).1 = D.parametrization t) ∧
      (∀ q : C, e.symm q = D.coordinate q.1) ∧
      Set.InjOn D.parametrization D.source ∧
      (∀ t ∈ D.source, fderiv ℝ D.parametrization t ≠ 0) ∧
      ∀ (B : BoundaryAnalyticChart C) (t : ℝ), t ∈ D.source →
        (⟨D.parametrization t, D.parametrization_mem t⟩ : C) ∈ B.target →
        AnalyticAt ℝ (B.coordinate ∘ D.parametrization) t := by
  refine ⟨D.toOpenPartialHomeomorph, rfl, rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, D.parametrization_injective,
    D.parametrization_fderiv_ne_zero, ?_⟩
  intro B t ht hB
  have hcoord : AnalyticAt ℝ B.coordinate (D.parametrization t) :=
    B.coordinate_analytic ⟨D.parametrization t, D.parametrization_mem t⟩ hB
  exact AnalyticAt.comp (g := B.coordinate) (f := D.parametrization) (x := t)
    hcoord (D.parametrization_analytic t ht)

