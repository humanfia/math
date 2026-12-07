import Submission.P2M.Context_a54ee165a1a340c0afdf7cc7ceb4b12d
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts
                                                                  

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

private abbrev yCoord (p : Plane) : ℝ := p 1

private theorem yCoord_analyticAt (p : Plane) :
    AnalyticAt ℝ yCoord p := by
  let yCLM : Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have heq : (yCLM : Plane → ℝ) = yCoord := by
    funext q
    simp [yCLM, yCoord]
  rw [← heq]
  exact yCLM.analyticAt p

theorem _root_.P2M_Sol_1d2e55f5b12647a28bbfc5c6cd3507a5.solution
    (C : Set Plane) (p : Plane) (hp : p ∈ C)
    (G : RegularBoundaryGermAt C p) :
    ∃ D : BoundaryAnalyticChart C, D.center = ⟨p, hp⟩ := by
  classical
  obtain ⟨εa, hεa, hγAnalytic⟩ :=
    G.analytic.exists_ball_analyticOnNhd
  have hmem : ∀ᶠ t : ℝ in nhds 0, G.parametrization t ∈ C := by
    change C ∈ Filter.map G.parametrization (nhds 0)
    rw [G.map_nhds]
    exact self_mem_nhdsWithin
  have hgood : ∀ᶠ t : ℝ in nhds 0,
      yCoord (G.parametrization t) = t ∧ G.parametrization t ∈ C :=
    G.yCoord_eq.and hmem
  have hgoodSet : {t : ℝ |
      yCoord (G.parametrization t) = t ∧ G.parametrization t ∈ C} ∈
      nhds 0 := hgood
  rw [Metric.mem_nhds_iff] at hgoodSet
  obtain ⟨εg, hεg, hεgSub⟩ := hgoodSet
  let r : ℝ := min εa εg
  have hr : 0 < r := lt_min hεa hεg
  let U₀ : Set ℝ := Metric.ball 0 r
  have hU₀open : IsOpen U₀ := Metric.isOpen_ball
  have h0U₀ : (0 : ℝ) ∈ U₀ := Metric.mem_ball_self hr
  have hU₀Analytic : AnalyticOnNhd ℝ G.parametrization U₀ :=
    hγAnalytic.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hU₀good : ∀ t ∈ U₀,
      yCoord (G.parametrization t) = t ∧ G.parametrization t ∈ C := by
    intro t ht
    exact hεgSub (Metric.ball_subset_ball (min_le_right _ _) ht)
  have himageNhd : G.parametrization '' U₀ ∈ nhdsWithin p C := by
    rw [← G.map_nhds]
    change G.parametrization ⁻¹' (G.parametrization '' U₀) ∈ nhds 0
    exact mem_of_superset (Metric.ball_mem_nhds 0 hr)
      (fun t ht ↦ ⟨t, ht, rfl⟩)
  obtain ⟨V, hVopen, hpV, hVsub⟩ := mem_nhdsWithin.mp himageNhd
  let source : Set ℝ := U₀ ∩ G.parametrization ⁻¹' V
  have hsourceOpen : IsOpen source :=
    hU₀Analytic.continuousOn.isOpen_inter_preimage hU₀open hVopen
  have h0source : (0 : ℝ) ∈ source := by
    refine ⟨h0U₀, ?_⟩
    change G.parametrization 0 ∈ V
    simpa only [G.center] using hpV
  let target : Set C := {q | q.1 ∈ V}
  have htargetOpen : IsOpen target :=
    hVopen.preimage continuous_subtype_val
  let parametrization : ℝ → Plane := fun t ↦
    if t ∈ source then G.parametrization t else p
  have hparamMem : ∀ t, parametrization t ∈ C := by
    intro t
    by_cases ht : t ∈ source
    · simp only [parametrization, if_pos ht]
      exact (hU₀good t ht.1).2
    · simp only [parametrization, if_neg ht]
      exact hp
  have hparamAnalytic : AnalyticOnNhd ℝ parametrization source := by
    intro t ht
    have hsourceNhd : ∀ᶠ s in nhds t, s ∈ source :=
      hsourceOpen.mem_nhds ht
    have hevent : parametrization =ᶠ[nhds t] G.parametrization :=
      hsourceNhd.mono fun s hs ↦ by
        simp only [parametrization, if_pos hs]
    exact (hU₀Analytic t ht.1).congr hevent.symm
  refine ⟨{
    source := source
    source_open := hsourceOpen
    target := target
    target_open := htargetOpen
    center := ⟨p, hp⟩
    center_mem_target := by
      change p ∈ V
      exact hpV
    parametrization := parametrization
    parametrization_mem := hparamMem
    coordinate := yCoord
    parametrization_analytic := hparamAnalytic
    coordinate_analytic := fun q _ ↦ yCoord_analyticAt q.1
    parametrization_target := ?_
    coordinate_source := ?_
    coordinate_parametrization := ?_
    parametrization_coordinate := ?_ }, rfl⟩
  · intro t ht
    change parametrization t ∈ V
    simp only [parametrization, if_pos ht]
    exact ht.2
  · intro q hq
    change q.1 ∈ V at hq
    have hqImage : q.1 ∈ G.parametrization '' U₀ :=
      hVsub ⟨hq, q.2⟩
    obtain ⟨t, htU₀, htq⟩ := hqImage
    have hcoord : yCoord q.1 = t := by
      rw [← htq]
      exact (hU₀good t htU₀).1
    rw [hcoord]
    refine ⟨htU₀, ?_⟩
    change G.parametrization t ∈ V
    rw [htq]
    exact hq
  · intro t ht
    simp only [parametrization, if_pos ht]
    exact (hU₀good t ht.1).1
  · intro q hq
    change q.1 ∈ V at hq
    have hqImage : q.1 ∈ G.parametrization '' U₀ :=
      hVsub ⟨hq, q.2⟩
    obtain ⟨t, htU₀, htq⟩ := hqImage
    have hcoord : yCoord q.1 = t := by
      rw [← htq]
      exact (hU₀good t htU₀).1
    have htsource : t ∈ source := by
      refine ⟨htU₀, ?_⟩
      change G.parametrization t ∈ V
      rw [htq]
      exact hq
    rw [hcoord]
    simp only [parametrization, if_pos htsource, htq]


