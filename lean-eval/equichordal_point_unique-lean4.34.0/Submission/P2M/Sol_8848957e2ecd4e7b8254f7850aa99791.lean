import Submission.P2M.Context_7b0f7731d509457b9bddb3ffff707f18
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts
import Submission.Theorems.Thm_Geometry_Equichordal_strongBoundaryGerm_eventually_mem_fibre
import Submission.Theorems.Thm_Geometry_Equichordal_exists_symmetric_fixed_line_fibre
import Submission.Theorems.Thm_Geometry_Equichordal_exists_circle_local_param
import Submission.Theorems.Thm_Geometry_Equichordal_map_nhds_eq_of_continuous_locally_injective_real
import Mathlib.Tactic.FinCases
                                                                  
                                                                                
                                                                          
                                                                  
                                                                                         
                              

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

private abbrev yCoord (p : Plane) : ℝ := p 1

private noncomputable def realifyPointCLM : AffinePoint →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      Fin.cases
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
        (fun _ => Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) i)

private theorem realifyPointCLM_apply (z : AffinePoint) :
    realifyPointCLM z = realifyPoint z := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i
  · simp [realifyPointCLM, realifyPoint]
  · change z.2.re = z.2.re
    rfl

private theorem realifyPoint_complexifyPoint (p : Plane) :
    realifyPoint (complexifyPoint p) = p := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [realifyPoint, complexifyPoint]

private theorem yCoord_realifyPoint (z : AffinePoint) :
    yCoord (realifyPoint z) = z.2.re := by
  simp [yCoord, realifyPoint]

private theorem realifyPoint_analytic :
    AnalyticOnNhd ℝ realifyPoint Set.univ := by
  intro z hz
  have heq : (realifyPointCLM : AffinePoint → Plane) = realifyPoint :=
    funext realifyPointCLM_apply
  rw [← heq]
  exact realifyPointCLM.analyticAt z

private noncomputable def complexifyPointCLM : Plane →L[ℝ] AffinePoint :=
  (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)).prod
    (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap))

private theorem complexifyPointCLM_apply (p : Plane) :
    complexifyPointCLM p = complexifyPoint p := by
  ext <;> simp [complexifyPointCLM, complexifyPoint]

private theorem complexifyPoint_analytic :
    AnalyticOnNhd ℝ complexifyPoint Set.univ := by
  intro p hp
  have heq : (complexifyPointCLM : Plane → AffinePoint) = complexifyPoint :=
    funext complexifyPointCLM_apply
  rw [← heq]
  exact complexifyPointCLM.analyticAt p

theorem _root_.P2M_Sol_8848957e2ecd4e7b8254f7850aa99791.solution
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (p : Plane) (x : ℂ)
    (hp : p ∈ C) (hcircle : Nonempty (C ≃ₜ Circle))
    (hpaxis : complexifyPoint p = (x, 0))
    (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner)
    (hstrong : StrongBoundaryGermAt D R C p x) :
    Nonempty (RegularBoundaryGermAt C p) := by
  obtain ⟨A, _⟩ := exists_symmetric_fixed_line_fibre D R x hxreal hxinner
  obtain ⟨q, hqCont, hq0, hqMap, hqInj⟩ := exists_circle_local_param C p hp hcircle
  let η : ℝ → ℝ := fun s ↦ yCoord (q s)
  have hηCont : Continuous η := by
    let yCLM : Plane →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
    have hyCLM (q : Plane) : yCLM q = yCoord q := by
      simp [yCLM, yCoord]
    have heq : (yCLM : Plane → ℝ) = yCoord := funext hyCLM
    change Continuous (yCoord ∘ q)
    rw [← heq]
    exact yCLM.continuous.comp hqCont
  have hQComplexTendsto : Tendsto (fun s ↦ complexifyPoint (q s))
      (nhds 0) (nhds (x, 0)) := by
    have hcomp : Continuous (fun s ↦ complexifyPoint (q s)) := by
      rw [← funext complexifyPointCLM_apply]
      exact complexifyPointCLM.continuous.comp hqCont
    have ht : Tendsto (fun s ↦ complexifyPoint (q s)) (nhds 0)
        (nhds (complexifyPoint (q 0))) :=
      hcomp.continuousAt (x := (0 : ℝ))
    rw [hq0, hpaxis] at ht
    exact ht
  have hpi := strongBoundaryGerm_eventually_mem_fibre
    D R C p x hstrong
  rw [← hqMap, Filter.eventually_map] at hpi
  have hlocal := hQComplexTendsto.eventually A.local_inverse
  have hΓηQ : ∀ᶠ s in nhds (0 : ℝ),
      A.Γ (η s : ℂ) = complexifyPoint (q s) := by
    filter_upwards [hpi, hlocal] with s hs hloc
    apply hloc.mp
    simpa using congrArg Prod.fst hs.2
  have hη0 : η 0 = 0 := by
    have hy : (yCoord p : ℂ) = 0 := congrArg Prod.snd hpaxis
    have hyr : yCoord p = 0 := Complex.ofReal_injective hy
    simp [η, hq0, hyr]
  have hηLocalInjective : ∃ U ∈ nhds (0 : ℝ), Set.InjOn η U := by
    obtain ⟨U, hU, hUinj⟩ := hqInj
    let V : Set ℝ :=
      {s | A.Γ (η s : ℂ) = complexifyPoint (q s)}
    have hV : V ∈ nhds (0 : ℝ) := hΓηQ
    refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
    intro s hs t ht hst
    apply hUinj hs.1 ht.1
    have hc : complexifyPoint (q s) = complexifyPoint (q t) := by
      rw [← hs.2, ← ht.2, hst]
    calc
      q s = realifyPoint (complexifyPoint (q s)) :=
        (realifyPoint_complexifyPoint _).symm
      _ = realifyPoint (complexifyPoint (q t)) :=
        congrArg realifyPoint hc
      _ = q t := realifyPoint_complexifyPoint _
  have hηMap : Filter.map η (nhds 0) = nhds 0 := by
    rw [map_nhds_eq_of_continuous_locally_injective_real hηCont hηLocalInjective, hη0]
  let γ : ℝ → Plane := fun t ↦ realifyPoint (A.Γ (t : ℂ))
  have hγAnalytic : AnalyticAt ℝ γ 0 := by
    have hΓReal : AnalyticAt ℝ A.Γ (0 : ℂ) := A.analytic.restrictScalars
    have hOfReal : AnalyticAt ℝ (Complex.ofRealCLM : ℝ → ℂ) 0 :=
      Complex.ofRealCLM.analyticAt 0
    have hcomp : AnalyticAt ℝ
        (A.Γ ∘ (Complex.ofRealCLM : ℝ → ℂ)) 0 :=
      hΓReal.comp_of_eq hOfReal (by simp)
    have hreal : AnalyticAt ℝ realifyPoint (A.Γ 0) := by
      rw [← funext realifyPointCLM_apply]
      exact realifyPointCLM.analyticAt _
    have hall := hreal.comp_of_eq hcomp (by simp)
    simpa [γ, Function.comp_def] using hall
  have hγ0 : γ 0 = p := by
    dsimp [γ]
    rw [A.center, ← hpaxis, realifyPoint_complexifyPoint]
  have hγηQ : ∀ᶠ s in nhds (0 : ℝ), γ (η s) = q s := by
    filter_upwards [hΓηQ] with s hs
    dsimp [γ]
    rw [hs, realifyPoint_complexifyPoint]
  have hγMap : Filter.map γ (nhds 0) = nhdsWithin p C := by
    calc
      Filter.map γ (nhds 0) = Filter.map γ (Filter.map η (nhds 0)) := by
        rw [hηMap]
      _ = Filter.map (γ ∘ η) (nhds 0) := by rw [Filter.map_map]
      _ = Filter.map q (nhds 0) := Filter.map_congr hγηQ
      _ = nhdsWithin p C := hqMap
  have hsecond : ∀ᶠ t : ℝ in nhds 0,
      A.Γ (t : ℂ) = ((A.Γ (t : ℂ)).1, (t : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.eventually A.second
  have hyCoord : ∀ᶠ t : ℝ in nhds 0, yCoord (γ t) = t := by
    filter_upwards [hsecond] with t ht
    dsimp [γ]
    rw [yCoord_realifyPoint,
      show (A.Γ (t : ℂ)).2 = (t : ℂ) from congrArg Prod.snd ht]
    simp
  exact ⟨⟨γ, hγAnalytic, hγ0, hγMap, hyCoord⟩⟩


