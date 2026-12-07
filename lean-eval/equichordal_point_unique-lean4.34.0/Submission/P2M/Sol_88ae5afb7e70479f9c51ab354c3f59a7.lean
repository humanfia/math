import Submission.P2M.Context_eaed4e25ad664a66875623a1f8003990
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
                                                         
                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set

private def xCoord (p : Plane) : ℝ := p 0
private def yCoord (p : Plane) : ℝ := p 1

@[simp] private theorem affineReflectHorizontal_involutive
    (z : AffinePoint) :
    affineReflectHorizontal (affineReflectHorizontal z) = z := by
  simp [affineReflectHorizontal]

private theorem affineReflectHorizontal_continuous :
    Continuous affineReflectHorizontal := by
  unfold affineReflectHorizontal
  fun_prop

private theorem complexifyPoint_reflectHorizontal (p : Plane) :
    complexifyPoint (reflectHorizontal p) =
      affineReflectHorizontal (complexifyPoint p) := by
  apply Prod.ext
  · simp [complexifyPoint, reflectHorizontal]
    rfl
  · simp [complexifyPoint, reflectHorizontal]
    rfl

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

theorem _root_.P2M_Sol_88ae5afb7e70479f9c51ab354c3f59a7.solution
    (T : AffinePoint → AffinePoint) (x₀ ρ : ℝ) (hρ : 0 < ρ)
    (hT : AnalyticAt ℂ T ((x₀ : ℂ), 0))
    (hfix : ∀ᶠ (x : ℝ) in nhds x₀,
      T ((x : ℂ), 0) = ((x : ℂ), 0))
    (hreflect : ∀ z, T (z.1, -z.2) = ((T z).1, -(T z).2))
    (hnormal : ‖fderiv ℂ T ((x₀ : ℂ), 0) (0, 1)‖ < 1) :
    ∃ D : FixedLineAnalyticInput, D.T = T ∧ D.inner = {x₀} ∧
      D.tube ⊆ realifyPoint ⁻¹' Metric.ball (axisPoint x₀) ρ := by
  let σ : AffinePoint → AffinePoint := fun z ↦ (z.1, -z.2)
  let analyticSet : Set AffinePoint := {z | AnalyticAt ℂ T z}
  let tube : Set AffinePoint :=
    (analyticSet ∩ σ ⁻¹' analyticSet) ∩
      realifyPoint ⁻¹' Metric.ball (axisPoint x₀) ρ
  have hσCont : Continuous σ := by
    dsimp [σ]
    fun_prop
  have htubeOpen : IsOpen tube := by
    exact ((isOpen_analyticAt ℂ T).inter
      ((isOpen_analyticAt ℂ T).preimage hσCont)).inter
        (Metric.isOpen_ball.preimage (by
          rw [← funext realifyPointCLM_apply]
          exact realifyPointCLM.continuous))
  have haTube : ((x₀ : ℂ), (0 : ℂ)) ∈ tube := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change AnalyticAt ℂ T ((x₀ : ℂ), 0)
      exact hT
    · change σ ((x₀ : ℂ), 0) ∈ analyticSet
      change AnalyticAt ℂ T (σ ((x₀ : ℂ), 0))
      simpa [σ] using hT
    · change realifyPoint (complexifyPoint (axisPoint x₀)) ∈
        Metric.ball (axisPoint x₀) ρ
      rw [realifyPoint_complexifyPoint]
      simp [hρ]
  have hlineCont : ContinuousAt
      (fun x : ℝ ↦ ((x : ℂ), (0 : ℂ))) x₀ := by
    fun_prop
  have haxisTube : ∀ᶠ (x : ℝ) in nhds x₀,
      ((x : ℂ), (0 : ℂ)) ∈ tube :=
    hlineCont.eventually (htubeOpen.mem_nhds haTube)
  let m : ℝ := ‖fderiv ℂ T ((x₀ : ℂ), 0) (0, 1)‖
  let q : ℝ := (m + 1) / 2
  have hm0 : 0 ≤ m := norm_nonneg _
  have hmq : m < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q, m]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hderCont : ContinuousAt (fderiv ℂ T) ((x₀ : ℂ), 0) :=
    hT.fderiv.continuousAt
  have hderLineComp : ContinuousAt
      ((fderiv ℂ T) ∘ fun x : ℝ ↦ ((x : ℂ), (0 : ℂ))) x₀ :=
    ContinuousAt.comp hderCont hlineCont
  have hderLine : ContinuousAt
      (fun x : ℝ ↦ fderiv ℂ T ((x : ℂ), 0)) x₀ := by
    simpa only [Function.comp_def] using hderLineComp
  have hnormalCont : ContinuousAt
      (fun x : ℝ ↦ ‖fderiv ℂ T ((x : ℂ), 0) (0, 1)‖) x₀ := by
    exact continuous_norm.continuousAt.comp
      (hderLine.clm_apply continuousAt_const)
  have hnormalEventually : ∀ᶠ (x : ℝ) in nhds x₀,
      ‖fderiv ℂ T ((x : ℂ), 0) (0, 1)‖ < q := by
    exact hnormalCont.eventually (Iio_mem_nhds hmq)
  have hall : ∀ᶠ (x : ℝ) in nhds x₀,
      T ((x : ℂ), 0) = ((x : ℂ), 0) ∧
      ((x : ℂ), (0 : ℂ)) ∈ tube ∧
      ‖fderiv ℂ T ((x : ℂ), 0) (0, 1)‖ < q :=
    hfix.and (haxisTube.and hnormalEventually)
  have hallSet : {x : ℝ |
      T ((x : ℂ), 0) = ((x : ℂ), 0) ∧
      ((x : ℂ), (0 : ℂ)) ∈ tube ∧
      ‖fderiv ℂ T ((x : ℂ), 0) (0, 1)‖ < q} ∈ nhds x₀ := hall
  rw [Metric.mem_nhds_iff] at hallSet
  obtain ⟨r, hr, hrSub⟩ := hallSet
  let outer : Set ℝ := Metric.ball x₀ r
  let inner : Set ℝ := {x₀}
  refine ⟨{
    outer := outer
    outer_open := Metric.isOpen_ball
    inner := inner
    inner_compact := isCompact_singleton
    inner_nonempty := Set.singleton_nonempty _
    inner_subset_outer := ?_
    T := T
    tube := tube
    tube_open := htubeOpen
    axis_outer_subset_tube := ?_
    analytic_T := ?_
    fixes_axis := ?_
    reflection := ?_
    q := q
    q_bounds := ⟨hq0, hq1⟩
    normal_bound := ?_ }, rfl, rfl, ?_⟩
  · intro x hx
    have hx0 : x = x₀ := by simpa [inner] using hx
    subst x
    rw [Metric.isOpen_ball.interior_eq]
    simp [hr]
  · rintro z ⟨hz2, hzo, hzim⟩
    have hzreal : z.1 = (z.1.re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hzim
    have hzEq : z = ((z.1.re : ℂ), (0 : ℂ)) := by
      apply Prod.ext
      · exact hzreal
      · exact hz2
    rw [hzEq]
    exact (hrSub hzo).2.1
  · intro z hz
    exact hz.1.1
  · intro x hx
    exact (hrSub hx).1
  · intro z hz
    exact hreflect z
  · intro x hx
    exact (hrSub hx).2.2.le
  · intro z hz
    exact hz.2


