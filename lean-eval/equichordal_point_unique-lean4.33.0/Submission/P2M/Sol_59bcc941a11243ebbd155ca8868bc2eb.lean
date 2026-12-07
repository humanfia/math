import Submission.P2M.Context_113d4329e66b4717b237ab98c0b6c063
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
                                                         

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

private theorem boundary_point_pi_eq
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (hclosed : IsClosed C)
    (p q : Plane) (x : ℂ) (hpaxis : complexifyPoint p = (x, 0))
    (hqC : q ∈ C) (hqHorn : complexifyPoint q ∈ R.horn)
    (hπHorn : R.π (complexifyPoint q) ∈ R.horn)
    (hrealInvariant : ∀ q ∈ C, complexifyPoint q ∈ R.horn →
      ∃ q' ∈ C, D.T (complexifyPoint q) = complexifyPoint q' ∧
        complexifyPoint q' ∈ R.horn)
    (haxisUnique : C ∩ complexifyPoint ⁻¹'
      (R.horn ∩ ({z | z.2 = 0} : Set AffinePoint)) = {p}) :
    R.π (complexifyPoint q) = (x, 0) := by
  let z : AffinePoint := complexifyPoint q
  have hiter : ∀ n : ℕ, ∃ qn ∈ C,
      (D.T^[n]) z = complexifyPoint qn ∧ (D.T^[n]) z ∈ R.horn := by
    intro n
    induction n with
    | zero => exact ⟨q, hqC, by simp [z], by simpa [z]⟩
    | succ n ih =>
        obtain ⟨qn, hqnC, hqnEq, hqnHorn⟩ := ih
        obtain ⟨qn', hqn'C, hT, hqn'Horn⟩ :=
          hrealInvariant qn hqnC (by simpa [hqnEq] using hqnHorn)
        refine ⟨qn', hqn'C, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hqnEq, hT]
        · rw [Function.iterate_succ_apply', hqnEq, hT]
          exact hqn'Horn
  have hrealMem : ∀ n : ℕ,
      realifyPoint ((D.T^[n]) z) ∈ C := by
    intro n
    obtain ⟨qn, hqnC, hqnEq, _⟩ := hiter n
    rw [hqnEq, realifyPoint_complexifyPoint]
    exact hqnC
  have hrealTendsto : Tendsto
      (fun n : ℕ ↦ realifyPoint ((D.T^[n]) z)) atTop
      (𝓝 (realifyPoint (R.π z))) := by
    have hcont : Continuous realifyPoint := by
      rw [← funext realifyPointCLM_apply]
      exact realifyPointCLM.continuous
    exact hcont.continuousAt.tendsto.comp (R.iterate_limit z hqHorn)
  have hlimitC : realifyPoint (R.π z) ∈ C :=
    hclosed.mem_of_tendsto hrealTendsto (Eventually.of_forall hrealMem)
  have hroundtrip : complexifyPoint (realifyPoint (R.π z)) = R.π z := by
    have hcompCont : Continuous complexifyPoint := by
      rw [← funext complexifyPointCLM_apply]
      exact complexifyPointCLM.continuous
    have hcompLim : Tendsto
        (fun n : ℕ ↦ complexifyPoint (realifyPoint ((D.T^[n]) z))) atTop
        (𝓝 (complexifyPoint (realifyPoint (R.π z)))) :=
      hcompCont.continuousAt.tendsto.comp hrealTendsto
    have hevent : (fun n : ℕ ↦
        complexifyPoint (realifyPoint ((D.T^[n]) z))) =ᶠ[atTop]
        (fun n : ℕ ↦ (D.T^[n]) z) := by
      filter_upwards [] with n
      obtain ⟨qn, _, hqnEq, _⟩ := hiter n
      rw [hqnEq, realifyPoint_complexifyPoint]
    exact tendsto_nhds_unique (hcompLim.congr' hevent)
      (R.iterate_limit z hqHorn)
  have hlimitAxis : realifyPoint (R.π z) ∈
      complexifyPoint ⁻¹' (R.horn ∩ ({w | w.2 = 0} : Set AffinePoint)) := by
    show complexifyPoint (realifyPoint (R.π z)) ∈
      R.horn ∩ ({w | w.2 = 0} : Set AffinePoint)
    rw [hroundtrip]
    exact ⟨hπHorn, R.π_second_zero z hqHorn⟩
  have hlimEq : realifyPoint (R.π z) = p := by
    have hm : realifyPoint (R.π z) ∈
        C ∩ complexifyPoint ⁻¹'
          (R.horn ∩ ({w | w.2 = 0} : Set AffinePoint)) :=
      ⟨hlimitC, hlimitAxis⟩
    rw [haxisUnique] at hm
    simpa using hm
  rw [← hpaxis, ← hlimEq, hroundtrip]

theorem _root_.P2M_Sol_59bcc941a11243ebbd155ca8868bc2eb.solution
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (hclosed : IsClosed C)
    (p : Plane) (x : ℂ)
    (hpaxis : complexifyPoint p = (x, 0))
    (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner)
    (hrealInvariant : ∀ q ∈ C, complexifyPoint q ∈ R.horn →
      ∃ q' ∈ C, D.T (complexifyPoint q) = complexifyPoint q' ∧
        complexifyPoint q' ∈ R.horn)
    (haxisUnique : C ∩ complexifyPoint ⁻¹'
      (R.horn ∩ ({z | z.2 = 0} : Set AffinePoint)) = {p}) :
    ∀ᶠ q in 𝓝[C] p, R.π (complexifyPoint q) = (x, 0) := by
  have hxcoe : (x.re : ℂ) = x := by
    apply Complex.ext
    · simp
    · simpa using hxreal.symm
  have haHorn : (x, (0 : ℂ)) ∈ R.horn := by
    simpa [hxcoe] using R.inner_axis_subset x.re hxinner
  have hπa : R.π (x, (0 : ℂ)) = (x, 0) := by
    simpa [hxcoe] using R.π_axis x.re hxinner
  have hcompT : Tendsto complexifyPoint (𝓝[C] p) (𝓝 (x, 0)) := by
    have ht : Tendsto complexifyPoint (𝓝 p)
        (𝓝 (complexifyPoint p)) := by
      rw [← funext complexifyPointCLM_apply]
      exact complexifyPointCLM.continuous.continuousAt
    rw [hpaxis] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hπT : Tendsto (fun q ↦ R.π (complexifyPoint q))
      (𝓝[C] p) (𝓝 (x, 0)) := by
    have ht := (R.π_analytic (x, 0) haHorn).continuousAt.tendsto.comp hcompT
    change Tendsto (R.π ∘ complexifyPoint) (𝓝[C] p) (𝓝 (x, 0))
    simpa only [hπa] using ht
  have hqHorn : ∀ᶠ q in 𝓝[C] p, complexifyPoint q ∈ R.horn :=
    hcompT.eventually (R.horn_open.mem_nhds haHorn)
  have hπHorn : ∀ᶠ q in 𝓝[C] p,
      R.π (complexifyPoint q) ∈ R.horn :=
    hπT.eventually (R.horn_open.mem_nhds haHorn)
  filter_upwards [eventually_mem_nhdsWithin, hqHorn, hπHorn] with q hqC hqH hπH
  exact boundary_point_pi_eq D R C hclosed p q x hpaxis hqC hqH hπH
    hrealInvariant haxisUnique


