import Submission.Obl.Weinstein__smallCurvaturePrimitive.Coordinates
import Submission.Lib.AveragedRadialGauge

namespace Submission.Obl.Weinstein__smallCurvaturePrimitive

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Bundle Set Filter Metric VectorField MeasureTheory
open scoped Topology ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]

local notation "IB" => 𝓘(ℝ, BoxSpace)
local notation "IR" => 𝓘(ℝ, ℝ)

def df (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  mfderiv I IR f x

def region (c : BoxCover I M) (i : Fin c.size) := c.chart i '' box

theorem region_open (c : BoxCover I M) (i : Fin c.size) : IsOpen (region c i) :=
  (c.chart i).isOpen_image_of_subset_source box_open (fun p hp ↦ (c.smooth i p (box_in_double hp)).1)

theorem pullOne_differential {e : BoxSpace → M} {g : M → ℝ} {p : BoxSpace}
    (he : ContMDiffAt IB I ∞ e p) (hg : ContMDiffAt I IR ∞ g (e p)) :
    pullOne I e (mfderiv I IR g) p = fderiv ℝ (g ∘ e) p := by
  exact ((show fderiv ℝ (g ∘ e) p = mfderiv IB IR (g ∘ e) p from mfderiv_eq_fderiv.symm).trans
    (mfderiv_comp p (hg.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)))).symm

/-- Uniform local gauges on all the chart images. -/
theorem exists_chart_gauges (c : BoxCover I M) : ∃ C > (0:ℝ),
    ∀ (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (B J : ℝ),
    0 < B → 0 < J → IsExteriorDerivative I P F → CurvatureBounds I c F B J →
    ∃ f : Fin c.size → M → ℝ, (∀ i, ContMDiffOn I IR ∞ (f i) (region c i)) ∧
      ∀ i p, p ∈ box → ‖pullOne I (c.chart i) (fun x ↦ P x - df I (f i) x) p‖ ≤
        C * B^(2/3:ℝ) * J^(1/3:ℝ) := by
  let : (volume : Measure BoxSpace).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℂ)).IsAddHaarMeasure
  obtain ⟨C,hC,hCg⟩ := Submission.Lib.AveragedRadialGauge.ball_gauge_constant
    (volume : Measure BoxSpace) (by simp [Module.finrank_prod]) 0 zero_lt_one
  rw [← box_ball] at hCg
  refine ⟨C,hC,?_⟩
  intro P F B J hB hJ hF hbounds
  have localg (i : Fin c.size) := by
    let e := c.chart i
    let A := pullOne I e P
    let G := fun p ↦ fderiv ℝ A p - (fderiv ℝ A p).flip
    have hA : ContDiffOn ℝ ∞ A box :=
      fun p hp ↦ (pullOne_smoothAt P (c.smooth i _ (box_in_double hp)).2.1).contDiffWithinAt
    have hd := (hA.fderiv_of_isOpen box_open (m := 0) (by simp)).continuousOn
    have hc : ContinuousOn G box :=
      hd.sub ((ContinuousLinearMap.flipₗᵢ ℝ BoxSpace BoxSpace ℝ).continuous.comp_continuousOn hd)
    have heq (p : BoxSpace) (hp : p ∈ box) : ‖G p‖ = twoFormSize I e F p := by
      apply congrArg (fun L : BoxSpace →L[ℝ] BoxSpace →L[ℝ] ℝ ↦ ‖L‖)
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      exact fun w ↦ chart_curvature (c.smooth i) hF hp v w
    exact hCg A (fun p ↦ ‖G p‖) B J hB hJ hA
      (ContinuousOn.norm (E := BoxSpace →L[ℝ] BoxSpace →L[ℝ] ℝ) hc)
      (fun p hp ↦ ⟨norm_nonneg (G p), heq p hp ▸ (hbounds i).1 p hp⟩)
      ((setIntegral_congr_fun box_open.measurableSet heq).le.trans (hbounds i).2)
      (fun p _ v w ↦ (G p).le_opNorm₂ v w)
  choose χ hs hb using localg
  let f := fun i ↦ χ i ∘ (c.chart i).symm
  have hsm (i) {x} (hx : x ∈ region c i) : ContMDiffAt I IR ∞ (f i) x := by
    obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨h₁,_,h₂⟩ := c.smooth i p (box_in_double hp)
    apply ContMDiffAt.comp _ _ h₂
    rw [(c.chart i).left_inv h₁]
    exact ((hs i).contDiffAt (box_open.mem_nhds hp)).contMDiffAt
  refine ⟨f,fun i x hx ↦ (hsm i hx).contMDiffWithinAt,?_⟩
  intro i p hp
  have he := (c.smooth i p (box_in_double hp)).2.1
  have hf := pullOne_differential he (hsm i ⟨p,hp,rfl⟩)
  have hcomp : f i ∘ (c.chart i) =ᶠ[𝓝 p] χ i := by
    filter_upwards [(c.chart i).eventually_left_inverse (c.smooth i p (box_in_double hp)).1] with y hy
    exact congrArg (χ i) hy
  rw [hcomp.fderiv_eq] at hf
  calc
    _ = ‖pullOne I (c.chart i) P p - pullOne I (c.chart i) (mfderiv I IR (f i)) p‖ := rfl
    _ ≤ _ := hf ▸ hb i p hp

end
end Submission.Obl.Weinstein__smallCurvaturePrimitive
