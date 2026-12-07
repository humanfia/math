import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.MetricCoordinates

/-! Time differentiation of the pullback of a moving metric. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace EuclideanGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma quadratic_curve_hasDerivWithinAt {D : Set ℝ} (hD : UniqueDiffOn ℝ D)
    {t : ℝ} (ht : t ∈ D) {B : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {p u : ℝ → E} {p' u' : E} {k : ℝ}
    (hB : ContDiffWithinAt ℝ ∞ (Function.uncurry B) (D ×ˢ univ) (t, p t))
    (hp : HasDerivWithinAt p p' D t) (hu : HasDerivWithinAt u u' D t)
    (hk : HasDerivWithinAt (fun s => B s (p t) (u t) (u t)) k D t)
    (hsym : B t (p t) (u t) u' = B t (p t) u' (u t)) :
    HasDerivWithinAt (fun s => B s (p s) (u s) (u s))
      (k + fderiv ℝ (fun z => B t z (u t) (u t)) (p t) p' +
        2 * B t (p t) u' (u t)) D t := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let S := D ×ˢ (univ : Set E)
  let L := fderivWithin ℝ (Function.uncurry B) S (t, p t)
  have hBd := hB.differentiableWithinAt (by simp) |>.hasFDerivWithinAt
  have hcurve := hBd.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t D).prodMk hp)
    (fun s hs => (show (s, p s) ∈ S from ⟨hs, mem_univ _⟩))
  have hprod := bilinear_apply_hasDerivWithinAt hcurve hu hu
  let b : ℝ → E → ℝ := fun s z => B s z (u t) (u t)
  have hb : ContDiffWithinAt ℝ ∞ (Function.uncurry b) S (t, p t) :=
    (hB.clm_apply contDiffWithinAt_const).clm_apply contDiffWithinAt_const
  let Lb := fderivWithin ℝ (Function.uncurry b) S (t, p t)
  have hev (a : ℝ × E) : Lb a = L a (u t) (u t) := by
    have he := ((hBd.clm_apply (hasFDerivWithinAt_const (u t) (t, p t) S)).clm_apply
      (hasFDerivWithinAt_const (u t) (t, p t) S)).fderivWithin
        ((hD.prod uniqueDiffOn_univ) (t, p t) ⟨ht, mem_univ _⟩)
    have he' := congrArg (fun A : (ℝ × E) →L[ℝ] ℝ => A a) he
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] at he'
    exact he'
  have htime : Lb (1, 0) = k := time_derivative_of_differentiable hD ht (mem_univ _)
    (hb.differentiableWithinAt (by simp)) hk
  have hspace : Lb (0, p') = fderiv ℝ (fun z => B t z (u t) (u t)) (p t) p' :=
    spatial_derivative_of_differentiable isOpen_univ ht (mem_univ _)
      (hb.differentiableWithinAt (by simp)) p'
  have hder : L (1, p') (u t) (u t) + B t (p t) u' (u t) + B t (p t) (u t) u' =
      k + fderiv ℝ (fun z => B t z (u t) (u t)) (p t) p' +
        2 * B t (p t) u' (u t) := by
    rw [← hev, show ((1 : ℝ), p') = (1, 0) + (0, p') by simp,
      map_add, htime, hspace, hsym]
    ring
  exact hprod.congr_deriv hder

end EuclideanGauge

namespace ChartFlow

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

noncomputable local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

noncomputable local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

/-- Pullback differentiation produces the metric derivative plus its intrinsic
Lie derivative along the velocity of the diffeomorphisms. -/
theorem Solves.metric_hasDerivWithinAt {D : Set ℝ} (hD : UniqueDiffOn ℝ D)
    {F : ℝ → M → M} {W : ℝ → (x : M) → TangentSpace I x}
    (h : Solves W F D)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    (hW : JointlySmoothField W D)
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} (hg : JointlySmooth g D)
    {t : ℝ} (ht : t ∈ D) (htc : t ∈ closure (interior D))
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hG : GeometryWitness (g t) c R)
    (x : M) (v : TangentSpace I x) {k : ℝ}
    (hk : HasDerivWithinAt (fun s => (g s).inner (F t x)
      (mfderiv I I (F t) x v) (mfderiv I I (F t) x v)) k D t) :
    HasDerivWithinAt (fun s => (g s).inner (F s x)
      (mfderiv I I (F s) x v) (mfderiv I I (F s) x v))
      (k + gaugeTerm (g t) c (W t) (F t x) (mfderiv I I (F t) x v)) D t := by
  let y := F t x
  have hy : F t x ∈ (chartAt H y).source := mem_chart_source H y
  let p : ℝ → E := fun s => extChartAt I y (F s x)
  let u : ℝ → E := fun s => fderiv ℝ (flowInChart (E := E) (I := I) F x y s)
    (extChartAt I x x) v
  let B : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ := fun s z => coordinateMetricCLM (g s) y z
  let p' := chartVector (E := E) (I := I) y (W t) (p t)
  let u' := fderiv ℝ (chartVector (E := E) (I := I) y (W t)) (p t) (u t)
  have hp : HasDerivWithinAt p p' D t := h.chart_hasDerivWithinAt ht x y hy
  have hu : HasDerivWithinAt u u' D t := h.chart_tangent_hasDerivWithinAt hD hF hW ht htc x y hy v
  have hz : p t ∈ (extChartAt I y).target := (extChartAt I y).map_source (by simpa using hy)
  have hB₀ := hg.coordinateMetricCLM y (t, p t) ⟨ht, hz⟩
  have hB : ContDiffWithinAt ℝ ∞ (Function.uncurry B) (D ×ˢ univ) (t, p t) := by
    apply hB₀.mono_of_mem_nhdsWithin
    have hn := (isOpen_univ.prod (isOpen_extChartAt_target y)).mem_nhds
      (show (t, p t) ∈ (univ : Set ℝ) ×ˢ (extChartAt I y).target from ⟨mem_univ _, hz⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with q hq hq'
    exact ⟨hq.1, hq'.2⟩
  have huval : u t = mfderiv I 𝓘(ℝ, E) (extChartAt I y) (F t x) (mfderiv I I (F t) x v) :=
    flowInChart_tangent hF ht x y hy v
  have hfixed (s : ℝ) : B s (p t) (u t) (u t) = (g s).inner (F t x)
      (mfderiv I I (F t) x v) (mfderiv I I (F t) x v) := by
    rw [huval]
    exact coordinateMetricCLM_chart (g s) hy _ _
  have hk' : HasDerivWithinAt (fun s => B s (p t) (u t) (u t)) k D t :=
    hk.congr_of_mem (fun s _ => hfixed s) ht
  have hsym : B t (p t) (u t) u' = B t (p t) u' (u t) :=
    (g t).symm ((extChartAt I y).symm (p t)) _ _
  have hvar := EuclideanGauge.quadratic_curve_hasDerivWithinAt hD ht hB hp hu hk' hsym
  let Ws : Fields I M := ⟨W t, hW.slice ht⟩
  have hframe : frameMap I y (F t x) (u t) = mfderiv I I (F t) x v := by
    rw [huval]
    exact frame_chart_derivative hy _
  have hgauge : fderiv ℝ (fun z => B t z (u t) (u t)) (p t) p' +
      2 * B t (p t) u' (u t) =
      gaugeTerm (g t) c (W t) (F t x) (mfderiv I I (F t) x v) := by
    have he := gaugeTerm_coordinate (g t) (hg.slice ht) hG Ws y hy (u t)
    change gaugeTerm (g t) c (W t) (F t x) (frameMap I y (F t x) (u t)) =
      fderiv ℝ (fun z => B t z (u t) (u t)) (p t) p' + 2 * B t (p t) u' (u t) at he
    rw [hframe] at he
    exact he.symm
  have hvar' : HasDerivWithinAt (fun s => B s (p s) (u s) (u s))
      (k + gaugeTerm (g t) c (W t) (F t x) (mfderiv I I (F t) x v)) D t := by
    convert hvar using 1
    linarith [hgauge]
  have hevent : ∀ᶠ s in 𝓝[D] t, F s x ∈ (chartAt H y).source :=
    (h t ht x).continuousWithinAt ((chartAt H y).open_source.mem_nhds hy)
  have heq : (fun s => (g s).inner (F s x) (mfderiv I I (F s) x v) (mfderiv I I (F s) x v))
      =ᶠ[𝓝[D] t] (fun s => B s (p s) (u s) (u s)) := by
    filter_upwards [hevent, self_mem_nhdsWithin] with s hs hsD
    have huval' : u s = mfderiv I 𝓘(ℝ, E) (extChartAt I y) (F s x) (mfderiv I I (F s) x v) :=
      flowInChart_tangent hF hsD x y hs v
    rw [huval']
    exact (coordinateMetricCLM_chart (g s) hs _ _).symm
  exact hvar'.congr_of_eventuallyEq heq (hfixed t).symm

end ChartFlow

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
