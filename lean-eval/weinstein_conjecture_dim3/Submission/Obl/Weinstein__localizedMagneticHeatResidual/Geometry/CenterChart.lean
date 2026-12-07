-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/CenterChart.lean.
-- Adapted from this LOT tree, o022/x0084 at 5350604, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/HeatColumns/CenterChart.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.PhysicalColumns
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace.NormalIntegrals
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection

/-! # Centered chart coordinates for the global spin Dirac operator -/

noncomputable section
namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Lib.RadialGauge
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The forward chart coordinate used by the column is the one with the
Lebesgue-to-frame volume formula. -/
theorem chartPlace_eq_normalPoint (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) :
    chartPlace f (c.chart i) p = normalPoint c f i p := rfl

/-- Normalized displacement between two raw chart coordinates. -/
def displacement (f : Frame I M) (e : BoxSpace → M) (p q : BoxSpace) : HeatSpace :=
  centerCoframeMap f e p (q-p)

variable (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)

include he in
theorem displacement_place {p : BoxSpace} (hp : p ∈ box) (z : HeatSpace) :
    displacement f e p (chartPlace f e p z) = z := by
  simp only [displacement,chartPlace,add_sub_cancel_left]
  exact (centerFrameEquiv f he hp).symm_apply_apply z

include he in
theorem place_displacement {p : BoxSpace} (hp : p ∈ box) (q : BoxSpace) :
    chartPlace f e p (displacement f e p q) = q := by
  have h := (centerFrameEquiv f he hp).apply_symm_apply (q-p)
  change centerFrameMap f e p (displacement f e p q) = q-p at h
  simp only [chartPlace,h,add_sub_cancel]

omit [FiniteDimensional ℝ E] in
/-- Integration of the original potential along a straight segment is
invariant under the centered affine change of coordinates. -/
theorem centered_lineIntegral (e : BoxSpace → M) (P : OneForm I (M := M)) (p : BoxSpace)
    (z : HeatSpace) : lineIntegral (normalizedPotential f e P p) 0 z =
      lineIntegral (pullOne I e P) p (chartPlace f e p z) := by
  unfold lineIntegral
  congr 1
  funext t
  simp [normalizedPotential,chartPlace,chord,add_comm]

include he in
theorem displacement_smoothAt {p q : BoxSpace} (hp : p ∈ box) :
    ContDiffAt ℝ ∞ (fun v : BoxSpace × BoxSpace ↦ displacement f e v.1 v.2) (p,q) :=
  ((centerCoframeMap_smoothAt f he (box_in_double hp)).comp (p,q) contDiffAt_fst).clm_apply
    (contDiffAt_snd.sub contDiffAt_fst)

include he in
theorem centered_phase_smoothAt (P : OneForm I (M := M)) {p q : BoxSpace}
    (hp : p ∈ box) (hq : q ∈ box) :
    ContDiffAt ℝ ∞ (fun x : BoxSpace × BoxSpace ↦ inverseRadialPhase
      (lineIntegral (pullOne I e P) x.1) x.2) (p,q) := by
  have hA : ContDiffOn ℝ ∞ (pullOne I e P) box := fun x hx ↦
    (pullOne_smoothAt P (he x (box_in_double hx)).2.1).contDiffWithinAt
  have hs := (lineIntegral_smooth box_open (box_ball ▸ convex_ball 0 1) hA).contDiffAt
    ((box_open.prod box_open).mem_nhds (show (p,q) ∈ box ×ˢ box from ⟨hp,hq⟩))
  exact Complex.contDiff_exp.comp_contDiffAt (p,q)
    (((Complex.ofRealCLM.contDiff.comp_contDiffAt (p,q) hs.neg).mul contDiffAt_const))

include he in
/-- The frame derivative of a globally smooth spinor pulls back to its
ordinary derivative in the normalized frame direction. -/
theorem centered_frame_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : M → V} {p : BoxSpace} (hp : p ∈ box) {z : HeatSpace} (hz : chartPlace f e p z ∈ box)
    (hu : MDifferentiableAt I 𝓘(ℝ,V) u (e (chartPlace f e p z))) (j : Fin 3) :
    fderiv ℝ (fun y ↦ u (e (chartPlace f e p y))) z (normalizedVector f e p j z) =
      f.deriv j u (e (chartPlace f e p z)) := by
  let q := chartPlace f e p z
  let D := mfderiv 𝓘(ℝ,BoxSpace) I e q
  let Y := boxFrameVector f e j q
  have hL : centerFrameMap f e p (normalizedVector f e p j z) = Y :=
    (centerFrameEquiv f he hp).apply_symm_apply Y
  have hY : D Y = f.vec j (e q) :=
    ((chart_invertible he hz).inverse_apply_eq.mp rfl).symm
  have hchart := (he q (box_in_double hz)).2.1.mdifferentiableAt (by simp)
  have hder : HasFDerivAt (u ∘ e) ((mfderiv I 𝓘(ℝ,V) u (e q)).comp D : BoxSpace →L[ℝ] V) q :=
    (hu.hasMFDerivAt.comp q hchart.hasMFDerivAt).hasFDerivAt
  change (fderiv ℝ ((u ∘ e) ∘ chartPlace f e p) z) _ = _
  rw [fderiv_comp (G := V) z hder.differentiableAt (chartPlace_hasFDerivAt f e p z).differentiableAt,
    (chartPlace_hasFDerivAt f e p z).fderiv]
  have hm := mfderiv_comp q hu hchart
  rw [mfderiv_eq_fderiv] at hm
  have hj := DFunLike.congr_fun hm Y
  change fderiv ℝ (u ∘ e) q Y = mfderiv I 𝓘(ℝ,V) u (e q) (D Y) at hj
  change fderiv ℝ (u ∘ e) q (centerFrameMap f e p _) = _
  rw [hL,hj,hY]
  rfl

include he in
theorem centered_potential_apply (P : OneForm I (M := M)) {p : BoxSpace} (hp : p ∈ box)
    {z : HeatSpace} (hz : chartPlace f e p z ∈ box) (j : Fin 3) :
    normalizedPotential f e P p z (normalizedVector f e p j z) =
      f.components P (e (chartPlace f e p z)) j := by
  let q := chartPlace f e p z
  let Y := boxFrameVector f e j q
  have hL : centerFrameMap f e p (normalizedVector f e p j z) = Y :=
    (centerFrameEquiv f he hp).apply_symm_apply Y
  change P (e q) (mfderiv 𝓘(ℝ,BoxSpace) I e q (centerFrameMap f e p _)) = _
  rw [hL,show mfderiv 𝓘(ℝ,BoxSpace) I e q Y = _ from
    ((chart_invertible he hz).inverse_apply_eq.mp rfl).symm]
  rfl

/-- The full coordinate operator, including the original connection and the
frame spin connection. -/
def centeredDirac (f : Frame I M) (e : BoxSpace → M) (P : OneForm I (M := M)) (p : BoxSpace) :=
  let X := normalizedVector f e p
  chartDirac X (chartPotential (fun z ↦ diracCorrection f (e (chartPlace f e p z)))
    (normalizedPotential f e P p) X)

include he in
theorem centeredDirac_pullback (P : OneForm I (M := M)) {p : BoxSpace} (hp : p ∈ box)
    {z : HeatSpace} (hz : chartPlace f e p z ∈ box) {u : M → Spinor}
    (hu : MDifferentiableAt I 𝓘(ℝ,Spinor) u (e (chartPlace f e p z))) :
    centeredDirac f e P p (fun y ↦ u (e (chartPlace f e p y))) z =
      f.dirac (f.components P) u (e (chartPlace f e p z)) := by
  rw [dirac_decomposition]
  simp only [centeredDirac,chartDirac,chartPotential,cliffPotentialMap_apply,spinCliffImag,
    centered_potential_apply f he P hp hz,centered_frame_derivative f he hp hz hu,
    diracPrincipal,spinCov,map_add,map_smul,Finset.sum_add_distrib,add_apply,sum_apply,smul_apply]
  abel

include he in
theorem centeredDirac_square_pullback (P : OneForm I (M := M)) {p : BoxSpace} (hp : p ∈ box)
    {z : HeatSpace} (hz : chartPlace f e p z ∈ box) {u : M → Spinor}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u) :
    let D := centeredDirac f e P p
    let L := f.dirac (f.components P)
    D (D (fun y ↦ u (e (chartPlace f e p y)))) z = L (L u) (e (chartPlace f e p z)) := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hB j := Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (f.vec j)
  have hD := Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection.dirac_smooth f hB hu
  have hs : Continuous (chartPlace f e p) := continuous_const.add (centerFrameMap f e p).continuous
  have heq : centeredDirac f e P p (fun y ↦ u (e (chartPlace f e p y))) =ᶠ[𝓝 z]
      fun y ↦ f.dirac (f.components P) u (e (chartPlace f e p y)) := by
    filter_upwards [(box_open.preimage hs).mem_nhds hz] with y hy
    exact centeredDirac_pullback f he P hp hy (hu.mdifferentiable (by simp) _)
  exact (chartDirac_congr_nhds _ _ heq).trans
    (centeredDirac_pullback f he P hp hz (hD.mdifferentiable (by simp) _))

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
