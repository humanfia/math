-- Adapted from this LOT tree, o058/x0146 at 7a9d6c6, CylinderCore.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpinGraph
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GaugeVelocity
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.HigherGraph

/-! # Smooth space-time fields as measured reference-graph trajectories -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderCore

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.FramedHessianL2 Submission.Lib.FramedRampEstimate
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open MeasureTheory UniformSpace Picard SpectralBands HessianGradient
open scoped Topology Manifold ContDiff GraphHilbert VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := framed_volume_finite g
private abbrev refSmooth : ContMDiff I 𝓘(ℝ,Spinor) ∞ (referenceConfig a).spinor := contMDiff_const

/-- A time slice and its time derivative as spatial smooth sections. -/
def core {u : ℝ × M → Variation} (hu : PhysicalGain.Smooth (I := I) u) (t : ℝ) : Domain g :=
  ofSmooth g (v := fun x => u (t,x)) (hu.comp ((contMDiff_const (c := t)).prodMk contMDiff_id))

def velocity (u : ℝ × M → Variation) (q : ℝ × M) : Variation := deriv (fun t => u (t,q.2)) q.1

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless] in
theorem velocity_smooth {u : ℝ × M → Variation} (hu : PhysicalGain.Smooth (I := I) u) :
    PhysicalGain.Smooth (I := I) (velocity u) := smooth_time_derivative u hu

private theorem action_cont {u : ℝ × M → Variation} (hu : PhysicalGain.Smooth (I := I) u) :
    Continuous (fun p : ℝ × M => field g (referenceHessian g (core g hu p.1)) p.2) := by
  let row (p : ℝ × M) := (u p).1
  let z (p : ℝ × M) := (u p).2.2
  let φ (p : ℝ × M) := (u p).2.1
  have hr : PhysicalGain.Smooth (I := I) row := formPart.contDiff.contMDiff.comp hu
  have hz : PhysicalGain.Smooth (I := I) z := gaugePart.contDiff.contMDiff.comp hu
  have hφ : PhysicalGain.Smooth (I := I) φ := spinPart.contDiff.contMDiff.comp hu
  have hcurl : Continuous (fun p : ℝ × M => g.frame.curl (fun y => row (p.1,y)) p.2) := by
    apply continuous_pi
    intro j
    let hrj := contMDiff_pi_module_iff.mp hr
    change Continuous (fun p : ℝ × M => g.frame.deriv (j+1) (fun y => row (p.1,y) (j+2)) p.2 -
      g.frame.deriv (j+2) (fun y => row (p.1,y) (j+1)) p.2 -
      ∑ k, g.frame.bracket (j+1) (j+2) k p.2 * row p k)
    exact (((smooth_spatial_derivative g.frame _ (hrj _)).continuous).sub
      (smooth_spatial_derivative g.frame _ (hrj _)).continuous).sub (continuous_finsetSum _ fun k _ =>
        ((frame_bracket_smooth g.frame _ _ k).continuous.comp continuous_snd).mul (hrj k).continuous)
  have hdiv : Continuous (fun p : ℝ × M => g.frame.divergence (fun y => row (p.1,y)) p.2) := by
    have h := (PhysicalGain.smooth_adjoint g.frame hr).continuous.neg
    change Continuous (fun p : ℝ × M => -(-g.frame.divergence (fun y => row (p.1,y)) p.2)) at h
    simpa only [neg_neg] using h
  have grad := (PhysicalGain.smooth_gradient g.frame hz).continuous
  have dir := SpinGraph.dirac_cont g.frame hφ
  simp only [referenceHessian_blocks]
  exact (hcurl.sub grad).prodMk (dir.prodMk hdiv)

def graphPath {u : ℝ × M → Variation} (hu : PhysicalGain.Smooth (I := I) u) :
    C(ℝ,GraphHilbert.Space (referenceHessian g)) :=
  ⟨fun t => GraphHilbert.testGraph (referenceHessian g) (core g hu t),
    CylinderField.continuous_testGraph g _ _ hu.continuous (action_cont g hu)⟩

def measured {u : ℝ × M → Variation} (cu : Continuous u) : C(ℝ,SectionL2 g) :=
  MeasuredCylinder.measured g.vol (fiberEquiv.continuous.comp cu)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
theorem measured_ae {u : ℝ × M → Variation} (cu : Continuous u) (t : ℝ) :
    (fun y => measured g cu t y) =ᵐ[g.vol] fun y => fiberEquiv (u (t,y)) :=
  MeasuredCylinder.measured_ae .. 

theorem physical {u : ℝ × M → Variation} (hu : PhysicalGain.Smooth (I := I) u) (t : ℝ) :
    graphValue g (refSmooth (a := a)) 0 0 (graphPath g hu t) = measured g hu.continuous t := by
  change graphValue g _ 0 0 (GraphHilbert.testGraph _ (core g hu t)) = _
  rw [graphValue_test,physicalEquiv_coe]
  apply Lp.ext
  filter_upwards [smoothAsLp_ae g (core g hu t),measured_ae g hu.continuous t] with y hx hy
  exact hx.trans hy.symm

theorem deriv_physical {u : ℝ × M → Variation} (hu : PhysicalGain.Smooth (I := I) u) (t : ℝ) :
    HasDerivAt (fun s => graphValue g (refSmooth (a := a)) 0 0 (graphPath g hu s))
      (measured g (velocity_smooth hu).continuous t) t := by
  simp only [physical]
  apply MeasuredCylinder.hasDerivAt
  intro s y
  have d : HasDerivAt (fun q => u (q,y)) (velocity u (s,y)) s :=
    (((hu.comp (contMDiff_id.prodMk contMDiff_const)).contDiff).differentiable (by simp) s).hasDerivAt
  exact fiberEquiv.hasFDerivAt.comp_hasDerivAt s d

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
theorem norm_measured_sq {u : ℝ × M → Variation} (cu : Continuous u) (t : ℝ) :
    ‖measured g cu t‖^2 = ∫ y, ‖fiberEquiv (u (t,y))‖^2 ∂g.vol := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae ((measured_ae g cu t).mono fun y hy => by simp only [hy,real_inner_self_eq_norm_sq])

/-- The pointwise residual of the perturbed extended equation in all physical rows. -/
def residual (p : Domain g) (ρ : ℝ → ℝ) (u : ℝ × M → Variation) (t : ℝ) (y : M) : Variation :=
  velocity u (t,y) +
    ((fun j => g.frame.curl (fun x => (u (t,x)).1) y j - g.frame.deriv j (fun x => (u (t,x)).2.2) y -
      moment j (u (t,y)).2.1/2,
      g.frame.dirac (fun x => (u (t,x)).1) (fun x => (u (t,x)).2.1) y +
        (Complex.I*((u (t,y)).2.2:ℂ)) • (u (t,y)).2.1,
      g.frame.divergence (fun x => (u (t,x)).1) y)
     + ρ t • (g.frame.components a y,0,0) - field g p y)

private theorem residual_core (p : Domain g) (ρ : ℝ → ℝ) {u : ℝ × M → Variation}
    (hu : PhysicalGain.Smooth (I := I) u) (t : ℝ) (y : M) :
    residual g p ρ u t y = field g (core g (velocity_smooth hu) t +
      (referenceHessian g (core g hu t) + quadraticDomain g (core g hu t) + ρ t • couplingTest g - p)) y := by
  let w := core g hu t
  have dir := frame_dirac_perturb g.frame (fun _ _ => 0) (fun x => (u (t,x)).1)
    (fun x => (u (t,x)).2.1) 1 y
  simp only [one_mul,zero_add,one_smul] at dir
  simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,referenceHessian_blocks,quadratic_rows]
  unfold residual
  apply congrArg (velocity u (t,y) + ·)
  apply congrArg (· - field g p y)
  apply congrArg (· + ρ t • (g.frame.components a y,0,0))
  apply Prod.ext
  · funext j
    let b := g.frame.curl (fun x => (u (t,x)).1) y j -
      g.frame.deriv j (fun x => (u (t,x)).2.2) y
    let m := moment j (u (t,y)).2.1
    change b - m/2 = b + (-m)/2
    rw [neg_div,sub_eq_add_neg]
  · apply Prod.ext
    · change g.frame.dirac (fun x => (u (t,x)).1) (fun x => (u (t,x)).2.1) y + _ =
        g.frame.dirac (fun _ _ => 0) (fun x => (u (t,x)).2.1) y + (_+_)
      rw [dir]
      abel
    · exact (add_zero _).symm

private theorem quadratic_core (w : Domain g) :
    graphBilinear g (refSmooth (a := a)) 0 0 quadraticFiber (GraphHilbert.testGraph (referenceHessian g) w)
      (GraphHilbert.testGraph _ w) = smoothAsLp g (quadraticDomain g w) := by
  apply Lp.ext
  filter_upwards [graphBilinear_test g (refSmooth (a := a)) 0 0 quadraticFiber w w,
    smoothAsLp_ae g (quadraticDomain g w)] with y hp hq
  exact hp.trans ((fiberEquiv.apply_symm_apply _).symm.trans hq.symm)

theorem residual_norm_sq (p : Domain g) (ρ : ℝ → ℝ) {u : ℝ × M → Variation}
    (hu : PhysicalGain.Smooth (I := I) u) (t : ℝ) :
    ‖measured g (velocity_smooth hu).continuous t +
      (graphAction g (refSmooth (a := a)) 0 0 (graphPath g hu t) +
       (graphBilinear g (refSmooth (a := a)) 0 0 quadraticFiber (graphPath g hu t) (graphPath g hu t) +
        (couplingColumn g (ρ t)-smoothAsLp g p)))‖^2 =
     ∫ y, ‖fiberEquiv (residual g p ρ u t y)‖^2 ∂g.vol := by
  let w := core g hu t
  let dw := core g (velocity_smooth hu) t
  let D := dw+(referenceHessian g w+quadraticDomain g w+ρ t • couplingTest g-p)
  have vel : measured g (velocity_smooth hu).continuous t = smoothAsLp g dw :=
    (physical g (velocity_smooth hu) t).symm.trans
      ((graphValue_test g (refSmooth (a := a)) 0 0 dw).trans (physicalEquiv_coe g dw))
  have act : graphAction g (refSmooth (a := a)) 0 0 (graphPath g hu t) = smoothAsLp g (referenceHessian g w) :=
    (graphAction_test g (refSmooth (a := a)) 0 0 w).trans (physicalEquiv_coe g _)
  have eq : measured g (velocity_smooth hu).continuous t +
      (graphAction g (refSmooth (a := a)) 0 0 (graphPath g hu t) +
       (graphBilinear g (refSmooth (a := a)) 0 0 quadraticFiber (graphPath g hu t) (graphPath g hu t) +
        (couplingColumn g (ρ t)-smoothAsLp g p))) = smoothAsLp g D := by
    rw [vel,act,show graphBilinear g (refSmooth (a := a)) 0 0 quadraticFiber (graphPath g hu t)
      (graphPath g hu t) = _ from quadratic_core g w]
    change _ + (_+(_+(ρ t • smoothAsLp g (couplingTest g)-smoothAsLp g p))) = _
    simp only [D,map_add,map_sub,map_smul]
    abel
  rw [eq,norm_smoothAsLp,norm_sq_eq]
  apply integral_congr_ae
  filter_upwards with y
  rw [residual_core g p ρ hu t y,physical_norm_sq]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderCore
