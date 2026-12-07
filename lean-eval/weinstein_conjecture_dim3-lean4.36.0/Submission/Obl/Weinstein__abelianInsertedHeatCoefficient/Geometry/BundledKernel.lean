import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.MatrixDerivatives
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.PhysicalResidual
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.KernelDerivative

/-! # Positive-time kernel, time derivative and heat defect as continuous matrices -/

noncomputable section
namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock Submission.Lib.ContactMonopole
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution
open Filter Set
open scoped Manifold ContDiff Topology

private def positiveSlice {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    (F : ℝ → X → V) (h : ∀ t > 0, Continuous (F t)) (t : ℝ) : C(X,V) :=
  if ht : 0 < t then ⟨F t,h t ht⟩ else 0

private theorem positiveSlice_apply {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    (F : ℝ → X → V) (h : ∀ t > 0, Continuous (F t)) {t : ℝ} (ht : 0 < t) (x : X) :
    positiveSlice F h t x = F t x := by simp [positiveSlice,ht]

private theorem positiveSlice_uncurry {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    (F : ℝ → X → V) (h : ∀ t > 0, Continuous (F t))
    (hc : ∀ t > 0, ∀ x, ContinuousAt (Function.uncurry F) (t,x)) :
    ContinuousOn (Function.uncurry fun t x => positiveSlice F h t x) (Ioi (0:ℝ) ×ˢ univ) := by
  apply (continuousOn_congr (f := Function.uncurry F) _).mpr
  · exact fun p hp => (hc p.1 hp.1 p.2).continuousWithinAt
  · exact fun p hp => positiveSlice_apply F h hp.1 p.2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {f : Frame I M} {c : BoxCover I M}

namespace ChartCutoffs
variable (l : ChartCutoffs c f) (i : Fin c.size) (Q : OneForm I (M := M)) (G : TwoForm I (M := M))

private def field (t : ℝ) (p : M × M) := l.kernel i Q G t p.1 p.2

private def timeField (t : ℝ) (p : M × M) := deriv (fun s => l.field i Q G s p) t

private def diracField (t : ℝ) (p : M × M) :=
  matrixDirac f Q (l.kernel i Q G t p.1) p.2

private def squareField (t : ℝ) (p : M × M) :=
  matrixDirac f Q (matrixDirac f Q (l.kernel i Q G t p.1)) p.2

private theorem timeField_smooth {t : ℝ} (ht : 0 < t) (p : M × M) :
    ContMDiffAt (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ,SpinEnd) ∞
      (Function.uncurry (l.timeField i Q G)) (t,p) := by
  let F (a : ℝ × (M × M)) (s : ℝ) := l.field i Q G s a.2
  have hf : ContMDiffAt ((𝓘(ℝ).prod (I.prod I)).prod 𝓘(ℝ)) 𝓘(ℝ,SpinEnd) ∞
      (Function.uncurry F) ((t,p),t) :=
    (l.kernel_smoothAt i Q G ht p.1 p.2).comp
      (f := fun a : (ℝ × (M × M)) × ℝ => (a.2,a.1.2)) ((t,p),t)
      (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  have hd := hf.mfderiv F Prod.fst (m := ∞) contMDiffAt_fst (by simp)
  rw [inTangentCoordinates_model_space (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,SpinEnd))
    Prod.fst (fun a => F a a.1) (fun a => (mfderiv 𝓘(ℝ) 𝓘(ℝ,SpinEnd) (F a) a.1 : ℝ →L[ℝ] SpinEnd)) (t,p)] at hd
  have he (a : ℝ × (M × M)) : l.timeField i Q G a.1 a.2 =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ,SpinEnd) (F a) a.1 : ℝ →L[ℝ] SpinEnd) 1 := by
    rw [mfderiv_eq_fderiv]
    rfl
  change ContMDiffAt _ _ ∞ (fun a : ℝ × (M × M) => l.timeField i Q G a.1 a.2) (t,p)
  simp_rw [he]
  exact hd.clm_apply contMDiffAt_const

private theorem spatial_smooth {t : ℝ} (ht : 0 < t) (x y : M) :
    ContMDiffAt ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ,SpinEnd) ∞
      (fun a : (ℝ × M) × M => l.kernel i Q G a.1.1 a.1.2 a.2) ((t,x),y) :=
  (l.kernel_smoothAt i Q G ht x y).comp
    (f := fun a : (ℝ × M) × M => (a.1.1,a.1.2,a.2)) ((t,x),y)
    ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk
      ((contMDiffAt_snd.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))

private theorem diracField_smooth {t : ℝ} (ht : 0 < t) (x y : M) :
    ContMDiffAt ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ,SpinEnd) ∞
      (fun a : (ℝ × M) × M => l.diracField i Q G a.1.1 (a.1.2,a.2)) ((t,x),y) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact matrixDirac_joint f Q (K := fun a : ℝ × M => l.kernel i Q G a.1 a.2)
    (l.spatial_smooth i Q G ht x y)

private theorem squareField_smooth {t : ℝ} (ht : 0 < t) (p : M × M) :
    ContMDiffAt (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ,SpinEnd) ∞
      (Function.uncurry (l.squareField i Q G)) (t,p) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := matrixDirac_joint f Q
    (K := fun (a : ℝ × M) y => l.diracField i Q G a.1 (a.2,y))
    (l.diracField_smooth i Q G ht p.1 p.2)
  exact h.comp (f := fun a : ℝ × (M × M) => ((a.1,a.2.1),a.2.2)) (t,p)
    ((contMDiffAt_fst.prodMk (contMDiffAt_fst.comp _ contMDiffAt_snd)).prodMk
      (contMDiffAt_snd.comp _ contMDiffAt_snd))

private def residueField (t : ℝ) (p : M × M) :=
  l.timeField i Q G t p + l.squareField i Q G t p

private theorem residue_continuousAt {t : ℝ} (ht : 0 < t) (p : M × M) :
    ContinuousAt (Function.uncurry (l.residueField i Q G)) (t,p) :=
  (l.timeField_smooth i Q G ht p).continuousAt.add (l.squareField_smooth i Q G ht p).continuousAt

private theorem continuous_slice {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    {F : ℝ → X → V} {t : ℝ} (hc : ∀ x, ContinuousAt (Function.uncurry F) (t,x)) :
    Continuous (F t) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hc x).comp (f := fun y => (t,y)) (continuousAt_const.prodMk continuousAt_id)

def trialMatrix (t : ℝ) : C(M × M,SpinEnd) := positiveSlice (l.field i Q G)
  (fun _ ht => continuous_slice fun p => (l.kernel_smoothAt i Q G ht p.1 p.2).continuousAt) t

def timeMatrix (t : ℝ) : C(M × M,SpinEnd) := positiveSlice (l.timeField i Q G)
  (fun _ ht => continuous_slice fun p => (l.timeField_smooth i Q G ht p).continuousAt) t

def residualMatrix (t : ℝ) : C(M × M,SpinEnd) :=
  positiveSlice (l.residueField i Q G)
    (fun _ ht => continuous_slice fun p => l.residue_continuousAt i Q G ht p) t

theorem trialMatrix_apply {t : ℝ} (ht : 0 < t) (x y : M) :
    l.trialMatrix i Q G t (x,y) = l.kernel i Q G t x y := positiveSlice_apply _ _ ht _

theorem residualMatrix_continuous : ContinuousOn (l.residualMatrix i Q G) (Ioi (0:ℝ)) :=
  ContinuousMap.continuousOn_of_continuousOn_uncurry _ (positiveSlice_uncurry _ _
    (fun _ ht p => l.residue_continuousAt i Q G ht p))

theorem trialMatrix_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (l.trialMatrix i Q G) (l.timeMatrix i Q G t) t := by
  apply KernelDerivative.hasDerivAt _ _ (positiveSlice_uncurry _ _
    (fun _ hs p => (l.timeField_smooth i Q G hs p).continuousAt)) _ ht
  intro s hs p
  have h := (l.kernel_smoothAt i Q G hs p.1 p.2).comp
    (f := fun t : ℝ => (t,p)) s (contMDiffAt_id.prodMk contMDiffAt_const)
  rw [positiveSlice_apply _ _ hs]
  exact (h.contDiffAt.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq <| by
    filter_upwards [lt_mem_nhds hs] with q hq
    exact l.trialMatrix_apply i Q G hq p.1 p.2

theorem timeMatrix_apply {t : ℝ} (ht : 0 < t) (x y : M) (v : Spinor) :
    l.timeMatrix i Q G t (x,y) v = deriv (fun s => l.kernel i Q G s x y v) t := by
  have h := (l.kernel_smoothAt i Q G ht x y).comp (f := fun s : ℝ => (s,x,y))
    t (contMDiffAt_id.prodMk contMDiffAt_const)
  have hd : DifferentiableAt ℝ (fun s => l.kernel i Q G s x y) t :=
    h.contDiffAt.differentiableAt (by simp)
  simp only [timeMatrix,positiveSlice_apply _ _ ht]
  exact ((spinEval.flip v).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm

private theorem spatialSection_smooth {t : ℝ} (ht : 0 < t) (x : M) :
    ContMDiff I 𝓘(ℝ,SpinEnd) ∞ (l.kernel i Q G t x) := fun y =>
  (l.kernel_smoothAt i Q G ht x y).comp (f := fun w => (t,x,w)) y
    (contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id))

private theorem diracSection_smooth {t : ℝ} (ht : 0 < t) (x : M) :
    ContMDiff I 𝓘(ℝ,SpinEnd) ∞ (matrixDirac f Q (l.kernel i Q G t x)) := fun y =>
  (l.diracField_smooth i Q G ht x y).comp (f := fun w => ((t,x),w)) y
    (contMDiffAt_const.prodMk contMDiffAt_id)

private theorem squareField_apply {t : ℝ} (ht : 0 < t) (x y : M) (v : Spinor) :
    l.squareField i Q G t (x,y) v = f.dirac (f.components Q)
      (f.dirac (f.components Q) (fun y' => l.kernel i Q G t x y' v)) y := by
  dsimp only [squareField]
  exact matrixDirac_square_apply f Q (K := l.kernel i Q G t x)
    (l.spatialSection_smooth i Q G ht x) (l.diracSection_smooth i Q G ht x) y v

theorem residualMatrix_apply {t : ℝ} (ht : 0 < t) (x y : M) (v : Spinor) :
    l.residualMatrix i Q G t (x,y) v = l.defect i Q G t x y v := by
  have ht' : l.timeField i Q G t (x,y) v = deriv (fun s => l.kernel i Q G s x y v) t := by
    rw [← l.timeMatrix_apply i Q G ht x y v]
    exact congrArg (fun T : SpinEnd => T v) (positiveSlice_apply _ _ ht _).symm
  rw [show l.residualMatrix i Q G t (x,y) = l.residueField i Q G t (x,y) from positiveSlice_apply _ _ ht _]
  unfold residueField defect
  rw [add_apply]
  exact congrArg₂ (fun a b : Spinor => a+b) ht' (l.squareField_apply i Q G ht x y v)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
private theorem dirac_zero_of_germ {u : M → Spinor} {y : M}
    (hu : u =ᶠ[𝓝 y] fun _ => 0) :
    f.dirac (f.components Q) u y = 0 := by
  have hd (j : Fin 3) : f.deriv j u y = 0 := by
    simp only [Frame.deriv,hu.mfderiv_eq,mfderiv_const]
    rfl
  simp only [dirac_decomposition,diracPrincipal,spinCov,hd,hu.self_of_nhds,smul_zero,
    add_zero,map_zero,Finset.sum_const_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
private theorem defect_zero_of_germ {x y : M} (t : ℝ)
    (hz : ∀ᶠ y' in 𝓝 y, ∀ s, l.kernel i Q G s x y' = 0) (v : Spinor) :
    l.defect i Q G t x y v = 0 := by
  let k s y' := l.kernel i Q G s x y' v
  let D := f.dirac (f.components Q)
  have htime : (fun s => k s y) = fun _ => 0 := funext fun s =>
    congrArg (fun T : SpinEnd => T v) (mem_of_mem_nhds hz s)
  have hk : k t =ᶠ[𝓝 y] fun _ => 0 := hz.mono fun w hw =>
    congrArg (fun T : SpinEnd => T v) (hw t)
  have hD : D (k t) =ᶠ[𝓝 y] fun _ => 0 :=
    (eventually_eventually_nhds.2 hk).mono fun _ hw => dirac_zero_of_germ Q hw
  change deriv (fun s => k s y) t + D (D (k t)) y = 0
  rw [htime,deriv_const,zero_add]
  exact dirac_zero_of_germ (f := f) Q hD

theorem residualMatrix_zero_of_weight {t : ℝ} (ht : 0 < t) {x : M}
    (hx : l.χ i x = 0) (y : M) : l.residualMatrix i Q G t (x,y) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply (l.residualMatrix_apply i Q G ht x y v).trans
  exact l.defect_zero_of_germ i Q G t (Eventually.of_forall fun w s => by
    change l.χ i x • _ = (0:SpinEnd)
    rw [hx]
    exact ContinuousLinearMap.ext fun _ => by simp only [smul_apply,zero_smul,zero_apply]) v

theorem residualMatrix_zero_off_box {t : ℝ} (ht : 0 < t) (x y : M)
    (hxy : x ∉ c.chart i '' Submission.Lib.MonopoleVortices.box ∨
      y ∉ c.chart i '' Submission.Lib.MonopoleVortices.box) :
    l.residualMatrix i Q G t (x,y) = 0 := by
  rcases hxy with hx|hy
  · exact l.residualMatrix_zero_of_weight i Q G ht
      (image_eq_zero_of_notMem_tsupport fun hs => hx ((image_mono l.small_box) (l.weights_support i hs))) y
  · let e := c.chart i
    have hclosed : IsClosed (e '' Metric.closedBall (0:Submission.Lib.MonopoleVortices.BoxSpace) l.outer) :=
      ((isCompact_closedBall ..).image_of_continuousOn (e.continuousOn.mono fun z hz =>
        (c.smooth i z (Submission.Obl.Weinstein__smallCurvaturePrimitive.box_in_double (l.large_box hz))).1)).isClosed
    apply ContinuousLinearMap.ext
    intro v
    apply (l.residualMatrix_apply i Q G ht x y v).trans
    apply l.defect_zero_of_germ
    filter_upwards [hclosed.isOpen_compl.mem_nhds (show y ∉ e '' Metric.closedBall 0 l.outer from
      fun h => hy (image_mono l.large_box h))] with w hw
    exact fun s => l.kernel_zero_right i Q G s x w hw

end ChartCutoffs
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
