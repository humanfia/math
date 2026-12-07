-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/CutoffColumn.lean.
-- Adapted from this LOT tree, o022/x0084 at 5350604, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/HeatColumns/CutoffColumn.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.CenterChart

/-! # Smooth extension of the local heat matrix to the manifold -/

noncomputable section
namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Lib.RadialGauge
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric Filter NavierStokesR3.Comparison
open scoped Manifold ContDiff Topology

theorem heatKernel_joint_smoothAt {t : ℝ} (ht : 0 < t) (z : HeatSpace) :
    ContDiffAt ℝ ∞ (fun x : ℝ × HeatSpace ↦ heatKernel x.1 x.2) (t,z) := by
  have hp : ContDiffAt ℝ ∞ (fun x : ℝ × HeatSpace ↦ (4*Real.pi*x.1)^(-(3/2:ℝ))) (t,z) :=
    (contDiffAt_const.mul contDiffAt_fst).rpow contDiffAt_const (by dsimp; positivity)
  have hn : ContDiffAt ℝ ∞ (fun x : ℝ × HeatSpace ↦ ‖x.2‖^2) (t,z) :=
    (contDiff_norm_sq ℝ).contDiffAt.comp (t,z) contDiffAt_snd
  exact hp.mul (Real.contDiff_exp.comp_contDiffAt (t,z)
    (hn.neg.div (contDiffAt_const.mul contDiffAt_fst) (by dsimp; positivity)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def boxSpinKernel (f : Frame I M) (e : BoxSpace → M) (P : OneForm I (M := M))
    (F : TwoForm I (M := M)) (κ : HeatSpace → ℝ) (t : ℝ) (p q : BoxSpace) : SpinEnd :=
  let z := displacement f e p q
  let phase := inverseRadialPhase (lineIntegral (pullOne I e P) p) q
  (κ z * heatKernel t z) • phase • magneticAmplitude t (f.magnetic F (e p))

variable [FiniteDimensional ℝ E] (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
  (he : SmoothChart I e) (P : OneForm I (M := M)) (F : TwoForm I (M := M))

include he in
theorem boxSpinKernel_centered (κ : HeatSpace → ℝ) (t : ℝ) {p : BoxSpace} (hp : p ∈ box)
    (z : HeatSpace) (v : Spinor) :
    boxSpinKernel f e P F κ t p (chartPlace f e p z) v =
      κ z • physicalColumn f e P F p v t z := by
  simp only [boxSpinKernel,displacement_place f he hp,smul_apply,physicalColumn,trialColumn,
    inverseRadialPhase,centered_lineIntegral, mul_smul]
  rw [smul_comm (heatKernel t z)]

include he in
theorem boxSpinKernel_joint_smoothAt {κ : HeatSpace → ℝ} (hκ : ContDiff ℝ ∞ κ)
    {t : ℝ} (ht : 0 < t) {p q : BoxSpace} (hp : p ∈ box) (hq : q ∈ box) :
    ContDiffAt ℝ ∞ (fun x : ℝ × (BoxSpace × BoxSpace) ↦ boxSpinKernel f e P F κ x.1 x.2.1 x.2.2)
      (t,p,q) := by
  let x := (t,p,q)
  let z (y : ℝ × (BoxSpace × BoxSpace)) := displacement f e y.2.1 y.2.2
  have hz : ContDiffAt ℝ ∞ z x := (displacement_smoothAt f he (q := q) hp).comp (f := Prod.snd) x contDiffAt_snd
  have hG := (heatKernel_joint_smoothAt ht (z x)).comp x (contDiffAt_fst.prodMk hz)
  have hphase := (centered_phase_smoothAt he P hp hq).comp x contDiffAt_snd
  have hmag (j : Fin 3) : ContDiffAt ℝ ∞ (fun y : ℝ × (BoxSpace × BoxSpace) ↦
      f.magnetic F (e y.2.1) j) x := by
    have h := (frame_magnetic_smooth f F j _).comp p (he p (box_in_double hp)).2.1
    exact (contMDiffAt_iff_contDiffAt.mp h).comp x (contDiffAt_fst.comp x contDiffAt_snd)
  have hB := cliffPotentialMap.contDiff.comp_contDiffAt x (contDiffAt_pi.mpr hmag)
  simp only [cliffPotentialMap_apply,Function.comp_def] at hB
  exact ((hκ.contDiffAt.comp x hz).mul hG).smul (hphase.smul
    (contDiffAt_const.add (contDiffAt_fst.smul hB)))

/-- Zero extension of a chart field from the open unit box. -/
def extendBox {V : Type*} [Zero V] (e : OpenPartialHomeomorph BoxSpace M) (u : BoxSpace → V) :
    M → V := (e '' box).indicator (u ∘ e.symm)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NormedSpace ℝ V] in
include he in
theorem extendBox_eq (u : BoxSpace → V) {q : BoxSpace} (hq : q ∈ box) :
    extendBox e u (e q) = u q := by
  simp [extendBox,indicator_of_mem (mem_image_of_mem e hq),e.left_inv (he q (box_in_double hq)).1]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include he in
theorem extendBox_smooth [T2Space M] {u : BoxSpace → V} {K : Set BoxSpace}
    (hc : IsCompact K) (hs : K ⊆ box) (hv : ∀ q ∈ box, ContDiffAt ℝ ∞ u q)
    (hzero : ∀ q ∈ box, q ∉ K → u q = 0) : ContMDiff I 𝓘(ℝ,V) ∞ (extendBox e u) := by
  have ho := e.isOpen_image_of_subset_source box_open (fun q hq ↦ (he q (box_in_double hq)).1)
  have hK : IsClosed (e '' K) := (hc.image_of_continuousOn
    (e.continuousOn.mono fun q hq ↦ (he q (box_in_double (hs hq))).1)).isClosed
  intro y
  by_cases hy : y ∈ e '' box
  · obtain ⟨q,hq,rfl⟩ := hy
    have hsrc := (he q (box_in_double hq)).1
    have h := (hv q hq).contMDiffAt
    rw [← e.left_inv hsrc] at h
    apply (h.comp (e q) (he q (box_in_double hq)).2.2).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds (mem_image_of_mem e hq)] with x hx
    exact indicator_of_mem hx _
  · have hyK : y ∉ e '' K := fun h ↦ hy ((image_mono hs) h)
    apply (contMDiffAt_const (c := (0:V))).congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hyK] with x hx
    by_cases h : x ∈ e '' box
    · obtain ⟨q,hq,rfl⟩ := h
      exact (extendBox_eq he u hq).trans (hzero q hq (fun hq' ↦ hx (mem_image_of_mem e hq')))
    · exact indicator_of_notMem h _

def cutoffKernel (f : Frame I M) (e : OpenPartialHomeomorph BoxSpace M)
    (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (κ : HeatSpace → ℝ) (t : ℝ)
    (p : BoxSpace) : M → SpinEnd := extendBox e (boxSpinKernel f e P F κ t p)

include he in
theorem cutoffKernel_smooth [T2Space M] (κ : ContDiffBump (0:HeatSpace)) {t : ℝ} (ht : 0 < t)
    {p : BoxSpace} (hp : p ∈ box) (hs : MapsTo (chartPlace f e p) (tsupport ⇑κ) box) :
    ContMDiff I 𝓘(ℝ,SpinEnd) ∞ (cutoffKernel f e P F κ t p) := by
  have hc : Continuous (chartPlace f e p) := continuous_const.add (centerFrameMap f e p).continuous
  apply extendBox_smooth he (κ.hasCompactSupport.image hc) (image_subset_iff.mpr hs)
  · intro q hq
    have h := boxSpinKernel_joint_smoothAt f he P F κ.contDiff ht hp hq
    exact h.comp q (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  · intro q hq hnot
    have h : displacement f e p q ∉ tsupport ⇑κ :=
      fun h ↦ hnot ⟨_,h,place_displacement f he hp q⟩
    apply ContinuousLinearMap.ext
    intro v
    simp only [boxSpinKernel,image_eq_zero_of_notMem_tsupport h,zero_mul,smul_apply,zero_smul,zero_apply]

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
