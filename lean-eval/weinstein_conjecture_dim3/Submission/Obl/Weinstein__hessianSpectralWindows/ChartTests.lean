import Submission.Obl.Weinstein__hessianSpectralWindows.ChartAxes
import Submission.Obl.Weinstein__hessianSpectralWindows.BandEnergy
import Submission.Lib.FramedHessianL2

/-! # Scalar tests for weak Hessian modes in a framed chart -/

noncomputable section
namespace Submission.Obl.Weinstein__hessianSpectralWindows

open Set Filter Function Metric MeasureTheory
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_open box_in_double)
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [T2Space M]

local notation "IB" => 𝓘(ℝ, BoxSpace)

def chartTest (e : OpenPartialHomeomorph BoxSpace M) (q : BoxSpace → ℝ) : M → ℝ :=
  (e '' box).indicator (q ∘ e.symm)

variable {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)

include he in
theorem chartTest_eventuallyEq {q : BoxSpace → ℝ} {p : BoxSpace} (hp : p ∈ box) :
    (chartTest e q ∘ e) =ᶠ[𝓝 p] q := by
  filter_upwards [box_open.mem_nhds hp] with y hy
  simp only [Function.comp_apply, chartTest, indicator_of_mem (mem_image_of_mem e hy),
    e.left_inv (he y (box_in_double hy)).1]

include he in
theorem chartTest_support {q : BoxSpace → ℝ} (hc : HasCompactSupport q) (hs : tsupport q ⊆ box) :
    tsupport (chartTest e q) ⊆ e '' tsupport q := by
  apply closure_minimal _ (hc.image_of_continuousOn (e.continuousOn.mono fun y hy ↦
    (he y (box_in_double (hs hy))).1)).isClosed
  intro x hx
  by_cases hm : x ∈ e '' box
  · obtain ⟨p,hp,rfl⟩ := hm
    apply mem_image_of_mem
    apply subset_tsupport
    simpa only [chartTest, mem_support, indicator_of_mem (mem_image_of_mem e hp), Function.comp_apply,
      e.left_inv (he p (box_in_double hp)).1] using hx
  · exact False.elim (hx (indicator_of_notMem hm _))

include he in
theorem chartTest_contMDiff {q : BoxSpace → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (hs : tsupport q ⊆ box) : ContMDiff I 𝓘(ℝ) ∞ (chartTest e q) := by
  intro x
  by_cases hx : x ∈ e '' box
  · obtain ⟨p,hp,rfl⟩ := hx
    have hm := e.isOpen_image_of_subset_source box_open (fun y hy ↦ (he y (box_in_double hy)).1)
    apply (hq.contMDiff.contMDiffAt.comp _ (he p (box_in_double hp)).2.2).congr_of_eventuallyEq
    filter_upwards [hm.mem_nhds (mem_image_of_mem e hp)] with y hy
    exact indicator_of_mem hy _
  · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx ((image_mono hs) (chartTest_support he hc hs h))

include he in
theorem chartTest_frame_deriv (f : Frame I M) {q : BoxSpace → ℝ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ box) {p : BoxSpace} (hp : p ∈ box) (j : Fin 3) :
    f.deriv j (chartTest e q) (e p) = fderiv ℝ q p (ChartAxes.reference f e j p) := by
  have hm := (chartTest_contMDiff he hq hc hs).mdifferentiable (by simp) (e p)
  have hder := mfderiv_comp p hm ((he p (box_in_double hp)).2.1.mdifferentiableAt (by simp))
  rw [(chartTest_eventuallyEq he hp (q := q)).mfderiv_eq (I := IB) (I' := 𝓘(ℝ)),
    mfderiv_eq_fderiv] at hder
  have h := DFunLike.congr_fun hder (ChartAxes.reference f e j p)
  change fderiv ℝ q p (ChartAxes.reference f e j p) =
    mfderiv I 𝓘(ℝ) (chartTest e q) (e p) (mfderiv IB I e p (ChartAxes.reference f e j p)) at h
  rw [ChartAxes.reference_push f he (box_in_double hp)] at h
  exact h.symm

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

theorem hessian_scalar_constant_test (r : ℝ) (u : Configuration I M) (t : ℝ) (b : Variation)
    {q : M → ℝ} (hq : ContMDiff I 𝓘(ℝ) ∞ q) (x : M) :
    hessian g r u t (fun y ↦ q y • b) x =
      hessianSymbol (fun j ↦ g.frame.deriv j q x) b + q x • hessian g r u t (fun _ ↦ b) x := by
  let h (y : M) := q y - q x
  have hh : ContMDiff I 𝓘(ℝ) ∞ h := hq.sub contMDiff_const
  have heq : (fun y ↦ q y • b) = (fun y ↦ h y • b) + q x • (fun _ : M ↦ b) := by
    funext y
    change q y • b = (q y - q x) • b + q x • b
    rw [← add_smul, sub_add_cancel]
  have hd (j : Fin 3) : g.frame.deriv j h x = g.frame.deriv j q x := by
    change mfderiv I 𝓘(ℝ) (q - fun _ ↦ q x) x _ = _
    rw [mfderiv_sub (hq.mdifferentiable (by simp) x) mdifferentiableAt_const, mfderiv_const]
    change g.frame.deriv j q x - 0 = _
    exact sub_zero _
  have hadd := SpectralBands.hessian_add g r u t (v := fun y ↦ h y • b)
    (w := q x • (fun _ : M ↦ b)) (hh.smul contMDiff_const)
    ((contMDiff_const (I' := 𝓘(ℝ)) (c := q x)).smul (contMDiff_const (c := b)))
  rw [heq, hadd,
    SpectralBands.hessian_smul g r u t (q x) (v := fun _ : M ↦ b) contMDiff_const]
  simp only [Pi.add_apply, Pi.smul_apply,
    hessian_test_function g r u t b (hh.mdifferentiable (by simp) x) (sub_self _), hd]

end Submission.Obl.Weinstein__hessianSpectralWindows
