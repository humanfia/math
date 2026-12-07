-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/PulledCurvature.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/PulledCurvature.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.RadialExpansion
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume
import Submission.Lib.ReebFlow.Contact

/-! # First derivatives of the curvature two-form in the covering charts -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.ReebFlow
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 4

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def chartCurvature (e : BoxSpace → M) (F : TwoForm I (M := M)) (p : BoxSpace) : BilinearForm BoxSpace :=
  let D : BoxSpace →L[ℝ] E := mfderiv 𝓘(ℝ,BoxSpace) I e p
  let T : E →L[ℝ] E →L[ℝ] ℝ := F (e p)
  T.bilinearComp D D

def coframeWedge (f : Frame I M) (e : BoxSpace → M) (j : Fin 3) (p : BoxSpace) : BilinearForm BoxSpace :=
  let θ i := pullOne I e (f.covec i) p
  (θ (j+1)).smulRight (θ (j+2)) - (θ (j+2)).smulRight (θ (j+1))

omit [FiniteDimensional ℝ E] in
theorem frame_magnetic_smooth (f : Frame I M) (F : TwoForm I (M := M)) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ f.magnetic F x j) := by
  intro x
  have h := (F.contMDiff x).clm_bundle_apply
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ((f.vec (j+1)).contMDiff x)
  exact (Bundle.contMDiffAt_totalSpace_iff.mp
    (h.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) ((f.vec (j+2)).contMDiff x))).2

theorem coframeWedge_smoothAt (f : Frame I M) (e : BoxSpace → M) (j : Fin 3) {p : BoxSpace}
    (he : ContMDiffAt 𝓘(ℝ,BoxSpace) I ∞ e p) : ContDiffAt ℝ ∞ (coframeWedge f e j) p := by
  let θ i := pullOne I e (f.covec i)
  have hθ (i) : ContDiffAt ℝ ∞ (θ i) p := pullOne_smoothAt _ he
  let R := ContinuousLinearMap.smulRightL ℝ BoxSpace (Covector BoxSpace)
  have h (i k : Fin 3) := (R.contDiff.comp_contDiffAt p (hθ i)).clm_apply (hθ k)
  exact (h (j+1) (j+2)).sub (h (j+2) (j+1))

variable [T2Space M]

theorem chartCurvature_decomposition (f : Frame I M) (e : BoxSpace → M)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hd : IsExteriorDerivative I P F) :
    chartCurvature e F = fun p ↦ ∑ j, f.magnetic F (e p) j • coframeWedge f e j p := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let x := e p
  let D := mfderiv 𝓘(ℝ,BoxSpace) I e p
  let X i := f.vec i x
  let θ i := pullOne I e (f.covec i) p
  have hcoord (u) : D u = ∑ i, θ i u • X i := (f.expand x (D u)).symm
  have hdiag (i) := exteriorDerivative_apply_self hd x (X i)
  have hsk (i j) := exteriorDerivative_skew hd x (X i) (X j)
  change F x (D v) (D w) = _
  rw [hcoord v,hcoord w]
  change F x (∑ i, θ i v • X i) (∑ j, θ j w • X j) = _
  simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.mul_sum,smul_eq_mul]
  change (∑ j, ∑ i, θ j w * (θ i v * F x (X i) (X j))) =
    ∑ j, F x (X (j+1)) (X (j+2)) * ((θ (j+1) v)*(θ (j+2) w)-(θ (j+2) v)*(θ (j+1) w))
  norm_num [Fin.sum_univ_three,hdiag,hsk 1 0,hsk 0 2,hsk 2 1]
  ring

theorem chartCurvature_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hd : IsExteriorDerivative I P F) {x : BoxSpace} (hx : x ∈ box) :
    ContDiffAt ℝ ∞ (chartCurvature e F) x := by
  rw [chartCurvature_decomposition f e hd]
  apply ContDiffAt.sum
  intro i _
  have hc := (he x (box_in_double hx)).2.1
  exact (contMDiffAt_iff_contDiffAt.mp ((frame_magnetic_smooth f F i (e x)).comp x hc)).smul
    (coframeWedge_smoothAt f e i hc)

/-- Bounds for both the value and the differential of the actual pulled-back
curvature, from the three framed magnetic scalar components. -/
theorem chartCurvature_uniform_jet (c : BoxCover I M) (f : Frame I M) (B J : ℝ)
    (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M)),
      1 ≤ r → IsExteriorDerivative I P F → (∀ x j, |f.magnetic F x j| ≤ B*r) →
      (∀ i j x, x ∈ box → ‖fderiv ℝ (fun y ↦ f.magnetic F (c.chart i y) j) x‖ ≤ J*r*Real.sqrt r) →
      ∀ i x, x ∈ box → ‖chartCurvature (c.chart i) F x‖ ≤ K*r ∧
        ‖fderiv ℝ (chartCurvature (c.chart i) F) x‖ ≤ K*r*Real.sqrt r := by
  let a (q : Fin c.size × Fin 3) := coframeWedge f (c.chart q.1) q.2
  have ha (q) (p : BoxSpace) (hp : p ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (a q) p :=
    coframeWedge_smoothAt f (c.chart q.1) q.2 (c.smooth q.1 p hp).2.1
  have hc (q) : ContinuousOn (fun p ↦ ‖a q p‖ + ‖fderiv ℝ (a q) p‖) (closedBall 0 2) :=
    fun p hp ↦ ((ha q p hp).continuousAt.norm.add ((ha q p hp).continuousAt_fderiv (by simp)).norm).continuousWithinAt
  choose A hA using fun q ↦ (isCompact_closedBall (0:BoxSpace) 2).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) (hc q)
  let k q := ‖a q (A q)‖ + ‖fderiv ℝ (a q) (A q)‖
  obtain ⟨C,hC⟩ := Finite.bddAbove_range k
  let C₀ := max 0 C
  have hC₀ : 0 ≤ C₀ := le_max_left .. 
  have hco (q) (p : BoxSpace) (hp : p ∈ box) :
      ‖a q p‖ ≤ C₀ ∧ ‖fderiv ℝ (a q) p‖ ≤ C₀ := by
    have h := (hA q).2 (box_in_double hp)
    have hh := (hC (mem_range_self q)).trans (le_max_right 0 C)
    change ‖a q p‖ + ‖fderiv ℝ (a q) p‖ ≤ k q at h
    exact ⟨by linarith only [h,hh,norm_nonneg (fderiv ℝ (a q) p)],by linarith only [h,hh,norm_nonneg (a q p)]⟩
  refine ⟨3*C₀*(B+J),by positivity,?_⟩
  intro r P F hr hd hmag hdm i x hx
  let b j (y : BoxSpace) := f.magnetic F (c.chart i y) j
  have hr' : 0 ≤ r := by linarith
  have hsr := Real.one_le_sqrt.2 hr
  have hb j : DifferentiableAt ℝ (b j) x :=
    (contMDiffAt_iff_contDiffAt.mp ((frame_magnetic_smooth f F j (c.chart i x)).comp x
      (c.smooth i x (box_in_double hx)).2.1)).differentiableAt (by simp)
  have h' j := (hb j).hasFDerivAt.smul ((ha (i,j) x (box_in_double hx)).differentiableAt (by simp)).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ h' j
  rw [chartCurvature_decomposition f _ hd]
  change HasFDerivAt (fun y ↦ ∑ j, b j y • a (i,j) y) _ x at hsum
  constructor
  · calc
      _ ≤ ∑ j, ‖b j x • a (i,j) x‖ := norm_sum_le ..
      _ ≤ ∑ _j : Fin 3, B*r*C₀ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul]; exact mul_le_mul (hmag _ j) (hco (i,j) x hx).1 (norm_nonneg _) (mul_nonneg hB hr')
      _ ≤ _ := by simp; nlinarith [show 0 ≤ C₀*J*r by positivity]
  · change ‖fderiv ℝ (fun y ↦ ∑ j, b j y • a (i,j) y) x‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [hsum.fderiv]
    simp only [sum_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
    calc
      _ ≤ ∑ j, ‖b j x • fderiv ℝ (a (i,j)) x v + fderiv ℝ (b j) x v • a (i,j) x‖ := norm_sum_le ..
      _ ≤ ∑ _j : Fin 3, (B*r*(C₀*‖v‖) + (J*r*Real.sqrt r*‖v‖)*C₀) := by
        apply Finset.sum_le_sum
        intro j _
        apply (norm_add_le ..).trans
        rw [norm_smul,norm_smul]
        exact add_le_add (mul_le_mul (hmag _ j) (((fderiv ℝ (a (i,j)) x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hco (i,j) x hx).2 (norm_nonneg v))) (norm_nonneg _) (by positivity))
          (mul_le_mul (((fderiv ℝ (b j) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
            (hdm i j x hx) (norm_nonneg v))) (hco (i,j) x hx).1 (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        have hh := mul_le_mul_of_nonneg_left hsr (show 0 ≤ 3*C₀*B*r*‖v‖ by positivity)
        linarith only [hh]

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
