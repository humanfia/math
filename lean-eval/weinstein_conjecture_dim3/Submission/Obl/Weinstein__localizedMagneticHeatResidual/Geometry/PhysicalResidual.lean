-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/PhysicalResidual.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.WeightedKernel

/-! # The residual of the localized kernel for the physical Dirac operator -/

noncomputable section
namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Obl.Weinstein__smallCurvaturePrimitive
open Filter Set Metric NavierStokesR3.Comparison
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {c : BoxCover I M} {f : Frame I M}

namespace ChartCutoffs

variable (l : ChartCutoffs c f)

def defect (i : Fin c.size) (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (t : ℝ)
    (x y : M) (v : Spinor) :=
  let k τ w := l.kernel i P F τ x w v
  let D := f.dirac (f.components P)
  deriv (fun τ => k τ y) t + D (D (k t)) y

theorem kernel_centered (i : Fin c.size) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    {p : BoxSpace} (hp : p ∈ box) {z : HeatSpace} (hz : chartPlace f (c.chart i) p z ∈ box)
    (v : Spinor) (t : ℝ) :
    let e := c.chart i
    l.kernel i P F t (e p) (e (chartPlace f e p z)) v =
      l.κ z • physicalColumn f e P F p (l.χ i (e p) • v) t z := by
  let e := c.chart i
  change (l.χ i (e p) • extendBox e (boxSpinKernel f e P F l.κ t (e.symm (e p)))
    (e (chartPlace f e p z)) : SpinEnd) v = _
  rw [extendBox_eq (c.smooth i) _ hz,e.left_inv (c.smooth i _ (box_in_double hp)).1,smul_apply,
      ← ContinuousLinearMap.map_smul_of_tower]
  exact boxSpinKernel_centered f (c.smooth i) P F l.κ t hp z _

theorem kernel_test_smooth (i : Fin c.size) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    (x : M) (v : Spinor) {t : ℝ} (ht : 0 < t) :
    ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun y => l.kernel i P F t x y v) := by
  intro y
  have h := (l.kernel_smoothAt i P F ht x y).comp y
    (contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id))
  exact (((ContinuousLinearMap.apply ℂ Spinor v).restrictScalars ℝ).contMDiff.contMDiffAt.comp y h)

theorem defect_centered (i : Fin c.size) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    {p : BoxSpace} (hp : p ∈ box) {z : HeatSpace} (hz : chartPlace f (c.chart i) p z ∈ box)
    (v : Spinor) {t : ℝ} (ht : 0 < t) :
    let e := c.chart i
    let k τ w := l.κ w • physicalColumn f e P F p (l.χ i (e p) • v) τ w
    let D := centeredDirac f e P p
    l.defect i P F t (e p) (e (chartPlace f e p z)) v =
      deriv (fun τ => k τ z) t + D (D (k t)) z := by
  let e := c.chart i
  let k τ w := l.κ w • physicalColumn f e P F p (l.χ i (e p) • v) τ w
  let u τ y := l.kernel i P F τ (e p) y v
  let D := centeredDirac f e P p
  let L := f.dirac (f.components P)
  have hT : (fun τ => u τ (e (chartPlace f e p z))) = fun τ => k τ z :=
    funext fun τ => l.kernel_centered i P F hp hz v τ
  have hsp : (fun w => u t (e (chartPlace f e p w))) =ᶠ[𝓝 z] k t := by
    filter_upwards [(chartPlace_hasFDerivAt f e p z).continuousAt (box_open.mem_nhds hz)] with w hw
    exact l.kernel_centered i P F hp hw v t
  have hD : D (fun w => u t (e (chartPlace f e p w))) =ᶠ[𝓝 z] D (k t) :=
    (eventually_eventually_nhds.2 hsp).mono fun w hw => chartDirac_congr_nhds _ _ hw
  have hsq := centeredDirac_square_pullback f (c.smooth i) P hp hz
    (l.kernel_test_smooth i P F (e p) v ht)
  change deriv _ t + L (L (u t)) (e (chartPlace f e p z)) = deriv _ t + D (D (k t)) z
  rw [show (fun τ => l.kernel i P F τ (e p) (e (chartPlace f e p z)) v) = _ from hT]
  exact congrArg (_ + ·) (hsq.symm.trans (chartDirac_congr_nhds _ _ hD))

theorem defect_zero_displacement (i : Fin c.size) (P : OneForm I (M := M))
    (F : TwoForm I (M := M)) {p q : BoxSpace} (hp : p ∈ box) (hq : q ∈ box)
    (hout : displacement f (c.chart i) p q ∉ tsupport ⇑l.κ) (t : ℝ) (ht : 0 < t) (v : Spinor) :
    l.defect i P F t (c.chart i p) (c.chart i q) v = 0 := by
  let e := c.chart i
  let z := displacement f e p q
  have hplace : chartPlace f e p z = q := place_displacement f (c.smooth i) hp q
  let k τ w := l.κ w • physicalColumn f e P F p (l.χ i (e p) • v) τ w
  have hi : (fun τ => k τ z) = fun _ => (0:Spinor) := by
    funext τ; exact (congrArg (· • _) (image_eq_zero_of_notMem_tsupport hout)).trans (zero_smul ..)
  let D := centeredDirac f e P p
  have hz : k t =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hout] with w hw
    exact (congrArg (· • _) (image_eq_zero_of_notMem_tsupport hw)).trans (zero_smul ..)
  have h0 : D (fun _ => 0) = fun _ => 0 := by
    funext w
    simp only [D,centeredDirac,chartDirac,fderiv_const_apply,zero_apply,map_zero,
      Finset.sum_const_zero,add_zero]
  have hz' : D (k t) =ᶠ[𝓝 z] fun _ => 0 := by
    rw [← h0]; exact (eventually_eventually_nhds.2 hz).mono fun _ h => chartDirac_congr_nhds _ _ h
  have h := l.defect_centered i P F hp (z := z) (hplace.symm ▸ hq) v ht
  change l.defect i P F t (e p) (e (chartPlace f e p z)) v = deriv _ t + D (D (k t)) z at h
  rw [hplace] at h
  rw [h, show (fun τ => l.κ z • physicalColumn f e P F p (l.χ i (e p) • v) τ z) = _ from hi,
    deriv_const, zero_add]
  exact (show D (D (k t)) z = D (fun _ => 0) z from chartDirac_congr_nhds _ _ hz').trans
    (congrFun h0 z)

end ChartCutoffs

/-- One fixed localization and one error constant work for all the
connections and all centers in the inner boxes. -/
theorem exists_physical_residual (c : BoxCover I M) (f : Frame I M)
    {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    ∃ (l : ChartCutoffs c f) (C : ℝ), 0 < l.inner ∧ 0 ≤ C ∧
    ∀ (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M)), 1 ≤ r →
      IsExteriorDerivative I P F → (∀ x j, |f.magnetic F x j| ≤ B*r) →
      (∀ i j p, p ∈ box → ‖fderiv ℝ (fun y => f.magnetic F (c.chart i y) j) p‖ ≤ J*r*Real.sqrt r) →
      ∀ (i : Fin c.size) (p q : BoxSpace), ‖p‖ ≤ l.inner → q ∈ box →
        ∀ t > (0:ℝ), r*t ≤ 1 → ∀ v : Spinor,
          ‖l.defect i P F t (c.chart i p) (c.chart i q) v‖ ≤
            C*(1/Real.sqrt t+r*Real.sqrt r*Real.sqrt t+r^2*t)*
              heatKernel (2*t) (displacement f (c.chart i) p q)*‖v‖ := by
  obtain ⟨ρ,hρ,hρ',hc⟩ := inner_boxes_cover c
  obtain ⟨R,hR,hres⟩ := physical_column_cutoff_residual c f hρ' hB hJ
  obtain ⟨l,hl,hκR⟩ := exists_chartCutoffs c f hρ' hR hc
  obtain ⟨C,hC,hrc⟩ := hres l.κ l.κ.contDiff (fun z => (abs_of_nonneg l.κ.nonneg).trans_le l.κ.le_one)
  refine ⟨l,C,hl ▸ hρ,hC,?_⟩
  intro r P F hr hF hmag hd i p q hp hq t ht hrt v
  let e := c.chart i
  let z := displacement f e p q
  have hpbox : p ∈ box := box_ball ▸ mem_ball_zero_iff.mpr (hp.trans_lt l.inner_lt)
  by_cases hzs : z ∈ tsupport ⇑l.κ
  · have hzn : ‖z‖ < R := (mem_closedBall_zero_iff.mp (l.κ.tsupport_eq ▸ hzs)).trans_lt hκR
    have hplace := place_displacement f (c.smooth i) hpbox q
    have h := l.defect_centered i P F hpbox (z := z) (hplace.symm ▸ hq) v ht
    dsimp only at h
    rw [show chartPlace f e p z = q from hplace] at h
    rw [h]
    have hv : ‖l.χ i (e p) • v‖ ≤ ‖v‖ := by
      rw [norm_smul,Real.norm_of_nonneg (l.weights_range i (e p)).1]
      exact mul_le_of_le_one_left (norm_nonneg v) (l.weights_range i (e p)).2
    refine (hrc r P F hr hF hmag hd i p (hl ▸ hp) z t (l.χ i (e p) • v) hzn ht hrt).trans ?_
    exact mul_le_mul_of_nonneg_left hv (mul_nonneg (by positivity) (heatKernel_nonneg (by positivity) z))
  · rw [l.defect_zero_displacement i P F hpbox hq hzs t ht v,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (heatKernel_nonneg (by positivity) z)) (norm_nonneg v)

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
