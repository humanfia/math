import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.MixedVariation
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FlowComposition
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.CoordinateGauge

/-! The velocity and variational equations of a smooth manifold flow in charts. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ChartFlow

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

noncomputable def flowInChart (F : ℝ → M → M) (x y : M) (s : ℝ) (z : E) : E :=
  extChartAt I y (F s ((extChartAt I x).symm z))

lemma flowInChart_smooth {D : Set ℝ} {F : ℝ → M → M}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    {t : ℝ} (ht : t ∈ D) (x y : M) {z : E} (hz : z ∈ (extChartAt I x).target)
    (hy : F t ((extChartAt I x).symm z) ∈ (chartAt H y).source) :
    ContDiffWithinAt ℝ ∞ (Function.uncurry (flowInChart (E := E) (I := I) F x y))
      (D ×ˢ (extChartAt I x).target) (t, z) := by
  have hi := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hz).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz)
  have harg : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × E => (p.1, (extChartAt I x).symm p.2))
      (D ×ˢ (extChartAt I x).target) (t, z) :=
    contDiff_fst.contMDiff.contMDiffAt.contMDiffWithinAt.prodMk
      (hi.comp_contMDiffWithinAt (t, z) contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt)
  have hcomp := (hF (t, (extChartAt I x).symm z) ⟨ht, mem_univ _⟩).comp (t, z) harg
    (fun (p : ℝ × E) (hp : p ∈ D ×ˢ (extChartAt I x).target) =>
      (show (p.1, (extChartAt I x).symm p.2) ∈ D ×ˢ univ from ⟨hp.1, mem_univ _⟩))
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp
    ((contMDiffAt_extChartAt' (I := I) (n := ∞) hy).comp_contMDiffWithinAt (t, z) hcomp)

lemma Solves.chart_hasDerivWithinAt {D : Set ℝ} {F : ℝ → M → M}
    {W : ℝ → (x : M) → TangentSpace I x} (h : Solves W F D)
    {t : ℝ} (ht : t ∈ D) (x y : M) (hy : F t x ∈ (chartAt H y).source) :
    HasDerivWithinAt (fun s => extChartAt I y (F s x))
      (chartVector (E := E) (I := I) y (W t) (extChartAt I y (F t x))) D t := by
  have hd := ((contMDiffAt_extChartAt' (I := I) (n := ∞) hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t
    (h t ht x)
  have heq : (mfderiv I 𝓘(ℝ, E) (extChartAt I y) (F t x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (W t (F t x))) =
      ContinuousLinearMap.toSpanSingleton ℝ (chartVector (E := E) (I := I) y (W t) (extChartAt I y (F t x))) := by
    apply ContinuousLinearMap.ext_ring
    change mfderiv I 𝓘(ℝ, E) (extChartAt I y) (F t x) ((1 : ℝ) • W t (F t x)) =
      (1 : ℝ) • chartVector (E := E) (I := I) y (W t) (extChartAt I y (F t x))
    simp only [one_smul]
    exact (chartVector_chart hy (W t)).symm
  exact (hd.congr_mfderiv heq).hasFDerivWithinAt

lemma flowInChart_tangent {D : Set ℝ} {F : ℝ → M → M}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    {t : ℝ} (ht : t ∈ D) (x y : M) (hy : F t x ∈ (chartAt H y).source) (v : E) :
    fderiv ℝ (flowInChart (E := E) (I := I) F x y t) (extChartAt I x x) v =
      mfderiv I 𝓘(ℝ, E) (extChartAt I y) (F t x) (mfderiv I I (F t) x v) := by
  have hFs : ContMDiff I I ∞ (F t) := hF.comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id) (fun q => ⟨ht, mem_univ q⟩)
  have hi : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) x (mem_extChartAt_target x)).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).mdifferentiableAt (by simp)
  have hid : mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x) =
      ContinuousLinearMap.id ℝ E := by
    have hh := mfderivWithin_range_extChartAt_symm (I := I) (x := x)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hh
    exact hh
  have hinner := (hFs.mdifferentiable (by simp) ((extChartAt I x).symm (extChartAt I x x))).hasMFDerivAt.comp
    (extChartAt I x x) hi.hasMFDerivAt
  have hout : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y)
      (F t ((extChartAt I x).symm (extChartAt I x x))) := by
    rw [extChartAt_to_inv]
    exact (contMDiffAt_extChartAt' (I := I) (n := ∞) hy).mdifferentiableAt (by simp)
  have hmd := hout.hasMFDerivAt.comp (extChartAt I x x) hinner
  let Li : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x)
  let LF : E →L[ℝ] E := mfderiv I I (F t) ((extChartAt I x).symm (extChartAt I x x))
  let Lo : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I y)
    (F t ((extChartAt I x).symm (extChartAt I x x)))
  have hd : HasFDerivAt (flowInChart (E := E) (I := I) F x y t) (Lo.comp (LF.comp Li))
      (extChartAt I x x) := hmd.hasFDerivAt
  have h := hd.fderiv
  have hv := congrArg (fun A : E →L[ℝ] E => A v) h
  have heqi : Li = ContinuousLinearMap.id ℝ E := hid
  rw [heqi] at hv
  change fderiv ℝ (flowInChart (E := E) (I := I) F x y t) (extChartAt I x x) v = Lo (LF v) at hv
  let dc : M → E →L[ℝ] E := fun q => mfderiv I 𝓘(ℝ, E) (extChartAt I y) q
  let df : M → E →L[ℝ] E := fun q => mfderiv I I (F t) q
  change fderiv ℝ (flowInChart (E := E) (I := I) F x y t) (extChartAt I x x) v =
    dc (F t ((extChartAt I x).symm (extChartAt I x x))) (df ((extChartAt I x).symm (extChartAt I x x)) v) at hv
  rw [extChartAt_to_inv] at hv
  exact hv

/-- The coordinate tangent map of any jointly smooth solution satisfies the
linearized velocity equation, including at the initial time. -/
theorem Solves.chart_tangent_hasDerivWithinAt {D : Set ℝ} (hD : UniqueDiffOn ℝ D)
    {F : ℝ → M → M} {W : ℝ → (x : M) → TangentSpace I x}
    (h : Solves W F D)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    (hW : JointlySmoothField W D)
    {t : ℝ} (ht : t ∈ D) (htc : t ∈ closure (interior D))
    (x y : M) (hy : F t x ∈ (chartAt H y).source) (v : E) :
    HasDerivWithinAt
      (fun s => fderiv ℝ (flowInChart (E := E) (I := I) F x y s) (extChartAt I x x) v)
      (fderiv ℝ (chartVector (E := E) (I := I) y (W t)) (extChartAt I y (F t x))
        (fderiv ℝ (flowInChart (E := E) (I := I) F x y t) (extChartAt I x x) v)) D t := by
  let z := extChartAt I x x
  have hz : z ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hy' : F t ((extChartAt I x).symm z) ∈ (chartAt H y).source := by
    simpa only [z, extChartAt_to_inv] using hy
  have hf := flowInChart_smooth hF ht x y hz hy'
  have hFs : ContMDiff I I ∞ (F t) := hF.comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id) (fun q => ⟨ht, mem_univ q⟩)
  have hci := ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hz).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz)).continuousAt
  have hevent : ∀ᶠ a in 𝓝 z, F t ((extChartAt I x).symm a) ∈ (chartAt H y).source :=
    (hFs.continuous.continuousAt.comp hci) ((chartAt H y).open_source.mem_nhds hy')
  have hvel : ∀ᶠ a in 𝓝 z, HasDerivWithinAt (fun s => flowInChart (E := E) (I := I) F x y s a)
      (chartVector (E := E) (I := I) y (W t) (flowInChart (E := E) (I := I) F x y t a)) D t := by
    filter_upwards [hevent] with a ha
    exact h.chart_hasDerivWithinAt ht ((extChartAt I x).symm a) y ha
  have hmixed := EuclideanGauge.spatial_hasDerivWithinAt_local hD
    (isOpen_extChartAt_target x) ht htc hz hf hvel v
  have hfs : DifferentiableAt ℝ (flowInChart (E := E) (I := I) F x y t) z := by
    have h := hf.differentiableWithinAt (by simp) |>.hasFDerivWithinAt.comp z
      (((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)).hasFDerivWithinAt
        (s := (extChartAt I x).target))
      (fun a ha => (show (t, a) ∈ D ×ˢ (extChartAt I x).target from ⟨ht, ha⟩))
    exact (h.hasFDerivAt ((isOpen_extChartAt_target x).mem_nhds hz)).differentiableAt
  let hWs : Fields I M := ⟨W t, hW.slice ht⟩
  have hw := (chartVector_contDiffAt y hWs
    ((extChartAt I y).map_source (by simpa [flowInChart, z] using hy'))).differentiableAt (by simp)
  change DifferentiableAt ℝ (chartVector (E := E) (I := I) y (W t)) (extChartAt I y (F t x)) at hw
  have hw' : DifferentiableAt ℝ (chartVector (E := E) (I := I) y (W t)) (flowInChart (E := E) (I := I) F x y t z) := by
    simpa only [flowInChart, z, extChartAt_to_inv] using hw
  have hc := fderiv_comp z hw' hfs
  have hval := congrArg (fun A : E →L[ℝ] E => A v) hc
  have heq : fderiv ℝ (fun a => chartVector (E := E) (I := I) y (W t) (flowInChart (E := E) (I := I) F x y t a)) z v =
      fderiv ℝ (chartVector (E := E) (I := I) y (W t)) (extChartAt I y (F t x))
        (fderiv ℝ (flowInChart (E := E) (I := I) F x y t) z v) := by
    change fderiv ℝ (fun a => chartVector (E := E) (I := I) y (W t) (flowInChart (E := E) (I := I) F x y t a)) z v =
      fderiv ℝ (chartVector (E := E) (I := I) y (W t)) (flowInChart (E := E) (I := I) F x y t z)
        (fderiv ℝ (flowInChart (E := E) (I := I) F x y t) z v) at hval
    have hzval : flowInChart (E := E) (I := I) F x y t z = extChartAt I y (F t x) := by
      simp only [flowInChart, z, extChartAt_to_inv]
    rw [hzval] at hval
    exact hval
  rw [heq] at hmixed
  exact hmixed

end ChartFlow
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
