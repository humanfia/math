import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FlowVariation

/-! Interchanging spatial and one-sided time derivatives on a smooth cylinder. -/

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace EuclideanGauge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma spatial_derivative_of_differentiable {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    {f : ℝ → E → F} {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U)
    (hf : DifferentiableWithinAt ℝ (Function.uncurry f) (J ×ˢ U) (t, x)) (v : E) :
    fderivWithin ℝ (Function.uncurry f) (J ×ˢ U) (t, x) (0, v) =
      fderiv ℝ (f t) x v := by
  have harg := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  have h := hf.hasFDerivWithinAt.comp x
    (harg.hasFDerivWithinAt (s := U))
    (fun y hy => (show (t, y) ∈ J ×ˢ U from ⟨ht, hy⟩))
  have heq := (h.hasFDerivAt (hU.mem_nhds hx)).fderiv
  exact (congrArg (fun L : E →L[ℝ] F => L v) heq).symm

lemma time_derivative_of_differentiable {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {U : Set E}
    {f : ℝ → E → F} {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U)
    (hf : DifferentiableWithinAt ℝ (Function.uncurry f) (J ×ˢ U) (t, x)) {v : F}
    (hv : HasDerivWithinAt (fun s => f s x) v J t) :
    fderivWithin ℝ (Function.uncurry f) (J ×ˢ U) (t, x) (1, 0) = v := by
  have harg := (hasDerivWithinAt_id t J).prodMk (hasDerivWithinAt_const t J x)
  have h := hf.hasFDerivWithinAt.comp_hasDerivWithinAt t
    harg (fun s hs => (show (s, x) ∈ J ×ˢ U from ⟨hs, hx⟩))
  exact (h.derivWithin (hJ t ht)).symm.trans (hv.derivWithin (hJ t ht))

lemma cylinder_spatial_derivative {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    {f : ℝ → E → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (v : E) :
    fderivWithin ℝ (Function.uncurry f) (J ×ˢ U) (t, x) (0, v) =
      fderiv ℝ (f t) x v :=
  spatial_derivative_of_differentiable hU ht hx
    ((hf (t, x) ⟨ht, hx⟩).differentiableWithinAt (by simp)) v

lemma cylinder_time_derivative {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {U : Set E}
    {f : ℝ → E → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) {v : F}
    (hv : HasDerivWithinAt (fun s => f s x) v J t) :
    fderivWithin ℝ (Function.uncurry f) (J ×ˢ U) (t, x) (1, 0) = v :=
  time_derivative_of_differentiable hJ ht hx
    ((hf (t, x) ⟨ht, hx⟩).differentiableWithinAt (by simp)) hv

/-- A local form of mixed differentiation, requiring the velocity equation only
near the spatial point at the time under consideration. -/
theorem spatial_hasDerivWithinAt_local {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {U : Set E} (hU : IsOpen U) {f : ℝ → E → F} {V : E → F}
    {t : ℝ} (ht : t ∈ J) (htc : t ∈ closure (interior J))
    {x : E} (hx : x ∈ U)
    (hf : ContDiffWithinAt ℝ ∞ (Function.uncurry f) (J ×ˢ U) (t, x))
    (hvel : ∀ᶠ y in 𝓝 x, HasDerivWithinAt (fun s => f s y) (V y) J t) (v : E) :
    HasDerivWithinAt (fun s => fderiv ℝ (f s) x v) (fderiv ℝ V x v) J t := by
  let S := J ×ˢ U
  let L := fderivWithin ℝ (Function.uncurry f) S
  have hS : UniqueDiffOn ℝ S := hJ.prod hU.uniqueDiffOn
  have hL : ContDiffWithinAt ℝ 1 L S (t, x) := hf.fderivWithin_right hS (by simp) ⟨ht, hx⟩
  have hdif : ∀ᶠ q in 𝓝[S] (t, x), DifferentiableWithinAt ℝ (Function.uncurry f) S q := by
    have h := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    rw [insert_eq_of_mem (show (t, x) ∈ J ×ˢ U from ⟨ht, hx⟩)] at h
    exact h.mono (fun q hq => hq.differentiableWithinAt one_ne_zero)
  have htime := hL.differentiableWithinAt one_ne_zero |>.hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t J).prodMk (hasDerivWithinAt_const t J x))
    (fun s hs => (show (s, x) ∈ S from ⟨hs, hx⟩))
  have htimev : HasDerivWithinAt (fun s => L (s, x) (0, v))
      (fderivWithin ℝ L S (t, x) (1, 0) (0, v)) J t := by
    simpa using htime.clm_apply (hasDerivWithinAt_const t J ((0 : ℝ), v))
  have hspace := hL.differentiableWithinAt one_ne_zero |>.hasFDerivWithinAt.comp x
    (((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt (s := U))
    (fun y hy => (show (t, y) ∈ S from ⟨ht, hy⟩))
  have hspacev := (hspace.hasFDerivAt (hU.mem_nhds hx)).clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : E)) x)
  have hincx : Tendsto (fun y : E => (t, y)) (𝓝 x) (𝓝[S] (t, x)) := by
    have h := (continuousAt_const.prodMk (continuousAt_id (x := x))).continuousWithinAt.tendsto_nhdsWithin
      (s := U) (t := S) (fun y hy => (show (t, y) ∈ S from ⟨ht, hy⟩))
    simpa [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] using h
  have heq : (fun y => L (t, y) (1, 0)) =ᶠ[𝓝 x] V := by
    filter_upwards [hincx hdif, hvel, hU.mem_nhds hx] with y hy hv hyU
    exact time_derivative_of_differentiable hJ ht hyU hy hv
  have hd := (hspacev.congr_of_eventuallyEq heq.symm).fderiv
  have hsym := hf.isSymmSndFDerivWithinAt (by simp) hS (by
    rw [interior_prod_eq, hU.interior_eq, closure_prod_eq]
    exact ⟨htc, subset_closure hx⟩) (show (t, x) ∈ J ×ˢ U from ⟨ht, hx⟩)
  have hder : fderivWithin ℝ L S (t, x) (1, 0) (0, v) = fderiv ℝ V x v := by
    rw [hsym (1, 0) (0, v)]
    have he := congrArg (fun A : E →L[ℝ] F => A v) hd
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.id_apply, map_zero, zero_add] using he.symm
  rw [hder] at htimev
  have hinct : Tendsto (fun s : ℝ => (s, x)) (𝓝[J] t) (𝓝[S] (t, x)) :=
    (continuousAt_id.prodMk continuousAt_const).continuousWithinAt.tendsto_nhdsWithin
      (fun s hs => (show (s, x) ∈ S from ⟨hs, hx⟩))
  have het : (fun s => fderiv ℝ (f s) x v) =ᶠ[𝓝[J] t] (fun s => L (s, x) (0, v)) := by
    filter_upwards [hinct hdif, self_mem_nhdsWithin] with s hs hsJ
    exact (spatial_derivative_of_differentiable hU hsJ hx hs v).symm
  exact htimev.congr_of_eventuallyEq het
    (spatial_derivative_of_differentiable hU ht hx (hf.differentiableWithinAt (by simp)) v).symm

/-- The variational equation follows from smoothness and the velocity equation,
including at a boundary time accumulated by interior times. -/
theorem spatial_hasDerivWithinAt {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {U : Set E} (hU : IsOpen U) {f V : ℝ → E → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (hvel : ∀ t ∈ J, ∀ x ∈ U, HasDerivWithinAt (fun s => f s x) (V t x) J t)
    {t : ℝ} (ht : t ∈ J) (htc : t ∈ closure (interior J))
    {x : E} (hx : x ∈ U) (v : E) :
    HasDerivWithinAt (fun s => fderiv ℝ (f s) x v)
      (fderiv ℝ (V t) x v) J t := by
  let S := J ×ˢ U
  let L := fderivWithin ℝ (Function.uncurry f) S
  have hS : UniqueDiffOn ℝ S := hJ.prod hU.uniqueDiffOn
  have hL : ContDiffOn ℝ ∞ L S := hf.fderivWithin hS (by simp)
  have htime := ((hL (t, x) ⟨ht, hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t J).prodMk (hasDerivWithinAt_const t J x))
    (fun s hs => (show (s, x) ∈ S from ⟨hs, hx⟩))
  have htimev := htime.clm_apply (hasDerivWithinAt_const t J ((0 : ℝ), v))
  have hspace := ((hL (t, x) ⟨ht, hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp x
    (((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt (s := U))
    (fun y hy => (show (t, y) ∈ S from ⟨ht, hy⟩))
  have hspacev := (hspace.hasFDerivAt (hU.mem_nhds hx)).clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : E)) x)
  have heq : (fun y => L (t, y) (1, 0)) =ᶠ[𝓝 x] V t := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact cylinder_time_derivative hJ hf ht hy (hvel t ht y hy)
  have hd := (hspacev.congr_of_eventuallyEq heq.symm).fderiv
  have hsym : IsSymmSndFDerivWithinAt ℝ (Function.uncurry f) S (t, x) :=
    (hf (t, x) ⟨ht, hx⟩).isSymmSndFDerivWithinAt (by simp) hS (by
      rw [interior_prod_eq, hU.interior_eq, closure_prod_eq]
      exact ⟨htc, subset_closure hx⟩) ⟨ht, hx⟩
  have hder : fderivWithin ℝ L S (t, x) (1, 0) (0, v) =
      fderiv ℝ (V t) x v := by
    rw [hsym (1, 0) (0, v)]
    have he := congrArg (fun A : E →L[ℝ] F => A v) hd
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.id_apply, map_zero, zero_add] using he.symm
  have htimev' : HasDerivWithinAt (fun s => L (s, x) (0, v))
      (fderivWithin ℝ L S (t, x) (1, 0) (0, v)) J t := by
    simpa using htimev
  rw [hder] at htimev'
  exact htimev'.congr_of_mem
    (fun s hs => (cylinder_spatial_derivative hU hf hs hx v).symm) ht

end EuclideanGauge
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
