import Mathlib

open Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

/-- A differentiable function with zero differential on a boundaryless manifold is locally
constant. -/
theorem isLocallyConstant_of_mvfderiv_eq_zero {f : M → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f) (hd : ∀ x, mvfderiv I f x = 0) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq f).mpr
  intro x
  let a := extChartAt I x
  have ha (y : E) (hy : y ∈ a.target) : MDifferentiableAt 𝓘(ℝ, E) I a.symm y :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x y hy).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hy)).mdifferentiableAt (by simp)
  have hfc : DifferentiableOn ℝ (f ∘ a.symm) a.target := by
    intro y hy
    exact ((hf (a.symm y)).comp y (ha y hy)).differentiableAt.differentiableWithinAt
  have hdc : a.target.EqOn (fderiv ℝ (f ∘ a.symm)) 0 := by
    intro y hy
    ext v
    have h := congrArg (fun T ↦ T ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v))
      (mvfderiv_comp y (hf (a.symm y)) (ha y hy))
    simpa only [mvfderiv_eq_fderiv, hd, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.zero_comp, Pi.zero_apply, zero_apply] using h
  have hopen : IsOpen (a.target ∩ (f ∘ a.symm) ⁻¹' {f x}) :=
    (isOpen_extChartAt_target x).isOpen_inter_preimage_of_fderiv_eq_zero hfc hdc _
  have hx : a x ∈ a.target ∩ (f ∘ a.symm) ⁻¹' {f x} := by
    exact ⟨a.map_source (mem_extChartAt_source x), by simp [a]⟩
  have he := (contMDiffAt_extChartAt (I := I) (x := x) (n := ∞)).continuousAt.preimage_mem_nhds
    (hopen.mem_nhds hx)
  filter_upwards [he, extChartAt_source_mem_nhds (I := I) x] with y hy hya
  have h := hy.2
  change f (a.symm (a y)) = f x at h
  rwa [a.left_inv hya] at h

/-- A function whose differential vanishes on an open neighborhood is constant as a germ. -/
theorem eventually_eq_of_mvfderiv_eq_zero_on {f : M → F} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f U)
    (hd : ∀ y ∈ U, mvfderiv I f y = 0) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  let a := extChartAt I x
  let V := a.target ∩ a.symm ⁻¹' U
  have ha (y : E) (hy : y ∈ a.target) : MDifferentiableAt 𝓘(ℝ, E) I a.symm y :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hy)).mdifferentiableAt (by simp)
  have hV : IsOpen V := (continuousOn_extChartAt_symm (I := I) x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hfc : DifferentiableOn ℝ (f ∘ a.symm) V := by
    intro y hy
    exact ((((hf.contMDiffAt (hU.mem_nhds hy.2)).mdifferentiableAt (by simp)).comp y
      (ha y hy.1)).differentiableAt).differentiableWithinAt
  have hdc : V.EqOn (fderiv ℝ (f ∘ a.symm)) 0 := by
    intro y hy
    ext v
    have hh := congrArg (fun T ↦ T ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v))
      (mvfderiv_comp y ((hf.contMDiffAt (hU.mem_nhds hy.2)).mdifferentiableAt (by simp))
        (ha y hy.1))
    simpa only [mvfderiv_eq_fderiv, hd _ hy.2, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.zero_comp, Pi.zero_apply, zero_apply] using hh
  have hopen : IsOpen (V ∩ (f ∘ a.symm) ⁻¹' {f x}) :=
    hV.isOpen_inter_preimage_of_fderiv_eq_zero hfc hdc _
  have hx' : a x ∈ V ∩ (f ∘ a.symm) ⁻¹' {f x} := by
    refine ⟨⟨a.map_source (mem_extChartAt_source x), ?_⟩, ?_⟩ <;> simpa [a] using hx
  have he := (contMDiffAt_extChartAt (I := I) (x := x) (n := ∞)).continuousAt.preimage_mem_nhds
    (hopen.mem_nhds hx')
  filter_upwards [he, extChartAt_source_mem_nhds (I := I) x] with y hy hya
  have hh := hy.2
  change f (a.symm (a y)) = f x at hh
  rwa [a.left_inv hya] at hh

/-- The connected version of the zero-differential criterion. -/
theorem eq_of_mvfderiv_eq_zero [PreconnectedSpace M] {f : M → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f) (hd : ∀ x, mvfderiv I f x = 0) (x y : M) :
    f x = f y :=
  (isLocallyConstant_of_mvfderiv_eq_zero hf hd).apply_eq_of_preconnectedSpace x y

end Submission.Obl.constant_curvature_sphere
