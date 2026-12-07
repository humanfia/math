import Mathlib
import Submission.Seed.SphereBridge
import Submission.Obl.SphereFlow__connection_regularity

/-!
# Chart computations for `unique_on_overlap`

* `hessian_chart`: for a smooth vector field `X` and a vector `u`, there is `w : E` such that for
  every smooth `f : M → ℝ`,
  `X(X f)(x₀) - df_{x₀}(u) = (f ∘ line_{X x₀})''(0) + (f ∘ line_w)'(0)`,
  where `line_v = chartLine I x₀ v`, `r ↦ (extChartAt I x₀).symm (extChartAt I x₀ x₀ + r • v)`.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

variable (I) in
/-- The straight line through `x₀` with velocity `v`, in the chart at `x₀`. -/
noncomputable def chartLine (x₀ : M) (v : E) (r : ℝ) : M :=
  (extChartAt I x₀).symm (extChartAt I x₀ x₀ + r • v)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem chartLine_zero (x₀ : M) (v : E) : chartLine I x₀ v 0 = x₀ := by
  simp [chartLine]

/-! ### Helpers -/

omit [FiniteDimensional ℝ E] in
/-- The derivative of `r ↦ g (z + r • v)`. -/
lemma hasDerivAt_comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {z v : E} {r : ℝ} (hg : DifferentiableAt ℝ g (z + r • v)) :
    HasDerivAt (fun s : ℝ => g (z + s • v)) (fderiv ℝ g (z + r • v) v) r := by
  have hl : HasDerivAt (fun s : ℝ => z + s • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add z
  exact hg.hasFDerivAt.comp_hasDerivAt r hl

omit [FiniteDimensional ℝ E] in
/-- The derivative at `0` of `r ↦ g (z + r • v)`. -/
lemma deriv_comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {z : E} (hg : DifferentiableAt ℝ g z) (v : E) :
    deriv (fun r : ℝ => g (z + r • v)) 0 = fderiv ℝ g z v := by
  have hg' : DifferentiableAt ℝ g (z + (0 : ℝ) • v) := by simpa using hg
  simpa using (hasDerivAt_comp_line hg').deriv

omit [FiniteDimensional ℝ E] in
/-- The second derivative at `0` of `r ↦ g (z + r • v)`, for `g` smooth near `z`. -/
lemma deriv_deriv_comp_line {g : E → ℝ} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {z : E} (hz : z ∈ U) (v : E) :
    deriv (deriv (fun r : ℝ => g (z + r • v))) 0 = fderiv ℝ (fderiv ℝ g) z v v := by
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), z + r • v ∈ U := by
    have hc : Continuous (fun r : ℝ => z + r • v) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hz)
  have hd : deriv (fun r : ℝ => g (z + r • v)) =ᶠ[𝓝 0] fun r => fderiv ℝ g (z + r • v) v := by
    filter_upwards [hev] with r hr
    exact (hasDerivAt_comp_line
      ((hg.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp))).deriv
  rw [hd.deriv_eq]
  have h2 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun y => fderiv ℝ g y v) z :=
    h2.clm_apply (differentiableAt_const v)
  have h4 := deriv_comp_line h3 v
  rw [h4, fderiv_clm_apply h2 (differentiableAt_const v)]
  simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A smooth map read in the chart at `x₀` is smooth on the chart target. -/
lemma contDiffOn_comp_extChartAt_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : M) {g : M → F} (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) :
    ContDiffOn ℝ ∞ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
  (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The chain rule in the chart at `x₀`: on the chart source, the derivative of `g` is the
derivative of its local representative `g ∘ (extChartAt I x₀).symm`, composed with the derivative
of the chart. -/
lemma mvfderiv_eq_fderiv_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : M) {g : M → F} {y : M} (hy : y ∈ (extChartAt I x₀).source)
    (hg : DifferentiableAt ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))
    (v : TangentSpace I y) :
    mvfderiv I g y v = fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v) := by
  set φ := extChartAt I x₀
  have heq : g =ᶠ[𝓝 y] (g ∘ φ.symm) ∘ φ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with y' hy'
    simp [φ.left_inv hy']
  have hy' : y ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I]
  have h1 : mvfderiv I g y v = mvfderiv I ((g ∘ φ.symm) ∘ φ) y v := by
    simp only [mvfderiv]
    rw [heq.mfderiv_eq]
    rfl
  rw [h1, mvfderiv_comp_apply y hg.mdifferentiableAt (mdifferentiableAt_extChartAt hy'),
    mvfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The local representative `z ↦ dφ (X (φ⁻¹ z))` of a smooth vector field `X` in the chart
`φ = extChartAt I x₀` is smooth near the center of the chart. -/
lemma contDiffAt_chart_vectorField (x₀ : M) {X : Π y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞ (T% X) x₀) :
    ContDiffAt ℝ ∞ (fun z => (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm z)
      (X ((extChartAt I x₀).symm z)) : E)) (extChartAt I x₀ x₀) := by
  set φ := extChartAt I x₀
  rw [contMDiffAt_section] at hX
  have h2 : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ x₀) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀ (φ x₀) (mem_extChartAt_target x₀)).contMDiffAt
      (extChartAt_target_mem_nhds x₀)
  have h3 := (hX.comp_of_eq h2 (extChartAt_to_inv x₀)).contDiffAt
  apply h3.congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds x₀] with z hz
  have hz' : φ.symm z ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I]; exact φ.map_target hz
  simp only [Function.comp]
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hz']
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
    (by rw [TangentBundle.trivializationAt_baseSet]; exact hz') _

/-- The second derivative along a smooth vector field, corrected by a first order term, in the
chart at `x₀`: a second directional derivative along `X x₀` plus a first one along some `w`. -/
theorem hessian_chart (x₀ : M) {X : Π y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (u : E) :
    ∃ w : E, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f →
      mvfderiv I (fun y => mvfderiv I f y (X y)) x₀ (X x₀) - mvfderiv I f x₀ u =
        deriv (deriv (fun r : ℝ => f (chartLine I x₀ (X x₀) r))) 0
          + deriv (fun r : ℝ => f (chartLine I x₀ w r)) 0 := by
  set φ := extChartAt I x₀
  set z₀ := φ x₀
  let Xh : E → E := fun z => (mfderiv I 𝓘(ℝ, E) φ (φ.symm z) (X (φ.symm z)) : E)
  have hXh : ContDiffAt ℝ ∞ Xh z₀ := contDiffAt_chart_vectorField x₀ (hX x₀)
  have h0 : φ.symm z₀ = x₀ := extChartAt_to_inv x₀
  have hid : mfderiv I 𝓘(ℝ, E) φ x₀ = ContinuousLinearMap.id ℝ _ := mfderiv_extChartAt_self
  have hXh0 : Xh z₀ = X x₀ := by
    show mfderiv I 𝓘(ℝ, E) φ (φ.symm z₀) (X (φ.symm z₀)) = X x₀
    rw [h0, hid]
    rfl
  refine ⟨fderiv ℝ Xh z₀ (X x₀) - u, fun f hf => ?_⟩
  have hU : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hz₀U : z₀ ∈ φ.target := mem_extChartAt_target x₀
  have hfh : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target := contDiffOn_comp_extChartAt_symm x₀ hf
  have hfhd : ∀ z ∈ φ.target, DifferentiableAt ℝ (f ∘ φ.symm) z := fun z hz =>
    (hfh.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  set g : M → ℝ := fun y => mvfderiv I f y (X y) with hg_def
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := fun y =>
    Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply (hf y) (hX y)
  have hgh : ContDiffOn ℝ ∞ (g ∘ φ.symm) φ.target := contDiffOn_comp_extChartAt_symm x₀ hg
  have hψ : (g ∘ φ.symm) =ᶠ[𝓝 z₀] fun z => fderiv ℝ (f ∘ φ.symm) z (Xh z) := by
    filter_upwards [hU.mem_nhds hz₀U] with z hz
    have hy : φ.symm z ∈ φ.source := φ.map_target hz
    have := mvfderiv_eq_fderiv_chart x₀ hy (by rw [φ.right_inv hz]; exact hfhd z hz)
      (X (φ.symm z))
    simp only [Function.comp, hg_def]
    rw [this, φ.right_inv hz]
    rfl
  have hL1 : mvfderiv I g x₀ (X x₀) = fderiv ℝ (g ∘ φ.symm) z₀ (X x₀) :=
    (mvfderiv_eq_fderiv_chart x₀ (mem_extChartAt_source x₀)
      ((hgh.contDiffAt (hU.mem_nhds hz₀U)).differentiableAt (by simp)) (X x₀)).trans
      (by rw [hid]; rfl)
  have hL2 : mvfderiv I f x₀ u = fderiv ℝ (f ∘ φ.symm) z₀ u :=
    (mvfderiv_eq_fderiv_chart x₀ (mem_extChartAt_source x₀) (hfhd z₀ hz₀U) u).trans
      (by rw [hid]; rfl)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ φ.symm)) z₀ :=
    ((hfh.contDiffAt (hU.mem_nhds hz₀U)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  rw [hL1, hL2, hψ.fderiv_eq, fderiv_clm_apply hD2 (hXh.differentiableAt (by simp))]
  have hR1 : deriv (deriv (fun r : ℝ => f (chartLine I x₀ (X x₀) r))) 0 =
      fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) z₀ (X x₀) (X x₀) :=
    deriv_deriv_comp_line hU hfh hz₀U (X x₀)
  have hR2 : ∀ w : E, deriv (fun r : ℝ => f (chartLine I x₀ w r)) 0 =
      fderiv ℝ (f ∘ φ.symm) z₀ w := fun w => deriv_comp_line (hfhd z₀ hz₀U) w
  rw [hR1, hR2, hXh0]
  have key : ∀ (A : E →L[ℝ] ℝ) (B : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] ℝ) (v : E),
      (A.comp B + C.flip v) v - A u = C v v + A (B v - u) := by
    intro A B C v
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_sub]
    ring
  exact key _ _ _ _

end Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
