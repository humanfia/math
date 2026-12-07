import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.NormalizedCoordinates
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.GeometricMaximum
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CoordinateEvolution

open Set Filter
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

/-- At an interior time, any pointwise Uhlenbeck-moving orthonormal frame has the
Hamilton evolution and the required supporting-functional diffusion property. -/
theorem pointwise_realization
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hD : ConnectionTests g D S)
    (hflow : RicciTests g D S)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hR : RepresentsCurvature D S R)
    (s : ℝ) (hs : S ∈ 𝓝 s) (x : M)
    (V : ℝ → Fin (Module.finrank ℝ E) → E)
    (hV : ∀ i, HasDerivAt (fun r => V r i) (timeGenerator g S s x (V s i)) s)
    (horth : ∀ i j, (g s).inner x (V s i) (V s j) = if i = j then 1 else 0) :
    ∃ A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ,
      HasDerivAt (fun r => intrinsicArray (metricAt (g r) x) (R r x) (V r))
        (A + reaction (intrinsicArray (metricAt (g s) x) (R s x) (V s))) s ∧
      ∀ L : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] ℝ,
        (∀ q : M, ∀ W : Fin (Module.finrank ℝ E) → E,
          (∀ i j, (g s).inner q (W i) (W j) = if i = j then 1 else 0) →
          L (intrinsicArray (metricAt (g s) q) (R s q) W) ≤
            L (intrinsicArray (metricAt (g s) x) (R s x) (V s))) → L A ≤ 0 := by
  let e := gramIdentityBasis (metricAt (g s) x) (V s) horth
  let b := normalizedCoordinateBasis (I := I) (metricAt (g s) x) x (V s) horth
  let y := extChartAt I x x
  let C := fun r i j k l => coordinateCurvature g S b x i j k l (r, y)
  let B := fun r i j => e.repr (V r i) j
  let A := roughLaplacian (fun a c i j k l =>
    curvatureHessian (fun a => pd (S ×ˢ (extChartAt I x).target) (0, b a))
      (gco b g x) (invMat (gco b g x)) a c i j k l (s, y))
  have hsS : s ∈ S := mem_of_mem_nhds hs
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hy : y ∈ (extChartAt I x).target := mem_extChartAt_target x
  have he (i : Fin (Module.finrank ℝ E)) : e i = V s i := gramIdentityBasis_apply _ _ _ i
  have hb (i : Fin (Module.finrank ℝ E)) : frameMap I x x (b i) = V s i :=
    normalizedCoordinateBasis_frame _ x _ _ i
  have heorth (i j : Fin (Module.finrank ℝ E)) : (g s).inner x (e i) (e j) =
      if i = j then 1 else 0 := by simpa only [he] using horth i j
  have hbnorm (i j : Fin (Module.finrank ℝ E)) : gco b g x i j (s, y) =
      if i = j then 1 else 0 := by
    rw [gco_eq_frame b g x s hx]
    simpa only [frameBasis_apply, hb] using horth i j
  have hC (r : ℝ) (hr : r ∈ S) : intrinsicArray (metricAt (g r) x) (R r x) e = C r := by
    funext i j k l
    have h := coordinateCurvature_eq g D S hS hg hD R hR b x x hx hr i j k l
    convert h using 1 <;> simp only [intrinsicArray, metricAt, he, hb, C, y] <;> rfl
  have hCs : intrinsicArray (metricAt (g s) x) (R s x) (V s) = C s := by
    rw [← hC s hsS]
    congr 1
    exact (funext he).symm
  have hB (i j : Fin (Module.finrank ℝ E)) :
      HasDerivAt (fun r => B r i j) (ricciArray (C s) i j) s := by
    have hd := (e.coord j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hV i)
    have hv : e.repr (timeGenerator g S s x (V s i)) j = ricciArray (C s) i j := by
      rw [← he i, timeGenerator_repr_ricci g D S hS hg hflow R hR hsS x e heorth, hC s hsS]
    convert hd.congr_deriv hv using 1
    rfl
  have hB0 (i j : Fin (Module.finrank ℝ E)) : B s i j = if i = j then 1 else 0 := by
    change e.repr (V s i) j = _
    rw [← he i]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  have hprod : S ×ˢ (extChartAt I x).target ∈ 𝓝 (s, y) :=
    prod_mem_nhds hs ((isOpen_extChartAt_target x).mem_nhds hy)
  have hd := coordinate_moving_frame_evolution g D S hS hg hD hflow b x (s, y)
    hprod hbnorm B hB hB0
  have hEq : (fun r => intrinsicArray (metricAt (g r) x) (R r x) (V r)) =ᶠ[𝓝 s]
      (fun r => Submission.Obl.SphereFlow__PIC2__curvature_compact.action (C r) (B r)) := by
    filter_upwards [hs] with r hr
    rw [intrinsicArray_basis _ _ e, hC r hr]
  refine ⟨A, ?_, ?_⟩
  · rw [hCs]
    exact hd.congr_of_eventuallyEq hEq
  · intro L hL
    apply geometric_diffusion_maximum g D S hS hg hD R hR b x hsS hy hbnorm L
    intro q W hW
    change L (intrinsicArray (metricAt (g s) q) (R s q) W) ≤ L (C s)
    rw [← hCs]
    exact hL q W hW

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
