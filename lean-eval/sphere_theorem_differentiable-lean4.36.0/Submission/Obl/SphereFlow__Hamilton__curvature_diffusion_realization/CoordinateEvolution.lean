import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.LocalEvolution
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Coordinates
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.MovingFrames

open Bundle Set Filter
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time differentiation of a smooth scalar function on a product domain. -/
theorem pd_time_hasDerivWithinAt_on {S : Set ℝ} {U : Set E} {f : ℝ × E → ℝ}
    {t : ℝ} {y : E} (hy : y ∈ U)
    (hf : DifferentiableWithinAt ℝ f (S ×ˢ U) (t, y)) :
    HasDerivWithinAt (fun r => f (r, y)) (pd (S ×ˢ U) (1, (0 : E)) f (t, y)) S t := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt t
    (((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt (s := S))
    (show MapsTo (fun r : ℝ => (r, y)) S (S ×ˢ U) from fun r hr => ⟨hr, hy⟩)

/-- At an interior point the product-domain time derivative is an ordinary derivative. -/
theorem pd_time_hasDerivAt_on {s : Set (ℝ × E)} {f : ℝ × E → ℝ} {p : ℝ × E}
    (hs : s ∈ 𝓝 p) (hf : ContDiffOn ℝ ∞ f s) :
    HasDerivAt (fun r => f (r, p.2)) (pd s (1, (0 : E)) f p) p.1 := by
  rw [pd, fderivWithin_of_mem_nhds hs]
  exact ((hf.contDiffAt hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M] {n : ℕ}

/-- The weak tested Ricci equation supplies the partial differential equation
needed by the concrete coordinate evolution identity. -/
theorem coordinate_ricci_pd
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hD : ConnectionTests g D S)
    (hflow : RicciTests g D S) (b : Module.Basis (Fin n) ℝ E) (x₀ : M)
    {p : ℝ × E} (hp : p ∈ S ×ˢ (extChartAt I x₀).target) (i j : Fin n) :
    pd (S ×ˢ (extChartAt I x₀).target) (1, (0 : E)) (gco b g x₀ i j) p =
      -2 * ricci (fun a => pd (S ×ˢ (extChartAt I x₀).target) (0, b a))
        (gco b g x₀) (invMat (gco b g x₀)) i j p := by
  obtain ⟨R, hR⟩ := exists_flow_curvature g D S hg hD
  have hd := coordinate_ricci_equation g D S hS hg hD R hR b hflow x₀ hp.1 hp.2 i j
  have hpder := pd_time_hasDerivWithinAt_on hp.2
    ((coordinateMetric_smooth g S hg b x₀ i j).differentiableOn (by simp) p hp)
  exact (hpder.derivWithin (hS p.1 hp.1)).symm.trans (hd.derivWithin (hS p.1 hp.1))

/-- The moving-frame curvature evolution follows from the original test-field
hypotheses at every positive interior time. The frame is normalized at the
calculation point, and its velocity is the Ricci endomorphism there. -/
theorem coordinate_moving_frame_evolution
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hD : ConnectionTests g D S)
    (hflow : RicciTests g D S) (b : Module.Basis (Fin n) ℝ E) (x₀ : M)
    (p : ℝ × E) (hp : S ×ˢ (extChartAt I x₀).target ∈ 𝓝 p)
    (horth : ∀ i j, gco b g x₀ i j p = if i = j then 1 else 0)
    (B : ℝ → Fin n → Fin n → ℝ)
    (hB : ∀ i j, HasDerivAt (fun r => B r i j)
      (ricciArray (fun i j k l => coordinateCurvature g S b x₀ i j k l p) i j) p.1)
    (hB0 : ∀ i j, B p.1 i j = if i = j then 1 else 0) :
    HasDerivAt (fun r => Submission.Obl.SphereFlow__PIC2__curvature_compact.action
      (fun i j k l => coordinateCurvature g S b x₀ i j k l (r, p.2)) (B r))
      (roughLaplacian (fun a c i j k l =>
        curvatureHessian (fun a => pd (S ×ˢ (extChartAt I x₀).target) (0, b a))
          (gco b g x₀) (invMat (gco b g x₀)) a c i j k l p) +
        reaction (fun i j k l => coordinateCurvature g S b x₀ i j k l p)) p.1 := by
  let s := S ×ˢ (extChartAt I x₀).target
  let R : ℝ → CurvatureArray (Fin n) :=
    fun r i j k l => coordinateCurvature g S b x₀ i j k l (r, p.2)
  let V : CurvatureArray (Fin n) :=
    fun i j k l => pd s (1, (0 : E)) (coordinateCurvature g S b x₀ i j k l) p
  have hV : ∀ i j k l, HasDerivAt (fun r => R r i j k l) (V i j k l) p.1 :=
    fun i j k l => pd_time_hasDerivAt_on hp (coordinateCurvature_smooth g S hS hg b x₀ i j k l)
  have h := hasDerivAt_action_at_identity R V B p.1 hV hB hB0
  have he := local_curvature_evolution s p hp (fun a => b a) (gco b g x₀)
    (coordinateMetric_smooth g S hg b x₀)
    (fun i j q _ => gco_symm b g x₀ i j q)
    (fun q hq => det_ne_zero_of_mem b g x₀ hq.2)
    (fun q hq i j => coordinate_ricci_pd g D S hS hg hD hflow b x₀ (interior_subset hq) i j)
    horth
  exact h.congr_deriv he

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
