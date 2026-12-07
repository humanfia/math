import Mathlib

/-!
# Smoothness from uniform convergence of iterated derivatives

The limit of every derivative supplies a formal Taylor series for the limit
function. This is the local analytic step used when a normalized metric is
known to converge with all spatial derivatives in a chart.
-/

open Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : Type*} {l : Filter α} [NeBot l]

/-- Uniform limits of all iterated derivatives of smooth functions provide a
Taylor series for their pointwise limit on an open set. -/
theorem hasFTaylorSeriesUpToOn_of_uniform_derivative_limits
    {s : Set E} (hs : IsOpen s) (f : α → E → F) (g : E → F)
    (p : (k : ℕ) → E → E [×k]→L[ℝ] F)
    (hsmooth : ∀ a, ContDiffOn ℝ ∞ (f a) s)
    (hconv : ∀ k, TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (f a)) (p k) l s)
    (hpoint : ∀ x ∈ s, Tendsto (fun a => f a x) l (𝓝 (g x))) :
    HasFTaylorSeriesUpToOn ∞ g (fun x k => p k x) s := by
  have hd : ∀ a k x, x ∈ s → DifferentiableAt ℝ (iteratedFDeriv ℝ k (f a)) x := by
    intro a k x hx
    exact ((hsmooth a).contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (ENat.natCast_lt_top k))
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto (p 0 x)).comp
      ((hconv 0).tendsto_at hx)
    change Tendsto (fun a => f a x) l (𝓝 ((p 0 x).curry0)) at h
    exact tendsto_nhds_unique h (hpoint x hx)
  · intro k _ x hx
    have hdu :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).isometry.uniformContinuous
        |>.comp_tendstoUniformlyOn (hconv (k + 1))
    change TendstoUniformlyOn
      (fun a y => (iteratedFDeriv ℝ (k + 1) (f a) y).curryLeft)
      (fun y => (p (k + 1) y).curryLeft) l s at hdu
    have hdf : ∀ a y, y ∈ s →
        HasFDerivAt (iteratedFDeriv ℝ k (f a))
          ((iteratedFDeriv ℝ (k + 1) (f a) y).curryLeft) y := by
      intro a y hy
      convert (hd a k y hy).hasFDerivAt using 1
      ext v w
      simp [fderiv_iteratedFDeriv]
    exact (hasFDerivAt_of_tendstoUniformlyOn hs hdu hdf
      (fun y hy => (hconv k).tendsto_at hy) hx).hasFDerivWithinAt
  · intro k _
    apply (hconv k).continuousOn
    apply Filter.Eventually.frequently
    exact Filter.Eventually.of_forall fun a x hx => (hd a k x hx).continuousAt.continuousWithinAt

/-- Uniform convergence of every derivative preserves smoothness on an open
set, provided the zeroth-order limit is identified pointwise. -/
theorem contDiffOn_of_uniform_derivative_limits
    {s : Set E} (hs : IsOpen s) (f : α → E → F) (g : E → F)
    (hsmooth : ∀ a, ContDiffOn ℝ ∞ (f a) s)
    (hconv : ∀ k : ℕ, ∃ p : E → E [×k]→L[ℝ] F,
      TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (f a)) p l s)
    (hpoint : ∀ x ∈ s, Tendsto (fun a => f a x) l (𝓝 (g x))) :
    ContDiffOn ℝ ∞ g s := by
  classical
  choose p hp using hconv
  exact (hasFTaylorSeriesUpToOn_of_uniform_derivative_limits hs f g p hsmooth hp hpoint).contDiffOn

/-- The smoothness assumption is only needed eventually along the limiting
filter, as for a flow defined on a half-open time interval. -/
theorem contDiffOn_of_eventual_uniform_derivative_limits
    {s : Set E} (hs : IsOpen s) (f : α → E → F) (g : E → F)
    (hsmooth : ∀ᶠ a in l, ContDiffOn ℝ ∞ (f a) s)
    (hconv : ∀ k : ℕ, ∃ p : E → E [×k]→L[ℝ] F,
      TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (f a)) p l s)
    (hpoint : ∀ x ∈ s, Tendsto (fun a => f a x) l (𝓝 (g x))) :
    ContDiffOn ℝ ∞ g s := by
  classical
  obtain ⟨a₀, ha₀⟩ := hsmooth.exists
  let f₁ : α → E → F := fun a => if ContDiffOn ℝ ∞ (f a) s then f a else f a₀
  have hf₁ : ∀ a, ContDiffOn ℝ ∞ (f₁ a) s := by
    intro a
    by_cases ha : ContDiffOn ℝ ∞ (f a) s
    · simp [f₁, ha]
    · simpa [f₁, ha] using ha₀
  have heq : f =ᶠ[l] f₁ := by
    filter_upwards [hsmooth] with a ha
    simp [f₁, ha]
  apply contDiffOn_of_uniform_derivative_limits (l := l) hs f₁ g hf₁
  · intro k
    obtain ⟨p, hp⟩ := hconv k
    refine ⟨p, hp.congr ?_⟩
    filter_upwards [heq] with a ha
    intro x hx
    rw [ha]
  · intro x hx
    apply (hpoint x hx).congr'
    filter_upwards [heq] with a ha
    exact congrFun ha x

/-- Neighborhood version, allowing the neighborhood supplied by convergence
estimates to be an arbitrary set. -/
theorem contDiffAt_of_eventual_uniform_derivative_limits
    {s : Set E} {x : E} (hx : s ∈ 𝓝 x) (f : α → E → F) (g : E → F)
    (hsmooth : ∀ᶠ a in l, ContDiffOn ℝ ∞ (f a) s)
    (hconv : ∀ k : ℕ, ∃ p : E → E [×k]→L[ℝ] F,
      TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (f a)) p l s)
    (hpoint : ∀ y ∈ s, Tendsto (fun a => f a y) l (𝓝 (g y))) :
    ContDiffAt ℝ ∞ g x := by
  obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hx
  apply (contDiffOn_of_eventual_uniform_derivative_limits (l := l) hu f g
    (hsmooth.mono fun a ha => ha.mono hus) ?_ (fun y hy => hpoint y (hus hy))).contDiffAt
    (hu.mem_nhds hxu)
  intro k
  obtain ⟨p, hp⟩ := hconv k
  exact ⟨p, hp.mono hus⟩

section Manifold

open scoped Manifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

/-- Chartwise uniform convergence of every spatial derivative preserves
smoothness on a boundaryless manifold. -/
theorem contMDiff_of_chartwise_uniform_derivative_limits
    (f : α → M → F) (g : M → F)
    (hsmooth : ∀ᶠ a in l, ContMDiff I 𝓘(ℝ, F) ∞ (f a))
    (hconv : ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ,
      ∃ p : E → E [×k]→L[ℝ] F,
        TendstoUniformlyOn
          (fun a => iteratedFDeriv ℝ k (fun y => f a ((extChartAt I x).symm y))) p l U)
    (hpoint : ∀ x : M, Tendsto (fun a => f a x) l (𝓝 (g x))) :
    ContMDiff I 𝓘(ℝ, F) ∞ g := by
  intro x
  obtain ⟨U, hU, hconvU⟩ := hconv x
  have hN : U ∩ (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    inter_mem hU (extChartAt_target_mem_nhds x)
  have hchart : ContDiffAt ℝ ∞ (fun y => g ((extChartAt I x).symm y))
      (extChartAt I x x) := by
    apply contDiffAt_of_eventual_uniform_derivative_limits (l := l) hN
      (fun a y => f a ((extChartAt I x).symm y)) _
    · filter_upwards [hsmooth] with a ha
      exact (ha.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn.mono
        inter_subset_right
    · intro k
      obtain ⟨p, hp⟩ := hconvU k
      exact ⟨p, hp.mono inter_subset_left⟩
    · intro y _
      exact hpoint ((extChartAt I x).symm y)
  have hcomp := hchart.contMDiffAt.comp x (contMDiffAt_extChartAt (I := I) (x := x))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  simp only [Function.comp_apply, (extChartAt I x).left_inv hy]

end Manifold

end Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit
